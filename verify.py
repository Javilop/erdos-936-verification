#!/usr/bin/env python3
"""Check a pinned proof, its catalogue target, and the independent review."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import time
from urllib.request import Request, urlopen



ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
N = PROJECT["number"]
REVIEW = f"Review{N}"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", *args, capture=True).strip()


def retry(action):
    for attempt in range(3):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def checkout(path, url, revision, folder=""):
    path.mkdir(parents=True, exist_ok=True)
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    if folder:
        git(path, "sparse-checkout", "init", "--no-cone" if folder[0] == "/*" else "--cone")
        git(path, "sparse-checkout", "set", *folder)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags",
                      *(["--filter=blob:none"] if folder else []), "origin", revision))
    retry(lambda: git(path, "checkout", "-q", "--detach", revision))
    require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch in {path.name}")
    require(not git(path, "status", "--porcelain"), f"Dirty checkout: {path.name}")
    print("Verified", path.name, revision)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def screen(text, name):
    # This additional check does not replace the kernel checks below.
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b"
    require(not re.search(forbidden, code), f"Unexpected token in {name}")
    require(not re.search(r"\bimport\s+Question\b", code), "Statement-only import")


def download(url, expected):
    def fetch():
        with urlopen(Request(url, headers={"User-Agent": "Lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == expected, f"Source mismatch at {url}")
    return data


def check_pins(repo):
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = repo / name
        require(not p.is_symlink() and p.resolve().is_relative_to(repo) and name not in files,
                "Invalid source path")
        require(digest(p.read_bytes()) == h, f"Source mismatch {name}")
        files[name] = h
    return files


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected dependency for {name}: {actual}")


def signature(body, name):
    return body.split("theorem " + name, 1)[1].split(" :=", 1)[0].strip()


def compact(text):
    return "".join(text.split())


def compare(fc, full, bridge):
    def line(body, name):
        return compact(next(x for x in body.splitlines() if x.startswith(name + " ")))
    require(line(full, "def Full") == line(bridge, "def Full"), "Definition of Full")
    require(line(full, "abbrev Powerful").replace("(2).Full", "Full2") ==
            line(bridge, "abbrev Powerful"), "Definition of Powerful")
    require(line(fc, "def EventuallyNotPowerful").replace("(an).Powerful", "Powerful(an)") ==
            line(bridge, "def EventuallyNotPowerful"), "Eventual quantifier")
    for suffix in ["two_pow_add_one", "two_pow_sub_one", "factorial_add_one", "factorial_sub_one"]:
        name = "erdos_936.variants." + suffix
        require(compact(signature(fc, name)) == compact(signature(bridge, name)), name)


def prepare(repo):
    checkout(repo, "https://github.com/" + PROJECT["repo"], PROJECT["commit"], ["OAI"])
    expected = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "LICENSE", "NOTICE"]
    expected += [n.replace(".", "/") + ".lean" for n in PROJECT["order"]]
    require(len(expected) == len(set(expected)) == 512, "Incomplete import closure")
    pins = check_pins(repo)
    require(set(pins) == set(expected), "Manifest completeness")
    require((repo / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Different toolchain")
    pkg = json.loads((repo / "lake-manifest.json").read_bytes())["packages"]
    require([p["rev"] for p in pkg if p["name"] == "mathlib"] == [PROJECT["mathlib"]],
            "Different Mathlib revision")
    review = (ROOT / "Review936.lean").read_text()
    require(review.startswith("import Bridge\nimport Single\n"), "Review imports")
    require(review.count("  fail_if_success\n    have _changed : _target") == PROJECT["controls"] ==
            review.count("  let _target : Prop") == 20, "Control count")
    require(re.findall(r"^#print axioms ([\w.]+)$", review, re.M) == PROJECT["reports"],
            "Report order")
    modules, graph = set(), {}
    for name in [*PROJECT["order"], "Bridge", "Single", REVIEW]:
        root = ROOT if name in ("Bridge", "Single", REVIEW) else repo
        text = (root / (name.replace(".", "/") + ".lean")).read_text()
        screen(text, name)
        require(name not in graph, "Duplicate module")
        deps = []
        for dep in re.findall(r"^(?:(?:public|meta|private) )*import ([\w.]+)\s*$", text, re.M):
            if dep.startswith("Mathlib."):
                modules.add(dep)
            elif dep != "Lean.Elab.Tactic.ElabTerm":
                require(dep in graph, "Local dependency missing " + dep)
                deps.append(dep)
        graph[name] = deps
    todo, reached = [REVIEW], set()
    while todo:
        node = todo.pop()
        if node not in reached:
            reached.add(node)
            todo.extend(graph[node])
    require(reached == set(graph) and len(modules) == 279, "Unexpected dependency graph")
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{PROJECT['fc_commit']}/"
    fc = download(url + "FormalConjectures/ErdosProblems/936.lean", PROJECT["fc_digest"]).decode()
    full = download(url + "FormalConjecturesForMathlib/Data/Nat/Full.lean", PROJECT["full_digest"]).decode()
    bridge = (ROOT / "Bridge.lean").read_text()
    compare(fc, full, bridge)
    for first, second in [("p^k ∣ n", "p ∣ n"), ("Full 2", "Full 1"),
                          ("¬ Powerful (a n)", "Powerful (a n)"), ("2 ^ · + 1", "2 ^ · + 2"),
                          ("2 ^ · - 1", "2 ^ · - 2"), ("·! + 1", "·! + 2"), ("·! - 1", "·! - 2")]:
        try:
            compare(fc, full, bridge.replace(first, second, 1))
        except RuntimeError:
            continue
        raise RuntimeError("Missed altered relation or proposition " + first)
    print("PASS 512 pinned files, 507 imported proof modules, three definitions, four targets and seven controls")
    return sorted(modules)


def libraries(work, repo, modules):
    math = work / "mathlib"
    checkout(math, "https://github.com/leanprover-community/mathlib4", PROJECT["mathlib"])
    require((math / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Toolchain mismatch")
    folders = [math]
    for lib in json.loads((math / "lake-manifest.json").read_bytes())["packages"]:
        name = lib["name"]
        require(re.fullmatch(r"\w+", name), name)
        dest = math / ".lake/packages" / name
        checkout(dest, lib["url"], lib["rev"])
        folders.append(dest)
    require(len(folders) == 9 and len(modules) == 279, "Incomplete import set")
    cache = work / "cache"
    os.environ["MATHLIB_CACHE_DIR"] = str(cache)
    retry(lambda: run(math, "lake", "exe", "cache", "get", *modules))
    for folder in folders:
        require(not git(folder, "status", "--porcelain", "--untracked-files=no"), "Edited dependency")
    return [p / ".lake/build/lib/lean" for p in folders]


def prove(folder, repo, libs):
    folder.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [folder, *libs]))
    for mod in [*PROJECT["order"], "Bridge", "Single", REVIEW]:
        name = mod.replace(".", "/")
        local = mod in ("Bridge", "Single", REVIEW)
        source = (ROOT if local else repo) / (name + ".lean")
        dest = folder / (name + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        flags = ["-DwarningAsError=true"] if local else []
        if mod.startswith("OAI."):
            flags.append("-DautoImplicit=false")
        run_result = sp.run(["lean", "-j1", "-s65520", "-E", "hasSorry", *flags, "-Dformat.width=1000000", "-o",
                             name + ".olean", name + ".lean"], cwd=folder, text=True,
                            stdout=sp.PIPE, stderr=sp.STDOUT)
        print(run_result.stdout)
        require(run_result.returncode == 0, "Compilation failed in " + name)
        print("PASS source compilation", name)
    text = run_result.stdout
    reports(text, PROJECT["reports"])
    for bad in ["", text.replace("propext", "sorryAx", 1)]:
        try:
            reports(bad, PROJECT["reports"])
        except RuntimeError:
            continue
        raise RuntimeError("Bad axiom report accepted")
    print("PASS 17 axiom reports, two negative report checks and 20 type controls")
    run(folder, "leanchecker", "--fresh", "-v", REVIEW)
    print("PASS fresh kernel replay including all imports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="compare texts without running Lean")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir()
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1", OMP_NUM_THREADS="1")
    repo = work / "upstream"
    modules = prepare(repo)
    if args.sources_only:
        print("Source checks only. Lean has not been run.")
        return
    version = run(ROOT, "lean", "--version", capture=True)
    require(PROJECT["lean_commit"] in version and "version 4.35.0-rc2," in version, "Lean version")
    print(version)
    prove(work / "proof", repo, libraries(work, repo, modules))


if __name__ == "__main__":
    main()
