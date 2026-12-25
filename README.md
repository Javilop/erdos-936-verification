# Powerful neighbours of powers and factorials

[Problem 936](https://erdosproblemaday.com/problem/936) · [Source and credits](SOURCES.md) · [All four statements](Bridge.lean) · [Additional bounds](Single.lean) · [Public check](https://github.com/Javilop/erdos-936-verification/actions/workflows/verify.yml)

A positive integer is powerful when every prime that divides it also divides it at least twice. For each of the four sequences below, only finitely many indices give powerful numbers. [Steven Kearney's proof with OpenAI Codex](https://github.com/steven-khimba/palomar936/blob/54135e8a65b7e07f5342c5704538535021c88e47/Solution.lean) establishes this from the Lean proof of abc by OpenAI. The verification imports the proof of abc.

| Sequence | Lean declaration in `FC936.erdos_936.variants` |
|---|---|
| $2^n+1$ | `two_pow_add_one` |
| $2^n-1$ | `two_pow_sub_one` |
| $n!+1$ | `factorial_add_one` |
| $n!-1$ | `factorial_sub_one` |

## A quantitative consequence for every base

Let $S(y)$ be the product of primes dividing $y$ exactly once, with empty product one. [Single.lean](Single.lean) proves the following uniform bounds. Fix an integer $m\ge0$. For every sufficiently large $n$, put $x=n!$ or $x=b^n$ for **any** integer $b\ge 2$. The same threshold works for all those choices. Then

$$S(x+1)^{m+1}>(x+1)^m,\qquad S(x-1)^{m+1}>x^m.$$

This quantifies the size of the product. It gives no numerical upper bound on the exceptional indices. The estimate uses the classical radical argument. We make no priority claim for it.

Write $r$ for the radical. For any large enough consecutive positive integers with larger member $c$, the product of the pair has radical whose $(4m+4)$-th power exceeds $c^{4m+3}$ by abc at defect $1/(4m+4)$. If one member $x$ satisfies $r(x)^{4m+4}\le x$, and the other member $y$ had $S(y)^{m+1}\le c^m$, then $r(y)^2\le yS(y)$ would give

$$r(xy)^{4m+4}\le r(x)^{4m+4}(r(y)^2)^{2m+2}\le c(c^{m+1}c^m)^2=c^{4m+3}.$$

This contradiction proves the bound. For powers use $r(b^n)\le b$ and $n\ge4m+4$. For factorials use $r(n!)\le 4^n$ and the eventual domination of fixed exponential functions by the factorial.

## Reproduction

Run `python3 verify.py` in a clean checkout with Python 3.11+, Git, Lean 4.35.0-rc2 and its bundled Lake on PATH. The [workflow](.github/workflows/verify.yml) records the release digest. Each run creates a new `.work` directory. For the source comparison alone, use `python3 verify.py --sources-only` in a separate clean checkout.

The checker verifies the pinned files, resolves imports, compares the four statements and three definitions, and compiles the 507 imported proof modules from source. It then builds the three local files, checks 17 axiom reports and exercises 20 type changes, seven textual mutations and two damaged reports. The only permitted dependencies in the reports are propositional extensionality, classical choice and the quotient axiom. The last step runs `leanchecker --fresh -v Review936`.

[Review936.lean](Review936.lean) checks that the specified proof terms fail at the changed types. Rejection of a proof term does not by itself establish the negation of the changed statement.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
