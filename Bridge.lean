/- Statements adapted from the Formal Conjectures Authors under Apache 2.0.
   The proof terms invoke Steven Kearney’s development with OpenAI Codex.
   Interface adapted by Javi Lopez with Codex and Claude. -/
import Solution

open Filter
open scoped Nat   -- for FC's `·!` notation only; `open Nat` would make `Full` ambiguous

namespace FC936

/-! ### FC head definitions (namespace changed, dot notation expanded) -/

/-- FC `Nat.Full`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- FC `Nat.Powerful`. -/
abbrev Powerful : ℕ → Prop := Full 2

/-- FC `Erdos936.EventuallyNotPowerful`. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := atTop.Eventually (fun n => ¬ Powerful (a n))

/-! ### Bridges (definitional) -/

theorem full_iff (k n : ℕ) : Full k n ↔ Nat.Full k n := Iff.rfl

theorem powerful_iff (n : ℕ) : Powerful n ↔ Nat.Powerful n := Iff.rfl

theorem eventuallyNotPowerful_iff (a : ℕ → ℕ) :
    EventuallyNotPowerful a ↔ Erdos936.EventuallyNotPowerful a := Iff.rfl

/-! ### FC's four statements, verbatim -/


/-- Is $2^n + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_add_one :
   EventuallyNotPowerful (2 ^ · + 1) :=
  (eventuallyNotPowerful_iff _).2 Erdos936.erdos_936.variants.two_pow_add_one

/-- Is $2^n - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.two_pow_sub_one :
   EventuallyNotPowerful (2 ^ · - 1) :=
  (eventuallyNotPowerful_iff _).2 Erdos936.erdos_936.variants.two_pow_sub_one

/-- Is $n! + 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_add_one :
   EventuallyNotPowerful (·! + 1) :=
  (eventuallyNotPowerful_iff _).2 Erdos936.erdos_936.variants.factorial_add_one

/-- Is $n! - 1$ powerful for finitely many $n$? -/
theorem erdos_936.variants.factorial_sub_one :
   EventuallyNotPowerful (·! - 1) :=
  (eventuallyNotPowerful_iff _).2 Erdos936.erdos_936.variants.factorial_sub_one

end FC936
