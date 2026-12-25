import Bridge
import Single

open Filter Neighbours
open scoped Nat

#print axioms Erdos936.erdos_936.variants.two_pow_add_one
#print axioms Erdos936.erdos_936.variants.two_pow_sub_one
#print axioms Erdos936.erdos_936.variants.factorial_add_one
#print axioms Erdos936.erdos_936.variants.factorial_sub_one
#print axioms FC936.full_iff
#print axioms FC936.powerful_iff
#print axioms FC936.eventuallyNotPowerful_iff
#print axioms FC936.erdos_936.variants.two_pow_add_one
#print axioms FC936.erdos_936.variants.two_pow_sub_one
#print axioms FC936.erdos_936.variants.factorial_add_one
#print axioms FC936.erdos_936.variants.factorial_sub_one
#print axioms Neighbours.single_bound
#print axioms Neighbours.large_radical
#print axioms Neighbours.adjacent
#print axioms Neighbours.sparse
#print axioms Neighbours.powers
#print axioms Neighbours.factorials

-- Each changed type must itself elaborate.
example : True := by
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => 2 ^ n)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_add_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => (2 ^ n + 1) ^ 2)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_add_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, FC936.Powerful (2 ^ n + 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_add_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ¬ FC936.Full 1 (2 ^ n + 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_add_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => 2 ^ n)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_sub_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => (2 ^ n - 1) ^ 2)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_sub_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, FC936.Powerful (2 ^ n - 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_sub_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ¬ FC936.Full 1 (2 ^ n - 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.two_pow_sub_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => n.factorial)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_add_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => (n.factorial + 1) ^ 2)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_add_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, FC936.Powerful (n.factorial + 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_add_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ¬ FC936.Full 1 (n.factorial + 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_add_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => n.factorial)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_sub_one
  let _target : Prop := FC936.EventuallyNotPowerful (fun n => (n.factorial - 1) ^ 2)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_sub_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, FC936.Powerful (n.factorial - 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_sub_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ¬ FC936.Full 1 (n.factorial - 1)
  fail_if_success
    have _changed : _target := FC936.erdos_936.variants.factorial_sub_one
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 1 ≤ b → both 1 (b ^ n)
  fail_if_success
    have _changed : _target := powers 1
  let _target : Prop := ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b → both 2 (b ^ n)
  fail_if_success
    have _changed : _target := powers 1
  let _target : Prop := ∀ᶠ n : ℕ in atTop, both 1 (n.factorial + 1)
  fail_if_success
    have _changed : _target := factorials 1
  let _target : Prop := ∀ᶠ n : ℕ in atTop, both 2 n.factorial
  fail_if_success
    have _changed : _target := factorials 1
  trivial
