/-
Portions adapted from OpenAI's ABC formalization, the proof by Steven Kearney
and work by Left to Solve contributors. See NOTICE and SOURCES.md.
Modified by Javi Lopez with Codex. Licensed under Apache 2.0.
-/
import Solution
import OAI.NumberTheory.ABC.FiniteObstruction
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.Rational.Deduction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
namespace Neighbours

/-- Product of the prime divisors with valuation exactly one. -/
def single (y : ℕ) : ℕ := ∏ p ∈ y.primeFactors with ¬ p ^ 2 ∣ y, p

theorem single_bound {y : ℕ} (hy : 0 < y) : radical y ^ 2 ≤ y * single y := by
  let f (p : ℕ) := if p^2 ∣ y then p^2 else p
  have hd : (∏ p ∈ y.primeFactors, f p) ∣ y := by
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro p hp q hq hn
      have h := Nat.coprime_pow_primes (if p^2 ∣ y then 2 else 1)
        (if q^2 ∣ y then 2 else 1) (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq) hn
      apply Nat.coprime_iff_isRelPrime.mp
      by_cases a : p^2 ∣ y <;> by_cases b : q^2 ∣ y <;> simpa [f,a,b] using h
    · intro p hp
      dsimp [f]
      split
      · assumption
      · exact Nat.dvd_of_mem_primeFactors hp
  suffices radical y ^ 2 = (∏ p ∈ y.primeFactors, f p) * single y by
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hy hd)
  unfold single radical
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h : p ^ 2 ∣ y <;> simp [h,f]
  exact pow_two _

-- Exceptional height estimate from the cited ABC proof, in the form used by Kearney.
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem large_radical (m : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ b : ℕ, 0 < b → 1 + b = c →
      c ^ (4*m+3) < radical (b * c) ^ (4*m+4) := by
  let d : ℝ := 4 * (m : ℝ) + 4
  have h1 : 1 ≤ d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one h1
  obtain ⟨B,hB⟩ := exceptional_bound
    (OAI.NumberTheory.ABC.Rational.forbidden finite_obstruction)
    (η := 1 / d) (one_div_pos.mpr hd) ((div_le_iff₀ hd).mpr (by simpa using h1))
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp B)
  filter_upwards [eventually_ge_atTop N] with c hc
  intro b hb he
  by_contra! h
  let t : Triple := ⟨1, b, c, one_pos, hb, he, Nat.coprime_one_left _⟩
  have hr : 0 < radical (b * c) := Finset.prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).pos
  have hl := Real.log_le_log (by exact_mod_cast (pow_pos hr (4*m+4)) :
      (0 : ℝ) < (radical (b * c) : ℝ) ^ (4*m+4))
      (by exact_mod_cast h : (radical (b * c) : ℝ) ^ (4*m+4) ≤ (c : ℝ) ^ (4*m+3))
  rw [Real.log_pow, Real.log_pow] at hl
  have ht : t.R ≤ (1 - 1 / d) * t.H := by
    change Real.log (radical (1 * b * c)) ≤ (1 - 1 / d) * Real.log c
    rw [one_mul]
    rw [show (1-1/d) * Real.log c = (d-1) * Real.log c / d by field_simp]
    apply (le_div_iff₀ hd).mpr
    unfold d
    push_cast at hl
    linarith
  have hg : Real.exp B < (c : ℝ) := hN.trans_le (by exact_mod_cast hc)
  exact (not_lt_of_ge (hB t ht))
    ((Real.lt_log_iff_exp_lt (by exact_mod_cast t.cpos)).mpr hg)


theorem adjacent {x y c m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hs : radical x ^ (4*m+4) ≤ c) (hle : y ≤ c)
    (hb : c ^ (4*m+3) < radical (x * y) ^ (4*m+4)) :
    c ^ m < single y ^ (m+1) := by
  by_contra! h
  have hr : radical (x * y) ≤ radical x * radical y := by
    unfold radical
    rw [Nat.primeFactors_mul hx.ne' hy.ne', ← Finset.prod_union_inter]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p h =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1).pos)
  have ht : (radical y ^ 2) ^ (m+1) ≤ c ^ (m+1) * c ^ m := by
    apply (Nat.pow_le_pow_left (single_bound hy) _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hle _) h
  apply hb.not_ge
  calc
    _ ≤ (radical x * radical y) ^ (4*m+4) := Nat.pow_le_pow_left hr _
    _ = radical x ^ (4*m+4) * ((radical y ^ 2) ^ (m+1)) ^ 2 := by
      rw [mul_pow,← pow_mul,← pow_mul]
      congr 2
      ring
    _ ≤ c * (c ^ (m+1) * c ^ m) ^ 2 := Nat.mul_le_mul hs (Nat.pow_le_pow_left ht _)
    _ = c ^ (4*m+3) := by ring

/-- Simultaneous lower bounds for the two adjacent products. -/
def both (m x : ℕ) : Prop :=
  (x+1) ^ m < single (x+1) ^ (m+1) ∧ x ^ m < single (x-1) ^ (m+1)

theorem sparse (m : ℕ) :
    ∀ᶠ x : ℕ in atTop, radical x ^ (4*m+4) ≤ x → both m x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (large_radical m)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with x hx hp
  intro hd
  constructor
  · exact adjacent (x:=x) (by omega) (by omega) (hd.trans (by omega)) le_rfl
      (hN (x+1) (by omega) x (by omega) (by omega))
  · have h := hN x hx (x-1) (by omega) (by omega)
    rw [mul_comm (x-1) x] at h
    exact adjacent (by omega) (by omega) hd (by omega) h

/-- The same exponent threshold works simultaneously for every base. -/
theorem powers (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, 2 ≤ b → both m (b ^ n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sparse m)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (4*m+4)] with n hn hm
  intro b hb
  apply hN
  · exact hn.trans ((Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left hb _))
  unfold radical
  rw [Nat.primeFactors_pow _ (by omega)]
  have he : ∏ p ∈ b.primeFactors, p ≤ b :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd b)
  exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right (by omega) hm)

theorem factorials (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, both m n.factorial := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sparse m)
  filter_upwards [eventually_ge_atTop N, Nat.eventually_mul_pow_lt_factorial_sub 1 (4 ^ (4*m+4)) 0] with n hnN hn
  apply hN _ (hnN.trans (Nat.self_le_factorial n))
  have hr : radical (Nat.factorial n) ≤ primorial n := by
    unfold radical primorial
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [hpp.dvd_factorial] at hd
      simp [Finset.mem_filter, Finset.mem_range, hpp]
      omega
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_le
  simp only [one_mul, Nat.sub_zero] at hn
  rw [← pow_mul, mul_comm (4*m+4) n, pow_mul] at hn
  exact (Nat.pow_le_pow_left (hr.trans (primorial_le_four_pow n)) (4*m+4)).trans hn.le


end Neighbours
