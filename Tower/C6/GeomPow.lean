import Mathlib
import Tower.C6.FayLam

/-!
# The Gram rung, step 9 (part 6): closed forms of `Σ n^p Q^n`

Written by `tools/gen_geom_pow.py`.  For `0 ≤ Q < 1`, `u = 1/(1-Q)` and `p = 0, …, 5`:
**`hasSum_pow_geom_p`**: `Σ_n n^p Q^n = pk (p+1) u`.  The recursion `S_p = Q u Σ_n ((n+1)^p - n^p) Q^n` comes from the
index shift (`hasSum_shift_pow`) and the uniqueness of sums (`hasSum_pow_geom_step`).  Also `bernoulli_six_div`:
`B_6/6 = 1/252`.
-/

namespace Tower.C6

open Real

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h2 : Nat.choose 6 2 = 15 := by decide
  have h3 : Nat.choose 6 3 = 20 := by decide
  have h4 : Nat.choose 6 4 = 15 := by decide
  have h5 : Nat.choose 6 5 = 6 := by decide
  have b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, h5, b5]

theorem bernoulli_six_div : (bernoulli 6 : ℝ) / (6 : ℕ) = 1 / 252 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  norm_num

/-- The index shift: `Σ_n (n+1)^p Q^{n+1} = Σ_n n^p Q^n` for `p ≠ 0`. -/
theorem hasSum_shift_pow {Q : ℝ} {p : ℕ} (hp : p ≠ 0) {S : ℝ} (h : HasSum (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) S) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1)) S := by
  have h1 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Q ^ (n + 1))
      (S - ∑ i ∈ Finset.range 1, (i : ℝ) ^ p * Q ^ i) := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow hp, zero_mul, sub_zero] at h1
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Q ^ (n + 1))
      = fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1) := by
    funext n
    rw [Nat.cast_add_one]
  rw [e] at h1
  exact h1

/-- The recursion step: `Σ_n n^p Q^n = Q u T` with `T = Σ_n ((n+1)^p - n^p) Q^n`, `u = 1/(1-Q)`. -/
theorem hasSum_pow_geom_step {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) {p : ℕ} (hp : p ≠ 0) {T : ℝ}
    (hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n) T) :
    HasSum (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) (Q * (1 - Q)⁻¹ * T) := by
  have hnorm : ‖Q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ p * Q ^ n) := summable_pow_mul_geometric_of_norm_lt_one p hnorm
  have h := hs.hasSum
  have hsh := hasSum_shift_pow hp h
  have hc : HasSum (fun n : ℕ => Q * ((n : ℝ) ^ p * Q ^ n + (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n))
      (Q * ((∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) + T)) := (h.add hT).mul_left Q
  have e : (fun n : ℕ => Q * ((n : ℝ) ^ p * Q ^ n + (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) * Q ^ n))
      = fun n : ℕ => ((n : ℝ) + 1) ^ p * Q ^ (n + 1) := by
    funext n
    ring
  rw [e] at hc
  have E := hsh.unique hc
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hS : (∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) = Q * (1 - Q)⁻¹ * T := by
    linear_combination (1 - Q)⁻¹ * E - (∑' n : ℕ, (n : ℝ) ^ p * Q ^ n) * hu
  rw [← hS]
  exact h

theorem hasSum_pow_geom_0 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 0 * Q ^ n) (pk 1 (1 - Q)⁻¹) := by
  have h := hasSum_geometric_of_lt_one h0 h1
  have e : (fun n : ℕ => (n : ℝ) ^ 0 * Q ^ n) = fun n : ℕ => Q ^ n := by
    funext n
    rw [pow_zero, one_mul]
  rw [e, pk_one]
  exact h

theorem hasSum_pow_geom_1 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 1 * Q ^ n) (pk 2 (1 - Q)⁻¹) := by
  have s0 := hasSum_pow_geom_0 h0 h1
  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 1 - (n : ℝ) ^ 1) * Q ^ n)
      (1 * pk 1 (1 - Q)⁻¹) := by
    have hc : HasSum (fun n : ℕ => 1 * ((n : ℝ) ^ 0 * Q ^ n))
        (1 * pk 1 (1 - Q)⁻¹) := (s0.mul_left 1)
    have e : (fun n : ℕ => 1 * ((n : ℝ) ^ 0 * Q ^ n))
        = fun n : ℕ => (((n : ℝ) + 1) ^ 1 - (n : ℝ) ^ 1) * Q ^ n := by
      funext n
      ring
    rw [e] at hc
    exact hc
  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (1 : ℕ) ≠ 0) hT
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hv : Q * (1 - Q)⁻¹ * (1 * pk 1 (1 - Q)⁻¹) = pk 2 (1 - Q)⁻¹ := by
    rw [pk_one, pk_two]
    linear_combination (-(1 * ((1 - Q)⁻¹))) * hu
  rw [hv] at h
  exact h

theorem hasSum_pow_geom_2 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * Q ^ n) (pk 3 (1 - Q)⁻¹) := by
  have s1 := hasSum_pow_geom_1 h0 h1
  have s0 := hasSum_pow_geom_0 h0 h1
  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 2 - (n : ℝ) ^ 2) * Q ^ n)
      (2 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := by
    have hc : HasSum (fun n : ℕ => 2 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        (2 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := ((s1.mul_left 2).add (s0.mul_left 1))
    have e : (fun n : ℕ => 2 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        = fun n : ℕ => (((n : ℝ) + 1) ^ 2 - (n : ℝ) ^ 2) * Q ^ n := by
      funext n
      ring
    rw [e] at hc
    exact hc
  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (2 : ℕ) ≠ 0) hT
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hv : Q * (1 - Q)⁻¹ * (2 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) = pk 3 (1 - Q)⁻¹ := by
    rw [pk_one, pk_two, pk_three]
    linear_combination (-(2 * ((1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 1 * ((1 - Q)⁻¹))) * hu
  rw [hv] at h
  exact h

theorem hasSum_pow_geom_3 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 3 * Q ^ n) (pk 4 (1 - Q)⁻¹) := by
  have s2 := hasSum_pow_geom_2 h0 h1
  have s1 := hasSum_pow_geom_1 h0 h1
  have s0 := hasSum_pow_geom_0 h0 h1
  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3) * Q ^ n)
      (3 * pk 3 (1 - Q)⁻¹ + 3 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := by
    have hc : HasSum (fun n : ℕ => 3 * ((n : ℝ) ^ 2 * Q ^ n) + 3 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        (3 * pk 3 (1 - Q)⁻¹ + 3 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := (((s2.mul_left 3).add (s1.mul_left 3)).add (s0.mul_left 1))
    have e : (fun n : ℕ => 3 * ((n : ℝ) ^ 2 * Q ^ n) + 3 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        = fun n : ℕ => (((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3) * Q ^ n := by
      funext n
      ring
    rw [e] at hc
    exact hc
  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (3 : ℕ) ≠ 0) hT
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hv : Q * (1 - Q)⁻¹ * (3 * pk 3 (1 - Q)⁻¹ + 3 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) = pk 4 (1 - Q)⁻¹ := by
    rw [pk_one, pk_two, pk_three, pk_four]
    linear_combination (-(3 * (2 * (1 - Q)⁻¹ ^ 3 - 3 * (1 - Q)⁻¹ ^ 2 + (1 - Q)⁻¹) + 3 * ((1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 1 * ((1 - Q)⁻¹))) * hu
  rw [hv] at h
  exact h

theorem hasSum_pow_geom_4 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 4 * Q ^ n) (pk 5 (1 - Q)⁻¹) := by
  have s3 := hasSum_pow_geom_3 h0 h1
  have s2 := hasSum_pow_geom_2 h0 h1
  have s1 := hasSum_pow_geom_1 h0 h1
  have s0 := hasSum_pow_geom_0 h0 h1
  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4 - (n : ℝ) ^ 4) * Q ^ n)
      (4 * pk 4 (1 - Q)⁻¹ + 6 * pk 3 (1 - Q)⁻¹ + 4 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := by
    have hc : HasSum (fun n : ℕ => 4 * ((n : ℝ) ^ 3 * Q ^ n) + 6 * ((n : ℝ) ^ 2 * Q ^ n) + 4 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        (4 * pk 4 (1 - Q)⁻¹ + 6 * pk 3 (1 - Q)⁻¹ + 4 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := ((((s3.mul_left 4).add (s2.mul_left 6)).add (s1.mul_left 4)).add (s0.mul_left 1))
    have e : (fun n : ℕ => 4 * ((n : ℝ) ^ 3 * Q ^ n) + 6 * ((n : ℝ) ^ 2 * Q ^ n) + 4 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        = fun n : ℕ => (((n : ℝ) + 1) ^ 4 - (n : ℝ) ^ 4) * Q ^ n := by
      funext n
      ring
    rw [e] at hc
    exact hc
  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (4 : ℕ) ≠ 0) hT
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hv : Q * (1 - Q)⁻¹ * (4 * pk 4 (1 - Q)⁻¹ + 6 * pk 3 (1 - Q)⁻¹ + 4 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) = pk 5 (1 - Q)⁻¹ := by
    rw [pk_one, pk_two, pk_three, pk_four, pk_five]
    linear_combination (-(4 * (6 * (1 - Q)⁻¹ ^ 4 - 12 * (1 - Q)⁻¹ ^ 3 + 7 * (1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 6 * (2 * (1 - Q)⁻¹ ^ 3 - 3 * (1 - Q)⁻¹ ^ 2 + (1 - Q)⁻¹) + 4 * ((1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 1 * ((1 - Q)⁻¹))) * hu
  rw [hv] at h
  exact h

theorem hasSum_pow_geom_5 {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 5 * Q ^ n) (pk 6 (1 - Q)⁻¹) := by
  have s4 := hasSum_pow_geom_4 h0 h1
  have s3 := hasSum_pow_geom_3 h0 h1
  have s2 := hasSum_pow_geom_2 h0 h1
  have s1 := hasSum_pow_geom_1 h0 h1
  have s0 := hasSum_pow_geom_0 h0 h1
  have hT : HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 5 - (n : ℝ) ^ 5) * Q ^ n)
      (5 * pk 5 (1 - Q)⁻¹ + 10 * pk 4 (1 - Q)⁻¹ + 10 * pk 3 (1 - Q)⁻¹ + 5 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := by
    have hc : HasSum (fun n : ℕ => 5 * ((n : ℝ) ^ 4 * Q ^ n) + 10 * ((n : ℝ) ^ 3 * Q ^ n) + 10 * ((n : ℝ) ^ 2 * Q ^ n) + 5 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        (5 * pk 5 (1 - Q)⁻¹ + 10 * pk 4 (1 - Q)⁻¹ + 10 * pk 3 (1 - Q)⁻¹ + 5 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) := (((((s4.mul_left 5).add (s3.mul_left 10)).add (s2.mul_left 10)).add (s1.mul_left 5)).add (s0.mul_left 1))
    have e : (fun n : ℕ => 5 * ((n : ℝ) ^ 4 * Q ^ n) + 10 * ((n : ℝ) ^ 3 * Q ^ n) + 10 * ((n : ℝ) ^ 2 * Q ^ n) + 5 * ((n : ℝ) ^ 1 * Q ^ n) + 1 * ((n : ℝ) ^ 0 * Q ^ n))
        = fun n : ℕ => (((n : ℝ) + 1) ^ 5 - (n : ℝ) ^ 5) * Q ^ n := by
      funext n
      ring
    rw [e] at hc
    exact hc
  have h := hasSum_pow_geom_step h0 h1 (by norm_num : (5 : ℕ) ≠ 0) hT
  have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hv : Q * (1 - Q)⁻¹ * (5 * pk 5 (1 - Q)⁻¹ + 10 * pk 4 (1 - Q)⁻¹ + 10 * pk 3 (1 - Q)⁻¹ + 5 * pk 2 (1 - Q)⁻¹ + 1 * pk 1 (1 - Q)⁻¹) = pk 6 (1 - Q)⁻¹ := by
    rw [pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
    linear_combination (-(5 * (24 * (1 - Q)⁻¹ ^ 5 - 60 * (1 - Q)⁻¹ ^ 4 + 50 * (1 - Q)⁻¹ ^ 3 - 15 * (1 - Q)⁻¹ ^ 2 + (1 - Q)⁻¹) + 10 * (6 * (1 - Q)⁻¹ ^ 4 - 12 * (1 - Q)⁻¹ ^ 3 + 7 * (1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 10 * (2 * (1 - Q)⁻¹ ^ 3 - 3 * (1 - Q)⁻¹ ^ 2 + (1 - Q)⁻¹) + 5 * ((1 - Q)⁻¹ ^ 2 - (1 - Q)⁻¹) + 1 * ((1 - Q)⁻¹))) * hu
  rw [hv] at h
  exact h

end Tower.C6
