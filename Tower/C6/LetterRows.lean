import Mathlib
import Tower.C6.GeomPow

/-!
# The Gram rung, step 9 (part 6): the rows of the line letters in closed form

With `q = e^{-2πy}`: `ew y (m, n) = (q^{m+1})^{n+1}` (`ew_eq_pow`), and the row sums of the letters are
`Σ_n (n+1)^{k-1} ew y (m, n) = rowc k (q^{m+1})` with `rowc k Q = pk k (1/(1-Q)) - [k = 1]` (`hasSum_row`, `1 ≤ k ≤ 6`).
Hence **`hasSum_lc_rows`**, **`hasSum_ls_rows`**: `lc k x y = Σ_m cos(2π(m+1)x) rowc k (q^{m+1})` and the same for `ls`
with the sine.
-/

namespace Tower.C6

open Real

theorem ew_eq_pow (y : ℝ) (m n : ℕ) : ew y (m, n) = (Real.exp (-(2 * π * y)) ^ (m + 1)) ^ (n + 1) := by
  show Real.exp (-(2 * π * ((m : ℝ) + 1) * ((n : ℝ) + 1) * y)) = (Real.exp (-(2 * π * y)) ^ (m + 1)) ^ (n + 1)
  rw [← pow_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The row sum of a letter in closed form: `p_k(1/(1-Q)) - [k = 1]`. -/
noncomputable def rowc (k : ℕ) (Q : ℝ) : ℝ := pk k (1 - Q)⁻¹ - (if k = 1 then 1 else 0)

theorem rowc_one (Q : ℝ) : rowc 1 Q = (1 - Q)⁻¹ - 1 := by
  unfold rowc
  rw [pk_one, if_pos rfl]

theorem rowc_of_ne_one {k : ℕ} (hk : k ≠ 1) (Q : ℝ) : rowc k Q = pk k (1 - Q)⁻¹ := by
  unfold rowc
  rw [if_neg hk, sub_zero]

theorem hasSum_row_pow {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * Q ^ (n + 1)) (rowc k Q) := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := (hasSum_geometric_of_lt_one h0 h1).mul_left Q
    have hu : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have e : (fun n : ℕ => Q * Q ^ n) = fun n : ℕ => ((n : ℝ) + 1) ^ (1 - 1) * Q ^ (n + 1) := by
      funext n
      rw [Nat.sub_self, pow_zero, one_mul, pow_succ, mul_comm]
    have hv : Q * (1 - Q)⁻¹ = rowc 1 Q := by
      rw [rowc_one]
      linear_combination (-1 : ℝ) * hu
    rw [e, hv] at h
    exact h
  · have h := hasSum_shift_pow (by norm_num : (1 : ℕ) ≠ 0) (hasSum_pow_geom_1 h0 h1)
    rw [← rowc_of_ne_one (by norm_num : (2 : ℕ) ≠ 1)] at h
    exact h
  · have h := hasSum_shift_pow (by norm_num : (2 : ℕ) ≠ 0) (hasSum_pow_geom_2 h0 h1)
    rw [← rowc_of_ne_one (by norm_num : (3 : ℕ) ≠ 1)] at h
    exact h
  · have h := hasSum_shift_pow (by norm_num : (3 : ℕ) ≠ 0) (hasSum_pow_geom_3 h0 h1)
    rw [← rowc_of_ne_one (by norm_num : (4 : ℕ) ≠ 1)] at h
    exact h
  · have h := hasSum_shift_pow (by norm_num : (4 : ℕ) ≠ 0) (hasSum_pow_geom_4 h0 h1)
    rw [← rowc_of_ne_one (by norm_num : (5 : ℕ) ≠ 1)] at h
    exact h
  · have h := hasSum_shift_pow (by norm_num : (5 : ℕ) ≠ 0) (hasSum_pow_geom_5 h0 h1)
    rw [← rowc_of_ne_one (by norm_num : (6 : ℕ) ≠ 1)] at h
    exact h

/-- The row sums of the letters: `Σ_n (n+1)^{k-1} e^{-2π(m+1)(n+1)y} = rowc k (q^{m+1})`. -/
theorem hasSum_row {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {y : ℝ} (hy : 0 < y) (m : ℕ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * ew y (m, n)) (rowc k (Real.exp (-(2 * π * y)) ^ (m + 1))) := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 : Real.exp (-(2 * π * y)) < 1 := by
    have h2 := mul_pos Real.two_pi_pos hy
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hQ0 : 0 ≤ Real.exp (-(2 * π * y)) ^ (m + 1) := (pow_pos hq0 _).le
  have hQ1 : Real.exp (-(2 * π * y)) ^ (m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)
  have h := hasSum_row_pow hk1 hk6 hQ0 hQ1
  have e : (fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * (Real.exp (-(2 * π * y)) ^ (m + 1)) ^ (n + 1))
      = fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * ew y (m, n) := by
    funext n
    rw [ew_eq_pow]
  rw [e] at h
  exact h

/-- `lc k x y = Σ_m cos(2π(m+1)x) rowc k (q^{m+1})`. -/
theorem hasSum_lc_rows {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (m + 1)))
      (lc k x y) := by
  have hs : HasSum
      (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (lc k x y) := (summable_lc_term (k - 1) hy x).hasSum
  refine HasSum.prod_fiberwise hs (fun m => ?_)
  have hr := (hasSum_row hk1 hk6 hy m).mul_left (Real.cos (2 * π * ((m : ℝ) + 1) * x))
  have e : (fun n : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) * (((n : ℝ) + 1) ^ (k - 1) * ew y (m, n)))
      = fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((m : ℝ) + 1) * x) * ew y (m, n) := by
    funext n
    ring
  rw [e] at hr
  exact hr

/-- `ls k x y = Σ_m sin(2π(m+1)x) rowc k (q^{m+1})`. -/
theorem hasSum_ls_rows {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (m + 1)))
      (ls k x y) := by
  have hs : HasSum
      (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (ls k x y) := (summable_ls_term (k - 1) hy x).hasSum
  refine HasSum.prod_fiberwise hs (fun m => ?_)
  have hr := (hasSum_row hk1 hk6 hy m).mul_left (Real.sin (2 * π * ((m : ℝ) + 1) * x))
  have e : (fun n : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) * (((n : ℝ) + 1) ^ (k - 1) * ew y (m, n)))
      = fun n : ℕ => ((n : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((m : ℝ) + 1) * x) * ew y (m, n) := by
    funext n
    ring
  rw [e] at hr
  exact hr

end Tower.C6
