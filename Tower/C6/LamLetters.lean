import Mathlib
import Tower.C6.LetterRows

/-!
# The Gram rung, step 9 (part 7): the limits `LamC` are the line letters

With `q = e^{-2πy}`, `y > 0`.  The bilateral series of `cF k q` on the unit circle splits into the positive indices, the
index `0` and the negative indices; the rows of the letters (`hasSum_lc_rows`, `hasSum_ls_rows`) give, for `2 ≤ k ≤ 6`,

`BS (cF k q) (e(x)) = lc + i ls + c0 k + (-1)^k (lc - i ls)`   (`BS_cF_unit`),

hence **`LamC_two`, `LamC_four`, `LamC_six`**: `LamC k q x = -lE k x y`, and **`LamC_three`, `LamC_five`**:
`LamC k q x = -i lO k x y`.  For `k = 1` the decaying part gives `2 i ls 1 x y` (`BS_cFd_unit`) and the Heaviside part
`1/2 + e(x)/(1 - e(x)) = (i/2) cot(πx)` (`half_add_eC`): **`LamC_one_eq`**: `LamC 1 q x = -i (lO 1 x y - cot(πx)/2)`.
-/

namespace Tower.C6

open Real

theorem eC_zpow (x : ℝ) (m : ℤ) : eC x ^ m = eC (m * x) := by
  unfold eC
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem eC_eq (x : ℝ) : eC x = (Real.cos (2 * π * x) : ℂ) + (Real.sin (2 * π * x) : ℂ) * Complex.I := by
  unfold eC
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem eC_pos_pow (x : ℝ) (n : ℕ) :
    eC x ^ ((n : ℤ) + 1)
      = (Real.cos (2 * π * ((n : ℝ) + 1) * x) : ℂ) + (Real.sin (2 * π * ((n : ℝ) + 1) * x) : ℂ) * Complex.I := by
  have e : 2 * π * ((((n : ℤ) + 1 : ℤ) : ℝ) * x) = 2 * π * ((n : ℝ) + 1) * x := by
    push_cast
    ring
  rw [eC_zpow, eC_eq, e]

theorem eC_neg_pow (x : ℝ) (n : ℕ) :
    eC x ^ (-((n : ℤ) + 1))
      = (Real.cos (2 * π * ((n : ℝ) + 1) * x) : ℂ) - (Real.sin (2 * π * ((n : ℝ) + 1) * x) : ℂ) * Complex.I := by
  have e : 2 * π * (((-((n : ℤ) + 1) : ℤ) : ℝ) * x) = -(2 * π * ((n : ℝ) + 1) * x) := by
    push_cast
    ring
  rw [eC_zpow, eC_eq, e, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

theorem cF_succ_eq_rowc {k : ℕ} (hk : k ≠ 1) (q : ℝ) (n : ℕ) : cF k q ((n : ℤ) + 1) = rowc k (q ^ (n + 1)) := by
  have hne : ((n : ℤ) + 1) ≠ 0 := by omega
  rw [cF_of_ne hne, rowc_of_ne_one hk]
  unfold uq
  rw [← Nat.cast_add_one, zpow_natCast]

theorem pk_one_sub {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (u : ℝ) : pk k (1 - u) = (-1) ^ k * pk k u := by
  have hcases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp only [pk_two]
    ring
  · simp only [pk_three]
    ring
  · simp only [pk_four]
    ring
  · simp only [pk_five]
    ring
  · simp only [pk_six]
    ring

theorem cF_neg_succ {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    cF k q (-((n : ℤ) + 1)) = (-1) ^ k * cF k q ((n : ℤ) + 1) := by
  have hne : ((n : ℤ) + 1) ≠ 0 := by omega
  have hne' : -((n : ℤ) + 1) ≠ 0 := by omega
  rw [cF_of_ne hne, cF_of_ne hne', uq_neg hq0 hq1 hne, pk_one_sub hk2 hk6]

theorem exp_neg_two_pi_lt_one {y : ℝ} (hy : 0 < y) : Real.exp (-(2 * π * y)) < 1 := by
  have h2 := mul_pos Real.two_pi_pos hy
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- The bilateral series of `cF k q` on the unit circle, `2 ≤ k ≤ 6`, in terms of the letters. -/
theorem BS_cF_unit {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    BS (cF k (Real.exp (-(2 * π * y)))) (eC x)
      = ((lc k x y : ℝ) : ℂ) + ((ls k x y : ℝ) : ℂ) * Complex.I + ((c0 k : ℝ) : ℂ)
        + (-1) ^ k * (((lc k x y : ℝ) : ℂ) - ((ls k x y : ℝ) : ℂ) * Complex.I) := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have hk1 : k ≠ 1 := by omega
  have hc := Complex.hasSum_ofReal.mpr (hasSum_lc_rows (by omega : 1 ≤ k) hk6 hy x)
  have hs := Complex.hasSum_ofReal.mpr (hasSum_ls_rows (by omega : 1 ≤ k) hk6 hy x)
  have hp : HasSum (fun n : ℕ => ((cF k (Real.exp (-(2 * π * y))) ((n : ℤ) + 1) : ℝ) : ℂ) * eC x ^ ((n : ℤ) + 1))
      (((lc k x y : ℝ) : ℂ) + ((ls k x y : ℝ) : ℂ) * Complex.I) := by
    have h := hc.add (hs.mul_right Complex.I)
    have e : (fun n : ℕ =>
          ((Real.cos (2 * π * ((n : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
            + ((Real.sin (2 * π * ((n : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
              * Complex.I)
        = fun n : ℕ => ((cF k (Real.exp (-(2 * π * y))) ((n : ℤ) + 1) : ℝ) : ℂ) * eC x ^ ((n : ℤ) + 1) := by
      funext n
      rw [eC_pos_pow, cF_succ_eq_rowc hk1, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    rw [← e]
    exact h
  have hn : HasSum
      (fun n : ℕ => ((cF k (Real.exp (-(2 * π * y))) (-((n : ℤ) + 1)) : ℝ) : ℂ) * eC x ^ (-((n : ℤ) + 1)))
      ((-1) ^ k * (((lc k x y : ℝ) : ℂ) - ((ls k x y : ℝ) : ℂ) * Complex.I)) := by
    have h := (hc.sub (hs.mul_right Complex.I)).mul_left ((-1 : ℂ) ^ k)
    have e : (fun n : ℕ => (-1 : ℂ) ^ k *
          (((Real.cos (2 * π * ((n : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
            - ((Real.sin (2 * π * ((n : ℝ) + 1) * x) * rowc k (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
              * Complex.I))
        = fun n : ℕ =>
          ((cF k (Real.exp (-(2 * π * y))) (-((n : ℤ) + 1)) : ℝ) : ℂ) * eC x ^ (-((n : ℤ) + 1)) := by
      funext n
      rw [eC_neg_pow, cF_neg_succ hk2 hk6 hq0 hq1, cF_succ_eq_rowc hk1, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    rw [← e]
    exact h
  have ht : HasSum (fun m : ℤ => ((cF k (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m)
      ((((lc k x y : ℝ) : ℂ) + ((ls k x y : ℝ) : ℂ) * Complex.I)
        + ((cF k (Real.exp (-(2 * π * y))) 0 : ℝ) : ℂ) * eC x ^ (0 : ℤ)
        + (-1) ^ k * (((lc k x y : ℝ) : ℂ) - ((ls k x y : ℝ) : ℂ) * Complex.I)) :=
    HasSum.of_add_one_of_neg_add_one
      (f := fun m : ℤ => ((cF k (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m) hp hn
  show ∑' m : ℤ, ((cF k (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m = _
  rw [ht.tsum_eq, cF_zero, zpow_zero, mul_one]

theorem LamC_two {y : ℝ} (hy : 0 < y) (x : ℝ) :
    LamC 2 (Real.exp (-(2 * π * y))) x = ((-lE 2 x y : ℝ) : ℂ) := by
  rw [LamC_of_ne_one (by norm_num : (2 : ℕ) ≠ 1), BS_cF_unit (by norm_num : 2 ≤ 2) (by norm_num : 2 ≤ 6) hy x,
    c0_two]
  unfold lE
  rw [bernoulli_two_div]
  push_cast
  ring

theorem LamC_four {y : ℝ} (hy : 0 < y) (x : ℝ) :
    LamC 4 (Real.exp (-(2 * π * y))) x = ((-lE 4 x y : ℝ) : ℂ) := by
  rw [LamC_of_ne_one (by norm_num : (4 : ℕ) ≠ 1), BS_cF_unit (by norm_num : 2 ≤ 4) (by norm_num : 4 ≤ 6) hy x,
    c0_four]
  unfold lE
  rw [bernoulli_four_div]
  push_cast
  ring

theorem LamC_six {y : ℝ} (hy : 0 < y) (x : ℝ) :
    LamC 6 (Real.exp (-(2 * π * y))) x = ((-lE 6 x y : ℝ) : ℂ) := by
  rw [LamC_of_ne_one (by norm_num : (6 : ℕ) ≠ 1), BS_cF_unit (by norm_num : 2 ≤ 6) (by norm_num : 6 ≤ 6) hy x,
    c0_six]
  unfold lE
  rw [bernoulli_six_div]
  push_cast
  ring

theorem LamC_three {y : ℝ} (hy : 0 < y) (x : ℝ) :
    LamC 3 (Real.exp (-(2 * π * y))) x = -Complex.I * ((lO 3 x y : ℝ) : ℂ) := by
  rw [LamC_of_ne_one (by norm_num : (3 : ℕ) ≠ 1), BS_cF_unit (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 6) hy x,
    c0_three]
  unfold lO
  push_cast
  ring

theorem LamC_five {y : ℝ} (hy : 0 < y) (x : ℝ) :
    LamC 5 (Real.exp (-(2 * π * y))) x = -Complex.I * ((lO 5 x y : ℝ) : ℂ) := by
  rw [LamC_of_ne_one (by norm_num : (5 : ℕ) ≠ 1), BS_cF_unit (by norm_num : 2 ≤ 5) (by norm_num : 5 ≤ 6) hy x,
    c0_five]
  unfold lO
  push_cast
  ring

theorem cFd_succ (q : ℝ) (n : ℕ) : cFd q ((n : ℤ) + 1) = rowc 1 (q ^ (n + 1)) := by
  have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  unfold cFd
  rw [cF_of_ne hpos.ne', pk_one, hv_of_pos hpos, rowc_one]
  unfold uq
  rw [← Nat.cast_add_one, zpow_natCast]

theorem cFd_neg_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    cFd q (-((n : ℤ) + 1)) = -rowc 1 (q ^ (n + 1)) := by
  have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hneg : -((n : ℤ) + 1) < 0 := by omega
  unfold cFd
  rw [cF_of_ne hneg.ne, pk_one, hv_of_neg hneg, uq_neg hq0 hq1 hpos.ne', rowc_one]
  unfold uq
  rw [← Nat.cast_add_one, zpow_natCast]
  ring

theorem cFd_zero (q : ℝ) : cFd q 0 = 0 := by
  unfold cFd
  rw [cF_zero, c0_one, hv_zero, sub_self]

/-- The decaying part of the weight-one series on the unit circle: `2 i ls 1 x y`. -/
theorem BS_cFd_unit {y : ℝ} (hy : 0 < y) (x : ℝ) :
    BS (cFd (Real.exp (-(2 * π * y)))) (eC x) = 2 * ((ls 1 x y : ℝ) : ℂ) * Complex.I := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have hc := Complex.hasSum_ofReal.mpr (hasSum_lc_rows (le_refl 1) (by norm_num) hy x)
  have hs := Complex.hasSum_ofReal.mpr (hasSum_ls_rows (le_refl 1) (by norm_num) hy x)
  have hp : HasSum (fun n : ℕ => ((cFd (Real.exp (-(2 * π * y))) ((n : ℤ) + 1) : ℝ) : ℂ) * eC x ^ ((n : ℤ) + 1))
      (((lc 1 x y : ℝ) : ℂ) + ((ls 1 x y : ℝ) : ℂ) * Complex.I) := by
    have h := hc.add (hs.mul_right Complex.I)
    have e : (fun n : ℕ =>
          ((Real.cos (2 * π * ((n : ℝ) + 1) * x) * rowc 1 (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
            + ((Real.sin (2 * π * ((n : ℝ) + 1) * x) * rowc 1 (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
              * Complex.I)
        = fun n : ℕ => ((cFd (Real.exp (-(2 * π * y))) ((n : ℤ) + 1) : ℝ) : ℂ) * eC x ^ ((n : ℤ) + 1) := by
      funext n
      rw [eC_pos_pow, cFd_succ, Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    rw [← e]
    exact h
  have hn : HasSum
      (fun n : ℕ => ((cFd (Real.exp (-(2 * π * y))) (-((n : ℤ) + 1)) : ℝ) : ℂ) * eC x ^ (-((n : ℤ) + 1)))
      ((-1 : ℂ) * (((lc 1 x y : ℝ) : ℂ) - ((ls 1 x y : ℝ) : ℂ) * Complex.I)) := by
    have h := (hc.sub (hs.mul_right Complex.I)).mul_left (-1 : ℂ)
    have e : (fun n : ℕ => (-1 : ℂ) *
          (((Real.cos (2 * π * ((n : ℝ) + 1) * x) * rowc 1 (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
            - ((Real.sin (2 * π * ((n : ℝ) + 1) * x) * rowc 1 (Real.exp (-(2 * π * y)) ^ (n + 1)) : ℝ) : ℂ)
              * Complex.I))
        = fun n : ℕ =>
          ((cFd (Real.exp (-(2 * π * y))) (-((n : ℤ) + 1)) : ℝ) : ℂ) * eC x ^ (-((n : ℤ) + 1)) := by
      funext n
      rw [eC_neg_pow, cFd_neg_succ hq0 hq1, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [← e]
    exact h
  have ht : HasSum (fun m : ℤ => ((cFd (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m)
      ((((lc 1 x y : ℝ) : ℂ) + ((ls 1 x y : ℝ) : ℂ) * Complex.I)
        + ((cFd (Real.exp (-(2 * π * y))) 0 : ℝ) : ℂ) * eC x ^ (0 : ℤ)
        + (-1 : ℂ) * (((lc 1 x y : ℝ) : ℂ) - ((ls 1 x y : ℝ) : ℂ) * Complex.I)) :=
    HasSum.of_add_one_of_neg_add_one
      (f := fun m : ℤ => ((cFd (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m) hp hn
  show ∑' m : ℤ, ((cFd (Real.exp (-(2 * π * y))) m : ℝ) : ℂ) * eC x ^ m = _
  rw [ht.tsum_eq, cFd_zero, Complex.ofReal_zero, zero_mul]
  ring

/-- The Heaviside part: `1/2 + e(x)/(1 - e(x)) = (i/2) cot(πx)` for `e(x) ≠ 1`. -/
theorem half_add_eC {x : ℝ} (hx : eC x ≠ 1) :
    (1 / 2 : ℂ) + eC x * (1 - eC x)⁻¹ = Complex.I / 2 * ((Real.cot (π * x) : ℝ) : ℂ) := by
  have he : Complex.exp (2 * Complex.I * ((π * x : ℝ) : ℂ)) = eC x := by
    unfold eC
    congr 1
    push_cast
    ring
  have hd : (1 - eC x) * (1 - eC x)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hx))
  rw [Complex.ofReal_cot, Complex.cot_eq_exp_ratio, he, div_eq_mul_inv (eC x + 1) (Complex.I * (1 - eC x)),
    mul_inv Complex.I (1 - eC x), Complex.inv_I]
  linear_combination (1 / 2 * (eC x + 1) * (1 - eC x)⁻¹) * Complex.I_mul_I + (-(1 / 2 : ℂ)) * hd

/-- **The weight-one limit**: `LamC 1 q x = -i (lO 1 x y - cot(πx)/2)` for `e(x) ≠ 1`. -/
theorem LamC_one_eq {y : ℝ} (hy : 0 < y) {x : ℝ} (hx : eC x ≠ 1) :
    LamC 1 (Real.exp (-(2 * π * y))) x
      = -Complex.I * ((lO 1 x y - Real.cot (π * x) / 2 : ℝ) : ℂ) := by
  rw [LamC_one, BS_cFd_unit hy x, half_add_eC hx]
  unfold lO
  push_cast
  ring

end Tower.C6
