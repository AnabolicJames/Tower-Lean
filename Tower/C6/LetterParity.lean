import Mathlib
import Tower.C6.LamLetters

/-!
# The Gram rung, step 9 (part 8a): parity of the line letters

`lc`, `lE` are even and `ls`, `lO` are odd in the argument `x`; `lO k 0 = 0`; `cot (π (-x)) = -cot (π x)`;
`eC x ≠ 1` for `0 < |x| < 1`.  These turn the limits `LamC k q (p t)` at negative multiples of `t` into the letters at
positive multiples.
-/

namespace Tower.C6

open Real

theorem lc_neg (k : ℕ) (x y : ℝ) : lc k (-x) y = lc k x y := by
  have e : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * -x) * ew y p
      = ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    intro p
    rw [show 2 * π * ((p.1 : ℝ) + 1) * -x = -(2 * π * ((p.1 : ℝ) + 1) * x) from by ring, Real.cos_neg]
  unfold lc
  exact tsum_congr e

theorem ls_neg (k : ℕ) (x y : ℝ) : ls k (-x) y = -ls k x y := by
  have e : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * -x) * ew y p
      = -(((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) := by
    intro p
    rw [show 2 * π * ((p.1 : ℝ) + 1) * -x = -(2 * π * ((p.1 : ℝ) + 1) * x) from by ring, Real.sin_neg]
    ring
  unfold ls
  exact (tsum_congr e).trans tsum_neg

theorem ls_zero (k : ℕ) (y : ℝ) : ls k 0 y = 0 := by
  have e : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * 0) * ew y p = 0 := by
    intro p
    rw [mul_zero, Real.sin_zero, mul_zero, zero_mul]
  unfold ls
  exact (tsum_congr e).trans tsum_zero

/-- The letters of even weight are even in the argument. -/
theorem lE_neg (k : ℕ) (x y : ℝ) : lE k (-x) y = lE k x y := by
  unfold lE
  rw [lc_neg]

/-- The letters of odd weight are odd in the argument. -/
theorem lO_neg (k : ℕ) (x y : ℝ) : lO k (-x) y = -lO k x y := by
  unfold lO
  rw [ls_neg]
  ring

theorem lO_zero (k : ℕ) (y : ℝ) : lO k 0 y = 0 := by
  unfold lO
  rw [ls_zero, mul_zero]

theorem cot_pi_neg (x : ℝ) : Real.cot (π * -x) = -Real.cot (π * x) := by
  rw [mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

theorem eC_re (x : ℝ) : (eC x).re = Real.cos (2 * π * x) := by
  unfold eC
  exact Complex.exp_ofReal_mul_I_re _

theorem eC_ne_one_of_abs {x : ℝ} (h0 : x ≠ 0) (h1 : -1 < x) (h2 : x < 1) : eC x ≠ 1 := by
  intro h
  have hc : Real.cos (2 * π * x) = 1 := by rw [← eC_re, h, Complex.one_re]
  have hp := Real.pi_pos
  have ha : -(2 * π) < 2 * π * x := by nlinarith [mul_pos hp (by linarith : (0 : ℝ) < x + 1)]
  have hb : 2 * π * x < 2 * π := by nlinarith [mul_pos hp (by linarith : (0 : ℝ) < 1 - x)]
  have hx := (Real.cos_eq_one_iff_of_lt_of_lt ha hb).mp hc
  rcases mul_eq_zero.mp hx with h3 | h3
  · linarith
  · exact h0 h3

/-- `e(x) ≠ 1` for `0 < x < 1`. -/
theorem eC_ne_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : eC x ≠ 1 :=
  eC_ne_one_of_abs (ne_of_gt h0) (by linarith) h1

/-- `e(-x) ≠ 1` for `0 < x < 1`. -/
theorem eC_neg_ne_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : eC (-x) ≠ 1 :=
  eC_ne_one_of_abs (neg_ne_zero.mpr (ne_of_gt h0)) (by linarith) (by linarith)

end Tower.C6
