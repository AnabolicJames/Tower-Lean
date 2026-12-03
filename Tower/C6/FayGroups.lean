import Mathlib
import Tower.C6.LetterParity

/-!
# The Gram rung, step 9 (part 8): the product identities of the groups of `fLd`

Written by `tools/gen_fay_groups.py`.  The products of a primitive with a letter in the derivative of `fL`
(`Tower/C6/FLDeriv.lean`) collect into fifteen groups; five vanish identically and the other ten fall into five classes
up to a factor.  With `X_1(p) = lO 1 (p t) y - cone (p t)`, `X_k(p) = lE k (p t) y` (`k` even), `X_k(p) = lO k (p t) y`
(`k` odd), each class is an identity `Σ c X_a(p) X_b(p') = Σ c' X_w(m)` for `0 < t < 1/3`, `y > 0`:
the products of two line letters of total weight `w` are a combination of single letters of weight `w` at `0, t, 2t, 3t`.
Each is a combination of instances of Fay's identity (`fayL_i_j`, `fayLreg_i_j`) with the limits identified with the
letters (`LamC_two`, …, `LamC_one_eq`).
-/

namespace Tower.C6

open Real

/-- The product identity of the groups lf (3, a), lf (3, b) of `fLd` (factors 6144, 24576), weight 6. -/
theorem fayGroup_w6a {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :
    12 * (lE 2 (3 * t) y * lE 4 0 y) + (-12) * (lE 2 (3 * t) y * lE 4 (3 * t) y) + (-12) * (lO 3 (3 * t) y * lO 3 (3 * t) y)
      = 1 * lE 6 0 y + (-1) * lE 6 (3 * t) y := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have h1 := fayLreg_1_3 hq0 hq1 (x1 := -(3 * t)) (x2 := 3 * t) en3 ep3
  rw [(show -(3 * t) + 3 * t = 0 from by ring)] at h1
  simp only [LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,
    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,
    lE_neg, lO_neg, cot_pi_neg, lO_zero] at h1
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero] at h1
  have key : ((((12 * (lE 2 (3 * t) y * lE 4 0 y) + (-12) * (lE 2 (3 * t) y * lE 4 (3 * t) y) + (-12) * (lO 3 (3 * t) y * lO 3 (3 * t) y)) - (1 * lE 6 0 y + (-1) * lE 6 (3 * t) y) : ℝ)) : ℂ) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (-12) * h1
      + (-12 * ((lO 3 (3 * t) y : ℝ) : ℂ) ^ 2) * Complex.I_mul_I
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp key)

/-- The product identity of the groups lf (3, c) of `fLd` (factors 3072/5), weight 6. -/
theorem fayGroup_w6b {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :
    360 * ((lO 1 t y - cone t) * lO 5 t y) + (-360) * ((lO 1 t y - cone t) * lO 5 (2 * t) y) + 120 * ((lO 1 t y - cone t) * lO 5 (3 * t) y) + (-540) * ((lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) + (-540) * ((lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) + 1020 * (lE 2 t y * lE 4 0 y) + (-540) * (lE 2 t y * lE 4 t y) + (-900) * (lE 2 t y * lE 4 (2 * t) y) + 420 * (lE 2 t y * lE 4 (3 * t) y) + (-900) * (lE 2 (3 * t) y * lE 4 t y) + (-1260) * (lE 2 (3 * t) y * lE 4 (2 * t) y) + (-900) * (lO 3 t y * lO 3 t y) + (-360) * (lO 3 t y * lO 3 (2 * t) y) + (-60) * (lO 3 t y * lO 3 (3 * t) y) + (-600) * (lO 3 (2 * t) y * lO 3 (3 * t) y)
      = 25 * lE 6 0 y + 210 * lE 6 t y + 150 * lE 6 (2 * t) y + (-7) * lE 6 (3 * t) y := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have h1 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := -t) en1 en1
    (by rw [(show -t + -t = -(2 * t) from by ring)]; exact en2)
  rw [(show -t + -t = -(2 * t) from by ring)] at h1
  have h2 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h2
  have h3 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := 2 * t) en1 ep2
    (by rw [(show -t + 2 * t = t from by ring)]; exact ep1)
  rw [(show -t + 2 * t = t from by ring)] at h3
  have h4 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := 3 * t) en1 ep3
    (by rw [(show -t + 3 * t = 2 * t from by ring)]; exact ep2)
  rw [(show -t + 3 * t = 2 * t from by ring)] at h4
  have h5 := fayL_0_4 hq0 hq1 (x1 := -(2 * t)) (x2 := -t) en2 en1
    (by rw [(show -(2 * t) + -t = -(3 * t) from by ring)]; exact en3)
  rw [(show -(2 * t) + -t = -(3 * t) from by ring)] at h5
  have h6 := fayL_1_3 hq0 hq1 (x1 := -t) (x2 := -t) en1 en1
    (by rw [(show -t + -t = -(2 * t) from by ring)]; exact en2)
  rw [(show -t + -t = -(2 * t) from by ring)] at h6
  have h7 := fayL_1_3 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h7
  have h8 := fayL_1_3 hq0 hq1 (x1 := -t) (x2 := 3 * t) en1 ep3
    (by rw [(show -t + 3 * t = 2 * t from by ring)]; exact ep2)
  rw [(show -t + 3 * t = 2 * t from by ring)] at h8
  have h9 := fayLreg_0_4 hq0 hq1 (x1 := -t) (x2 := t) en1 ep1
  rw [(show -t + t = 0 from by ring)] at h9
  have h10 := fayLreg_1_3 hq0 hq1 (x1 := -t) (x2 := t) en1 ep1
  rw [(show -t + t = 0 from by ring)] at h10
  simp only [LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,
    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,
    lE_neg, lO_neg, cot_pi_neg, lO_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have key : ((((360 * ((lO 1 t y - cone t) * lO 5 t y) + (-360) * ((lO 1 t y - cone t) * lO 5 (2 * t) y) + 120 * ((lO 1 t y - cone t) * lO 5 (3 * t) y) + (-540) * ((lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) + (-540) * ((lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) + 1020 * (lE 2 t y * lE 4 0 y) + (-540) * (lE 2 t y * lE 4 t y) + (-900) * (lE 2 t y * lE 4 (2 * t) y) + 420 * (lE 2 t y * lE 4 (3 * t) y) + (-900) * (lE 2 (3 * t) y * lE 4 t y) + (-1260) * (lE 2 (3 * t) y * lE 4 (2 * t) y) + (-900) * (lO 3 t y * lO 3 t y) + (-360) * (lO 3 t y * lO 3 (2 * t) y) + (-60) * (lO 3 t y * lO 3 (3 * t) y) + (-600) * (lO 3 (2 * t) y * lO 3 (3 * t) y)) - (25 * lE 6 0 y + 210 * lE 6 t y + 150 * lE 6 (2 * t) y + (-7) * lE 6 (3 * t) y) : ℝ)) : ℂ) = 0 := by
    rw [cone_eq ht0 (by linarith), cone_eq (x := 3 * t) (by linarith) (by linarith)]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (-320) * h1 + 420 * h2 + 40 * h3 + (-300) * h4 + (-100) * h5 + (-320) * h6 + 860 * h7 + (-400) * h8 + 120 * h9 + (-660) * h10
      + (-180 * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) + 180 * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) - 60 * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 (3 * t) y : ℝ) : ℂ) + 270 * ((Real.cot (π * (3 * t)) : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) + 270 * ((Real.cot (π * (3 * t)) : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) + 360 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) - 360 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) + 120 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 (3 * t) y : ℝ) : ℂ) - 540 * ((lO 1 (3 * t) y : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) - 540 * ((lO 1 (3 * t) y : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) - 900 * ((lO 3 t y : ℝ) : ℂ) ^ 2 - 360 * ((lO 3 t y : ℝ) : ℂ) * ((lO 3 (2 * t) y : ℝ) : ℂ) - 60 * ((lO 3 t y : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ) - 600 * ((lO 3 (2 * t) y : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ)) * Complex.I_mul_I
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp key)

/-- The product identity of the groups lf (5, a), lf (5, b) of `fLd` (factors -55296, -55296), weight 4. -/
theorem fayGroup_w4 {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :
    6 * ((lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) + 6 * (lE 2 (3 * t) y * lE 2 (3 * t) y)
      = (-3) * lE 4 0 y + (-2) * lE 4 (3 * t) y := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have h1 := fayLreg_0_2 hq0 hq1 (x1 := -(3 * t)) (x2 := 3 * t) en3 ep3
  rw [(show -(3 * t) + 3 * t = 0 from by ring)] at h1
  simp only [LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,
    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,
    lE_neg, lO_neg, cot_pi_neg, lO_zero] at h1
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero] at h1
  have key : ((((6 * ((lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) + 6 * (lE 2 (3 * t) y * lE 2 (3 * t) y)) - ((-3) * lE 4 0 y + (-2) * lE 4 (3 * t) y) : ℝ)) : ℂ) = 0 := by
    rw [cone_eq (x := 3 * t) (by linarith) (by linarith)]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination 6 * h1
      + (-3 * ((Real.cot (π * (3 * t)) : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ) + 6 * ((lO 1 (3 * t) y : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ)) * Complex.I_mul_I
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp key)

/-- The product identity of the groups pf (3, c) of `fLd` (factors 73728), weight 6. -/
theorem fayGroup_w6c {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :
    3 * ((lO 1 t y - cone t) * lO 5 t y) + (-3) * ((lO 1 t y - cone t) * lO 5 (2 * t) y) + 1 * ((lO 1 t y - cone t) * lO 5 (3 * t) y) + 8 * (lE 2 t y * lE 4 0 y) + (-4) * (lE 2 t y * lE 4 t y) + (-8) * (lE 2 t y * lE 4 (2 * t) y) + 4 * (lE 2 t y * lE 4 (3 * t) y) + (-2) * (lE 2 (2 * t) y * lE 4 0 y) + (-2) * (lE 2 (2 * t) y * lE 4 t y) + 2 * (lE 2 (2 * t) y * lE 4 (2 * t) y) + 2 * (lE 2 (2 * t) y * lE 4 (3 * t) y) + (-7) * (lO 3 t y * lO 3 t y) + (-5) * (lO 3 t y * lO 3 (2 * t) y) + 3 * (lO 3 t y * lO 3 (3 * t) y) + 2 * (lO 3 (2 * t) y * lO 3 (2 * t) y) + 3 * (lO 3 (2 * t) y * lO 3 (3 * t) y)
      = 0 := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have h1 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := -t) en1 en1
    (by rw [(show -t + -t = -(2 * t) from by ring)]; exact en2)
  rw [(show -t + -t = -(2 * t) from by ring)] at h1
  have h2 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h2
  have h3 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := 2 * t) en1 ep2
    (by rw [(show -t + 2 * t = t from by ring)]; exact ep1)
  rw [(show -t + 2 * t = t from by ring)] at h3
  have h4 := fayL_0_4 hq0 hq1 (x1 := -t) (x2 := 3 * t) en1 ep3
    (by rw [(show -t + 3 * t = 2 * t from by ring)]; exact ep2)
  rw [(show -t + 3 * t = 2 * t from by ring)] at h4
  have h5 := fayL_0_4 hq0 hq1 (x1 := -(2 * t)) (x2 := -t) en2 en1
    (by rw [(show -(2 * t) + -t = -(3 * t) from by ring)]; exact en3)
  rw [(show -(2 * t) + -t = -(3 * t) from by ring)] at h5
  have h6 := fayL_1_3 hq0 hq1 (x1 := -t) (x2 := -t) en1 en1
    (by rw [(show -t + -t = -(2 * t) from by ring)]; exact en2)
  rw [(show -t + -t = -(2 * t) from by ring)] at h6
  have h7 := fayL_1_3 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h7
  have h8 := fayLreg_0_4 hq0 hq1 (x1 := -t) (x2 := t) en1 ep1
  rw [(show -t + t = 0 from by ring)] at h8
  have h9 := fayLreg_1_3 hq0 hq1 (x1 := -t) (x2 := t) en1 ep1
  rw [(show -t + t = 0 from by ring)] at h9
  have h10 := fayLreg_1_3 hq0 hq1 (x1 := -(2 * t)) (x2 := 2 * t) en2 ep2
  rw [(show -(2 * t) + 2 * t = 0 from by ring)] at h10
  simp only [LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,
    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,
    lE_neg, lO_neg, cot_pi_neg, lO_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have key : ((((3 * ((lO 1 t y - cone t) * lO 5 t y) + (-3) * ((lO 1 t y - cone t) * lO 5 (2 * t) y) + 1 * ((lO 1 t y - cone t) * lO 5 (3 * t) y) + 8 * (lE 2 t y * lE 4 0 y) + (-4) * (lE 2 t y * lE 4 t y) + (-8) * (lE 2 t y * lE 4 (2 * t) y) + 4 * (lE 2 t y * lE 4 (3 * t) y) + (-2) * (lE 2 (2 * t) y * lE 4 0 y) + (-2) * (lE 2 (2 * t) y * lE 4 t y) + 2 * (lE 2 (2 * t) y * lE 4 (2 * t) y) + 2 * (lE 2 (2 * t) y * lE 4 (3 * t) y) + (-7) * (lO 3 t y * lO 3 t y) + (-5) * (lO 3 t y * lO 3 (2 * t) y) + 3 * (lO 3 t y * lO 3 (3 * t) y) + 2 * (lO 3 (2 * t) y * lO 3 (2 * t) y) + 3 * (lO 3 (2 * t) y * lO 3 (3 * t) y)) - (0) : ℝ)) : ℂ) = 0 := by
    rw [cone_eq ht0 (by linarith)]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (-(8 / 3)) * h1 + (3 / 2) * h2 + (1 / 3) * h3 + (-(1 / 2)) * h4 + (1 / 2) * h5 + (-(8 / 3)) * h6 + 2 * h7 + 1 * h8 + (-5) * h9 + 2 * h10
      + (-(3 / 2) * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) + (3 / 2) * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) - (1 / 2) * ((Real.cot (π * t) : ℝ) : ℂ) * ((lO 5 (3 * t) y : ℝ) : ℂ) + 3 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 t y : ℝ) : ℂ) - 3 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 (2 * t) y : ℝ) : ℂ) + 1 * ((lO 1 t y : ℝ) : ℂ) * ((lO 5 (3 * t) y : ℝ) : ℂ) - 7 * ((lO 3 t y : ℝ) : ℂ) ^ 2 - 5 * ((lO 3 t y : ℝ) : ℂ) * ((lO 3 (2 * t) y : ℝ) : ℂ) + 3 * ((lO 3 t y : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ) + 2 * ((lO 3 (2 * t) y : ℝ) : ℂ) ^ 2 + 3 * ((lO 3 (2 * t) y : ℝ) : ℂ) * ((lO 3 (3 * t) y : ℝ) : ℂ)) * Complex.I_mul_I
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp key)

/-- The product identity of the groups pf (4, 0), pf (4, a), pf (4, b), pf (4, c) of `fLd` (factors 6144, -18432, 18432, -6144), weight 5. -/
theorem fayGroup_w5 {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :
    1 * ((lO 1 t y - cone t) * lE 4 0 y) + (-3) * ((lO 1 t y - cone t) * lE 4 t y) + 3 * ((lO 1 t y - cone t) * lE 4 (2 * t) y) + (-1) * ((lO 1 t y - cone t) * lE 4 (3 * t) y) + 3 * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) + (-9) * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) + 9 * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) + (-3) * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) + 3 * (lE 2 t y * lO 3 t y) + (-6) * (lE 2 t y * lO 3 (2 * t) y) + 1 * (lE 2 t y * lO 3 (3 * t) y) + 8 * (lE 2 (2 * t) y * lO 3 (3 * t) y) + 9 * (lE 2 (3 * t) y * lO 3 t y) + (-18) * (lE 2 (3 * t) y * lO 3 (2 * t) y) + 3 * (lE 2 (3 * t) y * lO 3 (3 * t) y)
      = (-3) * lO 5 t y + 3 * lO 5 (2 * t) y + (-1) * lO 5 (3 * t) y := by
  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have h1 := fayL_0_3 hq0 hq1 (x1 := -t) (x2 := -t) en1 en1
    (by rw [(show -t + -t = -(2 * t) from by ring)]; exact en2)
  rw [(show -t + -t = -(2 * t) from by ring)] at h1
  have h2 := fayL_0_3 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h2
  have h3 := fayL_0_3 hq0 hq1 (x1 := -t) (x2 := 2 * t) en1 ep2
    (by rw [(show -t + 2 * t = t from by ring)]; exact ep1)
  rw [(show -t + 2 * t = t from by ring)] at h3
  have h4 := fayL_0_3 hq0 hq1 (x1 := -t) (x2 := 3 * t) en1 ep3
    (by rw [(show -t + 3 * t = 2 * t from by ring)]; exact ep2)
  rw [(show -t + 3 * t = 2 * t from by ring)] at h4
  have h5 := fayL_0_3 hq0 hq1 (x1 := -(2 * t)) (x2 := -t) en2 en1
    (by rw [(show -(2 * t) + -t = -(3 * t) from by ring)]; exact en3)
  rw [(show -(2 * t) + -t = -(3 * t) from by ring)] at h5
  have h6 := fayL_1_2 hq0 hq1 (x1 := -t) (x2 := -(2 * t)) en1 en2
    (by rw [(show -t + -(2 * t) = -(3 * t) from by ring)]; exact en3)
  rw [(show -t + -(2 * t) = -(3 * t) from by ring)] at h6
  have h7 := fayLreg_0_3 hq0 hq1 (x1 := -t) (x2 := t) en1 ep1
  rw [(show -t + t = 0 from by ring)] at h7
  have h8 := fayLreg_0_3 hq0 hq1 (x1 := -(3 * t)) (x2 := 3 * t) en3 ep3
  rw [(show -(3 * t) + 3 * t = 0 from by ring)] at h8
  simp only [LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,
    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,
    lE_neg, lO_neg, cot_pi_neg, lO_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero] at h1 h2 h3 h4 h5 h6 h7 h8
  have key : ((((1 * ((lO 1 t y - cone t) * lE 4 0 y) + (-3) * ((lO 1 t y - cone t) * lE 4 t y) + 3 * ((lO 1 t y - cone t) * lE 4 (2 * t) y) + (-1) * ((lO 1 t y - cone t) * lE 4 (3 * t) y) + 3 * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) + (-9) * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) + 9 * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) + (-3) * ((lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) + 3 * (lE 2 t y * lO 3 t y) + (-6) * (lE 2 t y * lO 3 (2 * t) y) + 1 * (lE 2 t y * lO 3 (3 * t) y) + 8 * (lE 2 (2 * t) y * lO 3 (3 * t) y) + 9 * (lE 2 (3 * t) y * lO 3 t y) + (-18) * (lE 2 (3 * t) y * lO 3 (2 * t) y) + 3 * (lE 2 (3 * t) y * lO 3 (3 * t) y)) - ((-3) * lO 5 t y + 3 * lO 5 (2 * t) y + (-1) * lO 5 (3 * t) y) : ℝ)) : ℂ) * Complex.I = 0 := by
    rw [cone_eq ht0 (by linarith), cone_eq (x := 3 * t) (by linarith) (by linarith)]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero]
    linear_combination (8 / 3) * h1 + (-(11 / 3)) * h2 + (1 / 3) * h3 + (-(8 / 3)) * h4 + (-(8 / 3)) * h5 + (-10) * h6 + 1 * h7 + 3 * h8
      + (0) * Complex.I_mul_I
  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
  · exact absurd h Complex.I_ne_zero

end Tower.C6
