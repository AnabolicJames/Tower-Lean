import Mathlib
import Tower.C6.FLDeriv
import Tower.C6.FayGroups
import Tower.C6.RegLin2
import Tower.C6.LetterSixZero

/-!
# The Gram rung, step 9 (part 9): the derivative of `f_L` as two-letter words in line letters

Written by `tools/gen_fl_regroup.py`.  In `fLd` the two-letter words with a product (primitive times letter) in the first
place are collected by their last letter, those with a product in the second place by their first letter: fifteen groups.
In each group the combination of products is, pointwise in `y`, a combination of single letters (`fayGroup_w4`, …,
`fayGroup_w6c`; five groups vanish identically), and `RI₂` is linear in each place (`RI2_relation_left`,
`RI2_relation_right`).  **`fLd_eq_fL2`**: `fLd t = fL2 t` on `(0, 1/3)`, and **`hasDerivAt_fL2`**: `fL` has derivative
`fL2 t`, a combination of words `RI₂(letter, letter)` of total weight `9` (from the groups), `7` and `5` (boundary terms).
-/

namespace Tower.C6

open Real

/-- The group of `fLd` with first letter `lE 2` at `t`: 36 products, vanishing identically. -/
theorem fLd_lf_2_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-221184) * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * (-lE 4 t y)) + 442368 * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * (-lE 4 (2 * t) y)) + (-221184) * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * (-lE 4 (3 * t) y)) + 18432 * RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 t y) + (-36864) * RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 (2 * t) y) + 18432 * RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 (3 * t) y) + (-55296) * RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 t y) + 110592 * RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 (2 * t) y) + (-55296) * RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 (3 * t) y) + 55296 * RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 t y) + (-110592) * RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y) + 55296 * RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y) + (-18432) * RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 t y) + 36864 * RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y) + (-18432) * RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y) + (-663552) * RI2 (lE 2 t) (fun y => lO 5 t y * (-lE 2 (3 * t) y)) + 663552 * RI2 (lE 2 t) (fun y => lO 5 (2 * t) y * (-lE 2 (3 * t) y)) + (-221184) * RI2 (lE 2 t) (fun y => lO 5 (3 * t) y * (-lE 2 (3 * t) y)) + 663552 * RI2 (lE 2 t) (fun y => (-lE 2 (3 * t) y) * lO 5 t y) + (-663552) * RI2 (lE 2 t) (fun y => (-lE 2 (3 * t) y) * lO 5 (2 * t) y) + 221184 * RI2 (lE 2 t) (fun y => (-lE 2 (3 * t) y) * lO 5 (3 * t) y) + (-18432) * RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 0 y) + 55296 * RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 t y) + (-55296) * RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 (2 * t) y) + 18432 * RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 (3 * t) y) + 36864 * RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 0 y) + (-110592) * RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 t y) + 110592 * RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y) + (-36864) * RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y) + (-18432) * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 0 y) + 55296 * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 t y) + (-55296) * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y) + 18432 * RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y) + 221184 * RI2 (lE 2 t) (fun y => (-lE 4 t y) * lO 3 (3 * t) y) + (-442368) * RI2 (lE 2 t) (fun y => (-lE 4 (2 * t) y) * lO 3 (3 * t) y) + 221184 * RI2 (lE 2 t) (fun y => (-lE 4 (3 * t) y) * lO 3 (3 * t) y)
      = 0 := by
  have h := RI2_relation_right
    ![(-221184), 442368, (-221184), 18432, (-36864), 18432, (-55296), 110592, (-55296), 55296, (-110592), 55296, (-18432), 36864, (-18432), (-663552), 663552, (-221184), 663552, (-663552), 221184, (-18432), 55296, (-55296), 18432, 36864, (-110592), 110592, (-36864), (-18432), 55296, (-55296), 18432, 221184, (-442368), 221184]
    ![(fun y => lO 3 (3 * t) y * (-lE 4 t y)),
      (fun y => lO 3 (3 * t) y * (-lE 4 (2 * t) y)),
      (fun y => lO 3 (3 * t) y * (-lE 4 (3 * t) y)),
      (fun y => lE 4 0 y * lO 3 t y),
      (fun y => lE 4 0 y * lO 3 (2 * t) y),
      (fun y => lE 4 0 y * lO 3 (3 * t) y),
      (fun y => lE 4 t y * lO 3 t y),
      (fun y => lE 4 t y * lO 3 (2 * t) y),
      (fun y => lE 4 t y * lO 3 (3 * t) y),
      (fun y => lE 4 (2 * t) y * lO 3 t y),
      (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y),
      (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y),
      (fun y => lE 4 (3 * t) y * lO 3 t y),
      (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 5 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 5 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 5 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (-lE 2 (3 * t) y) * lO 5 t y),
      (fun y => (-lE 2 (3 * t) y) * lO 5 (2 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lO 5 (3 * t) y),
      (fun y => lO 3 t y * lE 4 0 y),
      (fun y => lO 3 t y * lE 4 t y),
      (fun y => lO 3 t y * lE 4 (2 * t) y),
      (fun y => lO 3 t y * lE 4 (3 * t) y),
      (fun y => lO 3 (2 * t) y * lE 4 0 y),
      (fun y => lO 3 (2 * t) y * lE 4 t y),
      (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y),
      (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y),
      (fun y => lO 3 (3 * t) y * lE 4 0 y),
      (fun y => lO 3 (3 * t) y * lE 4 t y),
      (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y),
      (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y),
      (fun y => (-lE 4 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 4 (2 * t) y) * lO 3 (3 * t) y),
      (fun y => (-lE 4 (3 * t) y) * lO 3 (3 * t) y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lE 2 t)
    (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))))))))))))))))))
    (isLetter_vecEmpty _)
    (isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lE 2` at `3t`: 32 products, vanishing identically. -/
theorem fLd_lf_2_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    110592 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * (-lE 4 t y)) + 221184 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * (-lE 4 (2 * t) y)) + 18432 * RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 t y) + (-36864) * RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 (2 * t) y) + 18432 * RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 (3 * t) y) + (-55296) * RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 t y) + 110592 * RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 (2 * t) y) + (-55296) * RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 (3 * t) y) + 55296 * RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 t y) + (-110592) * RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y) + 55296 * RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y) + (-18432) * RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 t y) + 36864 * RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y) + (-18432) * RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y) + 331776 * RI2 (lE 2 (3 * t)) (fun y => lO 5 t y * (-lE 2 (3 * t) y)) + 331776 * RI2 (lE 2 (3 * t)) (fun y => lO 5 (2 * t) y * (-lE 2 (3 * t) y)) + (-331776) * RI2 (lE 2 (3 * t)) (fun y => (-lE 2 (3 * t) y) * lO 5 t y) + (-331776) * RI2 (lE 2 (3 * t)) (fun y => (-lE 2 (3 * t) y) * lO 5 (2 * t) y) + (-18432) * RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 0 y) + 55296 * RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 t y) + (-55296) * RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 (2 * t) y) + 18432 * RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 (3 * t) y) + 36864 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 0 y) + (-110592) * RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 t y) + 110592 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y) + (-36864) * RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y) + (-18432) * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 0 y) + 55296 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 t y) + (-55296) * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y) + 18432 * RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y) + (-110592) * RI2 (lE 2 (3 * t)) (fun y => (-lE 4 t y) * lO 3 (3 * t) y) + (-221184) * RI2 (lE 2 (3 * t)) (fun y => (-lE 4 (2 * t) y) * lO 3 (3 * t) y)
      = 0 := by
  have h := RI2_relation_right
    ![110592, 221184, 18432, (-36864), 18432, (-55296), 110592, (-55296), 55296, (-110592), 55296, (-18432), 36864, (-18432), 331776, 331776, (-331776), (-331776), (-18432), 55296, (-55296), 18432, 36864, (-110592), 110592, (-36864), (-18432), 55296, (-55296), 18432, (-110592), (-221184)]
    ![(fun y => lO 3 (3 * t) y * (-lE 4 t y)),
      (fun y => lO 3 (3 * t) y * (-lE 4 (2 * t) y)),
      (fun y => lE 4 0 y * lO 3 t y),
      (fun y => lE 4 0 y * lO 3 (2 * t) y),
      (fun y => lE 4 0 y * lO 3 (3 * t) y),
      (fun y => lE 4 t y * lO 3 t y),
      (fun y => lE 4 t y * lO 3 (2 * t) y),
      (fun y => lE 4 t y * lO 3 (3 * t) y),
      (fun y => lE 4 (2 * t) y * lO 3 t y),
      (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y),
      (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y),
      (fun y => lE 4 (3 * t) y * lO 3 t y),
      (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 5 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 5 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (-lE 2 (3 * t) y) * lO 5 t y),
      (fun y => (-lE 2 (3 * t) y) * lO 5 (2 * t) y),
      (fun y => lO 3 t y * lE 4 0 y),
      (fun y => lO 3 t y * lE 4 t y),
      (fun y => lO 3 t y * lE 4 (2 * t) y),
      (fun y => lO 3 t y * lE 4 (3 * t) y),
      (fun y => lO 3 (2 * t) y * lE 4 0 y),
      (fun y => lO 3 (2 * t) y * lE 4 t y),
      (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y),
      (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y),
      (fun y => lO 3 (3 * t) y * lE 4 0 y),
      (fun y => lO 3 (3 * t) y * lE 4 t y),
      (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y),
      (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y),
      (fun y => (-lE 4 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 4 (2 * t) y) * lO 3 (3 * t) y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lE 2 (3 * t))
    (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))))))))))))))
    (isLetter_vecEmpty _)
    (isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lO 3` at `t`: 14 products (`fayGroup_w6a`, factor 6144). -/
theorem fLd_lf_3_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-516096) * RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 t y) + (-294912) * RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y) + 147456 * RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y) + 1769472 * RI2 (lO 3 t) (fun y => lE 4 0 y * (-lE 2 (3 * t) y)) + (-1548288) * RI2 (lO 3 t) (fun y => lE 4 t y * (-lE 2 (3 * t) y)) + (-442368) * RI2 (lO 3 t) (fun y => lE 4 (2 * t) y * (-lE 2 (3 * t) y)) + 221184 * RI2 (lO 3 t) (fun y => lE 4 (3 * t) y * (-lE 2 (3 * t) y)) + (-1843200) * RI2 (lO 3 t) (fun y => (-lE 2 (3 * t) y) * lE 4 0 y) + 1548288 * RI2 (lO 3 t) (fun y => (-lE 2 (3 * t) y) * lE 4 t y) + 442368 * RI2 (lO 3 t) (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y) + (-147456) * RI2 (lO 3 t) (fun y => (-lE 2 (3 * t) y) * lE 4 (3 * t) y) + 516096 * RI2 (lO 3 t) (fun y => lO 3 t y * lO 3 (3 * t) y) + 294912 * RI2 (lO 3 t) (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) + (-221184) * RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)
      = 6144 * RI2 (lO 3 t) (lE 6 0) + (-6144) * RI2 (lO 3 t) (lE 6 (3 * t)) := by
  have h := RI2_relation_right
    ![(-516096), (-294912), 147456, 1769472, (-1548288), (-442368), 221184, (-1843200), 1548288, 442368, (-147456), 516096, 294912, (-221184)]
    ![(fun y => lO 3 (3 * t) y * lO 3 t y),
      (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lE 4 0 y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 t y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (-lE 2 (3 * t) y) * lE 4 0 y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 t y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 (3 * t) y),
      (fun y => lO 3 t y * lO 3 (3 * t) y),
      (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)]
    ![6144, (-6144)]
    ![(lE 6 0), (lE 6 (3 * t))]
    (g := lO 3 t)
    (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))
    (isLetter_vecCons isLetter_lE_six_zero
      (isLetter_vecCons (isLetter_lE (k := 6) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _)))
    (isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination 6144 * fayGroup_w6a ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lO 3` at `2t`: 14 products (`fayGroup_w6a`, factor 24576). -/
theorem fLd_lf_3_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-73728) * RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 t y) + 147456 * RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y) + (-73728) * RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y) + (-221184) * RI2 (lO 3 (2 * t)) (fun y => lE 4 0 y * (-lE 2 (3 * t) y)) + (-221184) * RI2 (lO 3 (2 * t)) (fun y => lE 4 t y * (-lE 2 (3 * t) y)) + 221184 * RI2 (lO 3 (2 * t)) (fun y => lE 4 (2 * t) y * (-lE 2 (3 * t) y)) + 221184 * RI2 (lO 3 (2 * t)) (fun y => lE 4 (3 * t) y * (-lE 2 (3 * t) y)) + (-73728) * RI2 (lO 3 (2 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 0 y) + 221184 * RI2 (lO 3 (2 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 t y) + (-221184) * RI2 (lO 3 (2 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y) + 73728 * RI2 (lO 3 (2 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 (3 * t) y) + 73728 * RI2 (lO 3 (2 * t)) (fun y => lO 3 t y * lO 3 (3 * t) y) + (-147456) * RI2 (lO 3 (2 * t)) (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) + (-221184) * RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)
      = 24576 * RI2 (lO 3 (2 * t)) (lE 6 0) + (-24576) * RI2 (lO 3 (2 * t)) (lE 6 (3 * t)) := by
  have h := RI2_relation_right
    ![(-73728), 147456, (-73728), (-221184), (-221184), 221184, 221184, (-73728), 221184, (-221184), 73728, 73728, (-147456), (-221184)]
    ![(fun y => lO 3 (3 * t) y * lO 3 t y),
      (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lE 4 0 y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 t y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lE 4 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (-lE 2 (3 * t) y) * lE 4 0 y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 t y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 (3 * t) y),
      (fun y => lO 3 t y * lO 3 (3 * t) y),
      (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)]
    ![24576, (-24576)]
    ![(lE 6 0), (lE 6 (3 * t))]
    (g := lO 3 (2 * t))
    (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))
    (isLetter_vecCons isLetter_lE_six_zero
      (isLetter_vecCons (isLetter_lE (k := 6) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _)))
    (isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination 24576 * fayGroup_w6a ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lO 3` at `3t`: 21 products (`fayGroup_w6b`, factor 3072/5). -/
theorem fLd_lf_3_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-221184) * RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * (-lE 4 t y)) + 442368 * RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * (-lE 4 (2 * t) y)) + (-221184) * RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * (-lE 4 (3 * t) y)) + 110592 * RI2 (lO 3 (3 * t)) (fun y => lE 2 (3 * t) y * (-lE 4 t y)) + 221184 * RI2 (lO 3 (3 * t)) (fun y => lE 2 (3 * t) y * (-lE 4 (2 * t) y)) + (-552960) * RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 t y) + (-221184) * RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 (2 * t) y) + 110592 * RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 (3 * t) y) + (-147456) * RI2 (lO 3 (3 * t)) (fun y => lO 3 (3 * t) y * lO 3 t y) + (-368640) * RI2 (lO 3 (3 * t)) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y) + 221184 * RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 t y) + (-221184) * RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y) + 73728 * RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y) + (-331776) * RI2 (lO 3 (3 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) + (-331776) * RI2 (lO 3 (3 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) + (-626688) * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 t y) * lE 4 0 y) + 552960 * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 t y) * lE 4 t y) + 110592 * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 t y) * lE 4 (2 * t) y) + (-36864) * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 t y) * lE 4 (3 * t) y) + 442368 * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 t y) + 552960 * RI2 (lO 3 (3 * t)) (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y)
      = 15360 * RI2 (lO 3 (3 * t)) (lE 6 0) + 129024 * RI2 (lO 3 (3 * t)) (lE 6 t) + 92160 * RI2 (lO 3 (3 * t)) (lE 6 (2 * t)) + (-(21504 / 5)) * RI2 (lO 3 (3 * t)) (lE 6 (3 * t)) := by
  have h := RI2_relation_right
    ![(-221184), 442368, (-221184), 110592, 221184, (-552960), (-221184), 110592, (-147456), (-368640), 221184, (-221184), 73728, (-331776), (-331776), (-626688), 552960, 110592, (-36864), 442368, 552960]
    ![(fun y => lE 2 t y * (-lE 4 t y)),
      (fun y => lE 2 t y * (-lE 4 (2 * t) y)),
      (fun y => lE 2 t y * (-lE 4 (3 * t) y)),
      (fun y => lE 2 (3 * t) y * (-lE 4 t y)),
      (fun y => lE 2 (3 * t) y * (-lE 4 (2 * t) y)),
      (fun y => lO 3 t y * lO 3 t y),
      (fun y => lO 3 t y * lO 3 (2 * t) y),
      (fun y => lO 3 t y * lO 3 (3 * t) y),
      (fun y => lO 3 (3 * t) y * lO 3 t y),
      (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lO 5 t y),
      (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y),
      (fun y => (-lE 2 t y) * lE 4 0 y),
      (fun y => (-lE 2 t y) * lE 4 t y),
      (fun y => (-lE 2 t y) * lE 4 (2 * t) y),
      (fun y => (-lE 2 t y) * lE 4 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 t y),
      (fun y => (-lE 2 (3 * t) y) * lE 4 (2 * t) y)]
    ![15360, 129024, 92160, (-(21504 / 5))]
    ![(lE 6 0), (lE 6 t), (lE 6 (2 * t)), (lE 6 (3 * t))]
    (g := lO 3 (3 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _))))))))))))))))))))))
    (isLetter_vecCons isLetter_lE_six_zero
      (isLetter_vecCons (isLetter_lE (k := 6) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lE (k := 6) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lE (k := 6) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _)))))
    (isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination (3072 / 5) * fayGroup_w6b ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lO 5` at `t`: 2 products (`fayGroup_w4`, factor -55296). -/
theorem fLd_lf_5_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    331776 * RI2 (lO 5 t) (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)) + (-331776) * RI2 (lO 5 t) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y)
      = 165888 * RI2 (lO 5 t) (lE 4 0) + 110592 * RI2 (lO 5 t) (lE 4 (3 * t)) := by
  have h := RI2_relation_right
    ![331776, (-331776)]
    ![(fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y)]
    ![165888, 110592]
    ![(lE 4 0), (lE 4 (3 * t))]
    (g := lO 5 t)
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))
    (isLetter_vecCons isLetter_lE_four_zero
      (isLetter_vecCons (isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _)))
    (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination (-55296) * fayGroup_w4 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with first letter `lO 5` at `2t`: 2 products (`fayGroup_w4`, factor -55296). -/
theorem fLd_lf_5_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    331776 * RI2 (lO 5 (2 * t)) (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)) + (-331776) * RI2 (lO 5 (2 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y)
      = 165888 * RI2 (lO 5 (2 * t)) (lE 4 0) + 110592 * RI2 (lO 5 (2 * t)) (lE 4 (3 * t)) := by
  have h := RI2_relation_right
    ![331776, (-331776)]
    ![(fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y)]
    ![165888, 110592]
    ![(lE 4 0), (lE 4 (3 * t))]
    (g := lO 5 (2 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))
    (isLetter_vecCons isLetter_lE_four_zero
      (isLetter_vecCons (isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _)))
    (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination (-55296) * fayGroup_w4 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lO 3` at `3t`: 28 products (`fayGroup_w6c`, factor 73728). -/
theorem fLd_pf_3_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-221184) * RI2 (fun y => lE 2 t y * (-lE 4 t y)) (lO 3 (3 * t)) + 442368 * RI2 (fun y => lE 2 t y * (-lE 4 (2 * t) y)) (lO 3 (3 * t)) + (-221184) * RI2 (fun y => lE 2 t y * (-lE 4 (3 * t) y)) (lO 3 (3 * t)) + 110592 * RI2 (fun y => lE 2 (3 * t) y * (-lE 4 t y)) (lO 3 (3 * t)) + 221184 * RI2 (fun y => lE 2 (3 * t) y * (-lE 4 (2 * t) y)) (lO 3 (3 * t)) + (-516096) * RI2 (fun y => lO 3 t y * lO 3 t y) (lO 3 (3 * t)) + (-294912) * RI2 (fun y => lO 3 t y * lO 3 (2 * t) y) (lO 3 (3 * t)) + 221184 * RI2 (fun y => lO 3 t y * lO 3 (3 * t) y) (lO 3 (3 * t)) + (-73728) * RI2 (fun y => lO 3 (2 * t) y * lO 3 t y) (lO 3 (3 * t)) + 147456 * RI2 (fun y => lO 3 (2 * t) y * lO 3 (2 * t) y) (lO 3 (3 * t)) + 221184 * RI2 (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) (lO 3 (3 * t)) + 331776 * RI2 (fun y => lO 5 t y * (lO 1 (3 * t) y - cone (3 * t))) (lO 3 (3 * t)) + 331776 * RI2 (fun y => lO 5 (2 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 3 (3 * t)) + 221184 * RI2 (fun y => (lO 1 t y - cone t) * lO 5 t y) (lO 3 (3 * t)) + (-221184) * RI2 (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y) (lO 3 (3 * t)) + 73728 * RI2 (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y) (lO 3 (3 * t)) + (-331776) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) (lO 3 (3 * t)) + (-331776) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) (lO 3 (3 * t)) + (-589824) * RI2 (fun y => (-lE 2 t y) * lE 4 0 y) (lO 3 (3 * t)) + 516096 * RI2 (fun y => (-lE 2 t y) * lE 4 t y) (lO 3 (3 * t)) + 147456 * RI2 (fun y => (-lE 2 t y) * lE 4 (2 * t) y) (lO 3 (3 * t)) + (-73728) * RI2 (fun y => (-lE 2 t y) * lE 4 (3 * t) y) (lO 3 (3 * t)) + 147456 * RI2 (fun y => (-lE 2 (2 * t) y) * lE 4 0 y) (lO 3 (3 * t)) + 147456 * RI2 (fun y => (-lE 2 (2 * t) y) * lE 4 t y) (lO 3 (3 * t)) + (-147456) * RI2 (fun y => (-lE 2 (2 * t) y) * lE 4 (2 * t) y) (lO 3 (3 * t)) + (-147456) * RI2 (fun y => (-lE 2 (2 * t) y) * lE 4 (3 * t) y) (lO 3 (3 * t)) + (-110592) * RI2 (fun y => (-lE 4 t y) * lE 2 (3 * t) y) (lO 3 (3 * t)) + (-221184) * RI2 (fun y => (-lE 4 (2 * t) y) * lE 2 (3 * t) y) (lO 3 (3 * t))
      = 0 := by
  have h := RI2_relation_left
    ![(-221184), 442368, (-221184), 110592, 221184, (-516096), (-294912), 221184, (-73728), 147456, 221184, 331776, 331776, 221184, (-221184), 73728, (-331776), (-331776), (-589824), 516096, 147456, (-73728), 147456, 147456, (-147456), (-147456), (-110592), (-221184)]
    ![(fun y => lE 2 t y * (-lE 4 t y)),
      (fun y => lE 2 t y * (-lE 4 (2 * t) y)),
      (fun y => lE 2 t y * (-lE 4 (3 * t) y)),
      (fun y => lE 2 (3 * t) y * (-lE 4 t y)),
      (fun y => lE 2 (3 * t) y * (-lE 4 (2 * t) y)),
      (fun y => lO 3 t y * lO 3 t y),
      (fun y => lO 3 t y * lO 3 (2 * t) y),
      (fun y => lO 3 t y * lO 3 (3 * t) y),
      (fun y => lO 3 (2 * t) y * lO 3 t y),
      (fun y => lO 3 (2 * t) y * lO 3 (2 * t) y),
      (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y),
      (fun y => lO 5 t y * (lO 1 (3 * t) y - cone (3 * t))),
      (fun y => lO 5 (2 * t) y * (lO 1 (3 * t) y - cone (3 * t))),
      (fun y => (lO 1 t y - cone t) * lO 5 t y),
      (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y),
      (fun y => (-lE 2 t y) * lE 4 0 y),
      (fun y => (-lE 2 t y) * lE 4 t y),
      (fun y => (-lE 2 t y) * lE 4 (2 * t) y),
      (fun y => (-lE 2 t y) * lE 4 (3 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lE 4 0 y),
      (fun y => (-lE 2 (2 * t) y) * lE 4 t y),
      (fun y => (-lE 2 (2 * t) y) * lE 4 (2 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lE 4 (3 * t) y),
      (fun y => (-lE 4 t y) * lE 2 (3 * t) y),
      (fun y => (-lE 4 (2 * t) y) * lE 2 (3 * t) y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lO 3 (3 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_five (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))))))))))
    (isLetter_vecEmpty _)
    (isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination 73728 * fayGroup_w6c ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lE 4` at `0`: 20 products (`fayGroup_w5`, factor 6144). -/
theorem fLd_pf_4_0 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    18432 * RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 0) + (-36864) * RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 0) + 18432 * RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 0) + 18432 * RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 0) + (-36864) * RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 0) + 18432 * RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 0) + 1843200 * RI2 (fun y => lO 3 t y * (-lE 2 (3 * t) y)) (lE 4 0) + 73728 * RI2 (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)) (lE 4 0) + 626688 * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 t y)) (lE 4 0) + 6144 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 0) + (-18432) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 0) + 18432 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 0) + (-6144) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 0) + 18432 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 0) + (-55296) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 0) + 55296 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 0) + (-18432) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 0) + (-614400) * RI2 (fun y => (-lE 2 t y) * lO 3 (3 * t) y) (lE 4 0) + (-49152) * RI2 (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y) (lE 4 0) + (-1880064) * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 t y) (lE 4 0)
      = (-18432) * RI2 (lO 5 t) (lE 4 0) + 18432 * RI2 (lO 5 (2 * t)) (lE 4 0) + (-6144) * RI2 (lO 5 (3 * t)) (lE 4 0) := by
  have h := RI2_relation_left
    ![18432, (-36864), 18432, 18432, (-36864), 18432, 1843200, 73728, 626688, 6144, (-18432), 18432, (-6144), 18432, (-55296), 55296, (-18432), (-614400), (-49152), (-1880064)]
    ![(fun y => lE 2 t y * lO 3 t y),
      (fun y => lE 2 t y * lO 3 (2 * t) y),
      (fun y => lE 2 t y * lO 3 (3 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 t y),
      (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 t y)),
      (fun y => (lO 1 t y - cone t) * lE 4 0 y),
      (fun y => (lO 1 t y - cone t) * lE 4 t y),
      (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y),
      (fun y => (-lE 2 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 t y)]
    ![(-18432), 18432, (-6144)]
    ![(lO 5 t), (lO 5 (2 * t)), (lO 5 (3 * t))]
    (g := lE 4 0)
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))
    (isLetter_vecCons (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _))))
    isLetter_lE_four_zero
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination 6144 * fayGroup_w5 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lE 4` at `t`: 22 products (`fayGroup_w5`, factor -18432). -/
theorem fLd_pf_4_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-55296) * RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 t) + 110592 * RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 t) + (-55296) * RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 t) + (-55296) * RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 t) + 110592 * RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 t) + (-55296) * RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 t) + (-1548288) * RI2 (fun y => lO 3 t y * (-lE 2 (3 * t) y)) (lE 4 t) + (-221184) * RI2 (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)) (lE 4 t) + (-552960) * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 t y)) (lE 4 t) + (-442368) * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 (3 * t) y)) (lE 4 t) + (-18432) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 t) + 55296 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 t) + (-55296) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 t) + 18432 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 t) + (-55296) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 t) + 165888 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 t) + (-165888) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 t) + 55296 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 t) + 516096 * RI2 (fun y => (-lE 2 t y) * lO 3 (3 * t) y) (lE 4 t) + 147456 * RI2 (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y) (lE 4 t) + 1658880 * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 t y) (lE 4 t) + 442368 * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 (3 * t) y) (lE 4 t)
      = 55296 * RI2 (lO 5 t) (lE 4 t) + (-55296) * RI2 (lO 5 (2 * t)) (lE 4 t) + 18432 * RI2 (lO 5 (3 * t)) (lE 4 t) := by
  have h := RI2_relation_left
    ![(-55296), 110592, (-55296), (-55296), 110592, (-55296), (-1548288), (-221184), (-552960), (-442368), (-18432), 55296, (-55296), 18432, (-55296), 165888, (-165888), 55296, 516096, 147456, 1658880, 442368]
    ![(fun y => lE 2 t y * lO 3 t y),
      (fun y => lE 2 t y * lO 3 (2 * t) y),
      (fun y => lE 2 t y * lO 3 (3 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 t y),
      (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 t y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (lO 1 t y - cone t) * lE 4 0 y),
      (fun y => (lO 1 t y - cone t) * lE 4 t y),
      (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y),
      (fun y => (-lE 2 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 t y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 (3 * t) y)]
    ![55296, (-55296), 18432]
    ![(lO 5 t), (lO 5 (2 * t)), (lO 5 (3 * t))]
    (g := lE 4 t)
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))))
    (isLetter_vecCons (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _))))
    (isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination (-18432) * fayGroup_w5 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lE 4` at `2t`: 22 products (`fayGroup_w5`, factor 18432). -/
theorem fLd_pf_4_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    55296 * RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 (2 * t)) + (-110592) * RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 (2 * t)) + 55296 * RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 (2 * t)) + 55296 * RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 (2 * t)) + (-110592) * RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 (2 * t)) + 55296 * RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 (2 * t)) + (-442368) * RI2 (fun y => lO 3 t y * (-lE 2 (3 * t) y)) (lE 4 (2 * t)) + 221184 * RI2 (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)) (lE 4 (2 * t)) + (-110592) * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 t y)) (lE 4 (2 * t)) + (-552960) * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 (3 * t) y)) (lE 4 (2 * t)) + 18432 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 (2 * t)) + (-55296) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 (2 * t)) + 55296 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 (2 * t)) + (-18432) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 (2 * t)) + 55296 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 (2 * t)) + (-165888) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 (2 * t)) + 165888 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 (2 * t)) + (-55296) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 (2 * t)) + 147456 * RI2 (fun y => (-lE 2 t y) * lO 3 (3 * t) y) (lE 4 (2 * t)) + (-147456) * RI2 (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y) (lE 4 (2 * t)) + 331776 * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 t y) (lE 4 (2 * t)) + 552960 * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 (3 * t) y) (lE 4 (2 * t))
      = (-55296) * RI2 (lO 5 t) (lE 4 (2 * t)) + 55296 * RI2 (lO 5 (2 * t)) (lE 4 (2 * t)) + (-18432) * RI2 (lO 5 (3 * t)) (lE 4 (2 * t)) := by
  have h := RI2_relation_left
    ![55296, (-110592), 55296, 55296, (-110592), 55296, (-442368), 221184, (-110592), (-552960), 18432, (-55296), 55296, (-18432), 55296, (-165888), 165888, (-55296), 147456, (-147456), 331776, 552960]
    ![(fun y => lE 2 t y * lO 3 t y),
      (fun y => lE 2 t y * lO 3 (2 * t) y),
      (fun y => lE 2 t y * lO 3 (3 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 t y),
      (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 t y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => (lO 1 t y - cone t) * lE 4 0 y),
      (fun y => (lO 1 t y - cone t) * lE 4 t y),
      (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y),
      (fun y => (-lE 2 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 t y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 (3 * t) y)]
    ![(-55296), 55296, (-18432)]
    ![(lO 5 t), (lO 5 (2 * t)), (lO 5 (3 * t))]
    (g := lE 4 (2 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))))
    (isLetter_vecCons (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _))))
    (isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination 18432 * fayGroup_w5 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lE 4` at `3t`: 20 products (`fayGroup_w5`, factor -6144). -/
theorem fLd_pf_4_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-18432) * RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 (3 * t)) + 36864 * RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 (3 * t)) + (-18432) * RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 (3 * t)) + (-18432) * RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 (3 * t)) + 36864 * RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 (3 * t)) + (-18432) * RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 (3 * t)) + 147456 * RI2 (fun y => lO 3 t y * (-lE 2 (3 * t) y)) (lE 4 (3 * t)) + (-73728) * RI2 (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)) (lE 4 (3 * t)) + 36864 * RI2 (fun y => lO 3 (3 * t) y * (-lE 2 t y)) (lE 4 (3 * t)) + (-6144) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 (3 * t)) + 18432 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 (3 * t)) + (-18432) * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 (3 * t)) + 6144 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 (3 * t)) + (-18432) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 (3 * t)) + 55296 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 (3 * t)) + (-55296) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 (3 * t)) + 18432 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 (3 * t)) + (-49152) * RI2 (fun y => (-lE 2 t y) * lO 3 (3 * t) y) (lE 4 (3 * t)) + 49152 * RI2 (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y) (lE 4 (3 * t)) + (-110592) * RI2 (fun y => (-lE 2 (3 * t) y) * lO 3 t y) (lE 4 (3 * t))
      = 18432 * RI2 (lO 5 t) (lE 4 (3 * t)) + (-18432) * RI2 (lO 5 (2 * t)) (lE 4 (3 * t)) + 6144 * RI2 (lO 5 (3 * t)) (lE 4 (3 * t)) := by
  have h := RI2_relation_left
    ![(-18432), 36864, (-18432), (-18432), 36864, (-18432), 147456, (-73728), 36864, (-6144), 18432, (-18432), 6144, (-18432), 55296, (-55296), 18432, (-49152), 49152, (-110592)]
    ![(fun y => lE 2 t y * lO 3 t y),
      (fun y => lE 2 t y * lO 3 (2 * t) y),
      (fun y => lE 2 t y * lO 3 (3 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 t y),
      (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y),
      (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y),
      (fun y => lO 3 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (2 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (-lE 2 t y)),
      (fun y => (lO 1 t y - cone t) * lE 4 0 y),
      (fun y => (lO 1 t y - cone t) * lE 4 t y),
      (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y),
      (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y),
      (fun y => (-lE 2 t y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (2 * t) y) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lO 3 t y)]
    ![18432, (-18432), 6144]
    ![(lO 5 t), (lO 5 (2 * t)), (lO 5 (3 * t))]
    (g := lE 4 (3 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_four (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons (isLetter_lE_four_zero.prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 2 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))))))))))))))
    (isLetter_vecCons (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecCons (isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
      (isLetter_vecEmpty _))))
    (isLetter_lE (k := 4) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination (-6144) * fayGroup_w5 ht0 ht1 hy)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lO 5` at `t`: 8 products, vanishing identically. -/
theorem fLd_pf_5_1 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-663552) * RI2 (fun y => lE 2 t y * (-lE 2 (3 * t) y)) (lO 5 t) + 331776 * RI2 (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)) (lO 5 t) + (-221184) * RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 t) + 331776 * RI2 (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 5 t) + 221184 * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 t) + (-331776) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) (lO 5 t) + 663552 * RI2 (fun y => (-lE 2 (3 * t) y) * lE 2 t y) (lO 5 t) + (-331776) * RI2 (fun y => (-lE 2 (3 * t) y) * lE 2 (3 * t) y) (lO 5 t)
      = 0 := by
  have h := RI2_relation_left
    ![(-663552), 331776, (-221184), 331776, 221184, (-331776), 663552, (-331776)]
    ![(fun y => lE 2 t y * (-lE 2 (3 * t) y)),
      (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)),
      (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))),
      (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 2 t y),
      (fun y => (-lE 2 (3 * t) y) * lE 2 (3 * t) y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lO 5 t)
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))
    (isLetter_vecEmpty _)
    (isLetter_lO (k := 5) (x := t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lO 5` at `2t`: 8 products, vanishing identically. -/
theorem fLd_pf_5_2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    663552 * RI2 (fun y => lE 2 t y * (-lE 2 (3 * t) y)) (lO 5 (2 * t)) + 331776 * RI2 (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)) (lO 5 (2 * t)) + 221184 * RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 (2 * t)) + 331776 * RI2 (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 5 (2 * t)) + (-221184) * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 (2 * t)) + (-331776) * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) (lO 5 (2 * t)) + (-663552) * RI2 (fun y => (-lE 2 (3 * t) y) * lE 2 t y) (lO 5 (2 * t)) + (-331776) * RI2 (fun y => (-lE 2 (3 * t) y) * lE 2 (3 * t) y) (lO 5 (2 * t))
      = 0 := by
  have h := RI2_relation_left
    ![663552, 331776, 221184, 331776, (-221184), (-331776), (-663552), (-331776)]
    ![(fun y => lE 2 t y * (-lE 2 (3 * t) y)),
      (fun y => lE 2 (3 * t) y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)),
      (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))),
      (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y),
      (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 2 t y),
      (fun y => (-lE 2 (3 * t) y) * lE 2 (3 * t) y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lO 5 (2 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))))))
    (isLetter_vecEmpty _)
    (isLetter_lO (k := 5) (x := 2 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The group of `fLd` with last letter `lO 5` at `3t`: 4 products, vanishing identically. -/
theorem fLd_pf_5_3 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    (-221184) * RI2 (fun y => lE 2 t y * (-lE 2 (3 * t) y)) (lO 5 (3 * t)) + (-73728) * RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 (3 * t)) + 73728 * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 (3 * t)) + 221184 * RI2 (fun y => (-lE 2 (3 * t) y) * lE 2 t y) (lO 5 (3 * t))
      = 0 := by
  have h := RI2_relation_left
    ![(-221184), (-73728), 73728, 221184]
    ![(fun y => lE 2 t y * (-lE 2 (3 * t) y)),
      (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)),
      (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y),
      (fun y => (-lE 2 (3 * t) y) * lE 2 t y)]
    (![] : Fin 0 → ℝ)
    (![] : Fin 0 → ℝ → ℝ)
    (g := lO 5 (3 * t))
    (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).mul_prim (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lO (k := 3) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_two (x := t) (by linarith) (by linarith)))
      (isLetter_vecCons ((isLetter_lE (k := 2) (x := t) (by norm_num) (by decide) (by linarith) (by linarith)).prim_mul (hasPP_prim_three (x := 3 * t) (by linarith) (by linarith)))
      (isLetter_vecEmpty _)))))
    (isLetter_vecEmpty _)
    (isLetter_lO (k := 5) (x := 3 * t) (by norm_num) (by decide) (by linarith) (by linarith))
    (fun y hy => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  linear_combination h

/-- The derivative of `f_L` as a combination of two-letter words in line letters. -/
noncomputable def fL2 (t : ℝ) : ℝ :=
  -(13824 / 5) * RI2 (lE 2 (3 * t)) (lO 3 (3 * t))
  - (13824 / 5) * RI2 (lO 3 (3 * t)) (lE 2 (3 * t))
  - 55296 * RI2 (lE 2 t) (lO 5 t)
  + 55296 * RI2 (lE 2 t) (lO 5 (2 * t))
  - 18432 * RI2 (lE 2 t) (lO 5 (3 * t))
  + 27648 * RI2 (lE 2 (3 * t)) (lO 5 t)
  + 27648 * RI2 (lE 2 (3 * t)) (lO 5 (2 * t))
  + 147456 * RI2 (lO 3 t) (lE 4 0)
  - 129024 * RI2 (lO 3 t) (lE 4 t)
  - 36864 * RI2 (lO 3 t) (lE 4 (2 * t))
  + 18432 * RI2 (lO 3 t) (lE 4 (3 * t))
  - 18432 * RI2 (lO 3 (2 * t)) (lE 4 0)
  - 18432 * RI2 (lO 3 (2 * t)) (lE 4 t)
  + 18432 * RI2 (lO 3 (2 * t)) (lE 4 (2 * t))
  + 18432 * RI2 (lO 3 (2 * t)) (lE 4 (3 * t))
  + 27648 * RI2 (lO 5 t) (lE 2 (3 * t))
  + 27648 * RI2 (lO 5 (2 * t)) (lE 2 (3 * t))
  + 6144 * RI2 (lO 3 t) (lE 6 0)
  - 6144 * RI2 (lO 3 t) (lE 6 (3 * t))
  + 24576 * RI2 (lO 3 (2 * t)) (lE 6 0)
  - 24576 * RI2 (lO 3 (2 * t)) (lE 6 (3 * t))
  + 15360 * RI2 (lO 3 (3 * t)) (lE 6 0)
  + 129024 * RI2 (lO 3 (3 * t)) (lE 6 t)
  + 92160 * RI2 (lO 3 (3 * t)) (lE 6 (2 * t))
  - (21504 / 5) * RI2 (lO 3 (3 * t)) (lE 6 (3 * t))
  + 147456 * RI2 (lO 5 t) (lE 4 0)
  + 55296 * RI2 (lO 5 t) (lE 4 t)
  - 55296 * RI2 (lO 5 t) (lE 4 (2 * t))
  + 129024 * RI2 (lO 5 t) (lE 4 (3 * t))
  + 184320 * RI2 (lO 5 (2 * t)) (lE 4 0)
  - 55296 * RI2 (lO 5 (2 * t)) (lE 4 t)
  + 55296 * RI2 (lO 5 (2 * t)) (lE 4 (2 * t))
  + 92160 * RI2 (lO 5 (2 * t)) (lE 4 (3 * t))
  - 6144 * RI2 (lO 5 (3 * t)) (lE 4 0)
  + 18432 * RI2 (lO 5 (3 * t)) (lE 4 t)
  - 18432 * RI2 (lO 5 (3 * t)) (lE 4 (2 * t))
  + 6144 * RI2 (lO 5 (3 * t)) (lE 4 (3 * t))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- **The derivative of `f_L` is a combination of two-letter words in line letters.** -/
theorem fLd_eq_fL2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : fLd t = fL2 t := by
  have e1 := fLd_lf_2_1 ht0 ht1
  have e2 := fLd_lf_2_3 ht0 ht1
  have e3 := fLd_lf_3_1 ht0 ht1
  have e4 := fLd_lf_3_2 ht0 ht1
  have e5 := fLd_lf_3_3 ht0 ht1
  have e6 := fLd_lf_5_1 ht0 ht1
  have e7 := fLd_lf_5_2 ht0 ht1
  have e8 := fLd_pf_3_3 ht0 ht1
  have e9 := fLd_pf_4_0 ht0 ht1
  have e10 := fLd_pf_4_1 ht0 ht1
  have e11 := fLd_pf_4_2 ht0 ht1
  have e12 := fLd_pf_4_3 ht0 ht1
  have e13 := fLd_pf_5_1 ht0 ht1
  have e14 := fLd_pf_5_2 ht0 ht1
  have e15 := fLd_pf_5_3 ht0 ht1
  unfold fLd fL2 dW
  linear_combination e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8 + e9 + e10 + e11 + e12 + e13 + e14 + e15

/-- **`f_L` is differentiable on `(0, 1/3)`, with derivative `fL2`.** -/
theorem hasDerivAt_fL2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (fL2 t) t := by
  rw [← fLd_eq_fL2 ht0 ht1]
  exact hasDerivAt_fL ht0 ht1

end Tower.C6
