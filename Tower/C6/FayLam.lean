import Mathlib
import Tower.C6.FayReal

/-!
# The Gram rung, step 9 (part 5): Fay's identity for the limits `LamC`

Written by `tools/gen_fay_lam.py`.  `fayL_i_j`: the identity `FAY_{i,j}(x₁, x₂)` for `L_k = LamC k q`, for the seven pairs
`(i, j)` of weights 4, 5, 6, under `e(x₁), e(x₂), e(x₁+x₂) ≠ 1`.  `fayLreg_i_j`: the regular combination
`FAY_{i,j} + FAY_{i+1,j-1}`, in which the terms with `L_1(x₁+x₂)` cancel; it needs only `e(x₁), e(x₂) ≠ 1` and so holds
at `x₂ = -x₁`.  All are instances of `fay_real` with the pointwise identities `fayPt_i_j`.
-/

namespace Tower.C6

open Real

/-- `FAY_{0,2}` for the limits `LamC` (weight 4). -/
theorem fayL_0_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 1 q x1 * LamC 3 q x2
      = (1 / 3) * LamC 4 q (x1 + x2) + 1 * LamC 4 q x2 + (1 / 3) * LamC 4 q x1
        + (1 * (LamC 1 q (x1 + x2) * LamC 3 q x2))
        + (1 * (LamC 1 q (x1 + x2) * LamC 3 q x1) + (-2) * (LamC 2 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 3 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![1] ![3]
    ![1] ![1] ![3]
    ![1, -2, 1] ![1, 2, 3] ![3, 2, 1]
    (1 / 3) 1 (1 / 3) 4
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_2 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{1,1}` for the limits `LamC` (weight 4). -/
theorem fayL_1_1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 2 q x1 * LamC 2 q x2
      = (1 / 6) * LamC 4 q (x1 + x2) + (-(1 / 2)) * LamC 4 q x2 + (-(1 / 2)) * LamC 4 q x1
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 3 q x2) + 1 * (LamC 2 q (x1 + x2) * LamC 2 q x2))
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 3 q x1) + 1 * (LamC 2 q (x1 + x2) * LamC 2 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![2] ![2]
    ![-1, 1] ![1, 2] ![3, 2]
    ![-1, 1] ![1, 2] ![3, 2]
    (1 / 6) (-(1 / 2)) (-(1 / 2)) 4
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_1_1 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{0,3}` for the limits `LamC` (weight 5). -/
theorem fayL_0_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 1 q x1 * LamC 4 q x2
      = (1 / 4) * LamC 5 q (x1 + x2) + 1 * LamC 5 q x2 + (-(1 / 4)) * LamC 5 q x1
        + (1 * (LamC 1 q (x1 + x2) * LamC 4 q x2))
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 4 q x1) + 3 * (LamC 2 q (x1 + x2) * LamC 3 q x1) + (-3) * (LamC 3 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 4 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![1] ![4]
    ![1] ![1] ![4]
    ![-1, 3, -3, 1] ![1, 2, 3, 4] ![4, 3, 2, 1]
    (1 / 4) 1 (-(1 / 4)) 5
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_3 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{1,2}` for the limits `LamC` (weight 5). -/
theorem fayL_1_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 2 q x1 * LamC 3 q x2
      = (1 / 12) * LamC 5 q (x1 + x2) + (-(1 / 2)) * LamC 5 q x2 + (1 / 3) * LamC 5 q x1
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 4 q x2) + 1 * (LamC 2 q (x1 + x2) * LamC 3 q x2))
        + (1 * (LamC 1 q (x1 + x2) * LamC 4 q x1) + (-2) * (LamC 2 q (x1 + x2) * LamC 3 q x1) + 1 * (LamC 3 q (x1 + x2) * LamC 2 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![2] ![3]
    ![-1, 1] ![1, 2] ![4, 3]
    ![1, -2, 1] ![1, 2, 3] ![4, 3, 2]
    (1 / 12) (-(1 / 2)) (1 / 3) 5
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_1_2 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{0,4}` for the limits `LamC` (weight 6). -/
theorem fayL_0_4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 1 q x1 * LamC 5 q x2
      = (1 / 5) * LamC 6 q (x1 + x2) + 1 * LamC 6 q x2 + (1 / 5) * LamC 6 q x1
        + (1 * (LamC 1 q (x1 + x2) * LamC 5 q x2))
        + (1 * (LamC 1 q (x1 + x2) * LamC 5 q x1) + (-4) * (LamC 2 q (x1 + x2) * LamC 4 q x1) + 6 * (LamC 3 q (x1 + x2) * LamC 3 q x1) + (-4) * (LamC 4 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 5 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![1] ![5]
    ![1] ![1] ![5]
    ![1, -4, 6, -4, 1] ![1, 2, 3, 4, 5] ![5, 4, 3, 2, 1]
    (1 / 5) 1 (1 / 5) 6
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_4 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{1,3}` for the limits `LamC` (weight 6). -/
theorem fayL_1_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 2 q x1 * LamC 4 q x2
      = (1 / 20) * LamC 6 q (x1 + x2) + (-(1 / 2)) * LamC 6 q x2 + (-(1 / 4)) * LamC 6 q x1
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 5 q x2) + 1 * (LamC 2 q (x1 + x2) * LamC 4 q x2))
        + ((-1) * (LamC 1 q (x1 + x2) * LamC 5 q x1) + 3 * (LamC 2 q (x1 + x2) * LamC 4 q x1) + (-3) * (LamC 3 q (x1 + x2) * LamC 3 q x1) + 1 * (LamC 4 q (x1 + x2) * LamC 2 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![2] ![4]
    ![-1, 1] ![1, 2] ![5, 4]
    ![-1, 3, -3, 1] ![1, 2, 3, 4] ![5, 4, 3, 2]
    (1 / 20) (-(1 / 2)) (-(1 / 4)) 6
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_1_3 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- `FAY_{2,2}` for the limits `LamC` (weight 6). -/
theorem fayL_2_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 3 q x1 * LamC 3 q x2
      = (1 / 30) * LamC 6 q (x1 + x2) + (1 / 3) * LamC 6 q x2 + (1 / 3) * LamC 6 q x1
        + (1 * (LamC 1 q (x1 + x2) * LamC 5 q x2) + (-2) * (LamC 2 q (x1 + x2) * LamC 4 q x2) + 1 * (LamC 3 q (x1 + x2) * LamC 3 q x2))
        + (1 * (LamC 1 q (x1 + x2) * LamC 5 q x1) + (-2) * (LamC 2 q (x1 + x2) * LamC 4 q x1) + 1 * (LamC 3 q (x1 + x2) * LamC 3 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![3] ![3]
    ![1, -2, 1] ![1, 2, 3] ![5, 4, 3]
    ![1, -2, 1] ![1, 2, 3] ![5, 4, 3]
    (1 / 30) (1 / 3) (1 / 3) 6
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_2_2 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- The regular combination `FAY_{0,2} + FAY_{1,1}` (weight 4): no hypothesis on `x₁ + x₂`. -/
theorem fayLreg_0_2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1) :
    LamC 1 q x1 * LamC 3 q x2 + LamC 2 q x1 * LamC 2 q x2
      = (1 / 2) * LamC 4 q (x1 + x2) + (1 / 2) * LamC 4 q x2 + (-(1 / 6)) * LamC 4 q x1
        + (1 * (LamC 2 q (x1 + x2) * LamC 2 q x2))
        + ((-1) * (LamC 2 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 3 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1, 1] ![1, 2] ![3, 2]
    ![1] ![2] ![2]
    ![-1, 1] ![2, 3] ![2, 1]
    (1 / 2) (1 / 2) (-(1 / 6)) 4
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_2 hq0 hq1 m n + fayPt_1_1 hq0 hq1 m n)
    hx1 hx2 (Or.inr ⟨by first | decide | simp [Fin.forall_fin_succ], by first | decide | simp [Fin.forall_fin_succ], by norm_num⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- The regular combination `FAY_{0,3} + FAY_{1,2}` (weight 5): no hypothesis on `x₁ + x₂`. -/
theorem fayLreg_0_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1) :
    LamC 1 q x1 * LamC 4 q x2 + LamC 2 q x1 * LamC 3 q x2
      = (1 / 3) * LamC 5 q (x1 + x2) + (1 / 2) * LamC 5 q x2 + (1 / 12) * LamC 5 q x1
        + (1 * (LamC 2 q (x1 + x2) * LamC 3 q x2))
        + (1 * (LamC 2 q (x1 + x2) * LamC 3 q x1) + (-2) * (LamC 3 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 4 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1, 1] ![1, 2] ![4, 3]
    ![1] ![2] ![3]
    ![1, -2, 1] ![2, 3, 4] ![3, 2, 1]
    (1 / 3) (1 / 2) (1 / 12) 5
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_3 hq0 hq1 m n + fayPt_1_2 hq0 hq1 m n)
    hx1 hx2 (Or.inr ⟨by first | decide | simp [Fin.forall_fin_succ], by first | decide | simp [Fin.forall_fin_succ], by norm_num⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- The regular combination `FAY_{0,4} + FAY_{1,3}` (weight 6): no hypothesis on `x₁ + x₂`. -/
theorem fayLreg_0_4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1) :
    LamC 1 q x1 * LamC 5 q x2 + LamC 2 q x1 * LamC 4 q x2
      = (1 / 4) * LamC 6 q (x1 + x2) + (1 / 2) * LamC 6 q x2 + (-(1 / 20)) * LamC 6 q x1
        + (1 * (LamC 2 q (x1 + x2) * LamC 4 q x2))
        + ((-1) * (LamC 2 q (x1 + x2) * LamC 4 q x1) + 3 * (LamC 3 q (x1 + x2) * LamC 3 q x1) + (-3) * (LamC 4 q (x1 + x2) * LamC 2 q x1) + 1 * (LamC 5 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1, 1] ![1, 2] ![5, 4]
    ![1] ![2] ![4]
    ![-1, 3, -3, 1] ![2, 3, 4, 5] ![4, 3, 2, 1]
    (1 / 4) (1 / 2) (-(1 / 20)) 6
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_4 hq0 hq1 m n + fayPt_1_3 hq0 hq1 m n)
    hx1 hx2 (Or.inr ⟨by first | decide | simp [Fin.forall_fin_succ], by first | decide | simp [Fin.forall_fin_succ], by norm_num⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- The regular combination `FAY_{1,3} + FAY_{2,2}` (weight 6): no hypothesis on `x₁ + x₂`. -/
theorem fayLreg_1_3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1) :
    LamC 2 q x1 * LamC 4 q x2 + LamC 3 q x1 * LamC 3 q x2
      = (1 / 12) * LamC 6 q (x1 + x2) + (-(1 / 6)) * LamC 6 q x2 + (1 / 12) * LamC 6 q x1
        + ((-1) * (LamC 2 q (x1 + x2) * LamC 4 q x2) + 1 * (LamC 3 q (x1 + x2) * LamC 3 q x2))
        + (1 * (LamC 2 q (x1 + x2) * LamC 4 q x1) + (-2) * (LamC 3 q (x1 + x2) * LamC 3 q x1) + 1 * (LamC 4 q (x1 + x2) * LamC 2 q x1)) := by
  have h := fay_real hq0 hq1 ![1, 1] ![2, 3] ![4, 3]
    ![-1, 1] ![2, 3] ![4, 3]
    ![1, -2, 1] ![2, 3, 4] ![4, 3, 2]
    (1 / 12) (-(1 / 6)) (1 / 12) 6
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_1_3 hq0 hq1 m n + fayPt_2_2 hq0 hq1 m n)
    hx1 hx2 (Or.inr ⟨by first | decide | simp [Fin.forall_fin_succ], by first | decide | simp [Fin.forall_fin_succ], by norm_num⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

end Tower.C6
