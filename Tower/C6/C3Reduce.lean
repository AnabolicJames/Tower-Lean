import Mathlib
import Tower.C6.DegFay

/-!
# The Gram rung, C3 step 2: the Fay reduction of the odd products at `t = 1/6`

Written by `tools/gen_c3reduce.py`.  At `t = 1/6` the product part `Ψ̃_H(1/6)` contains products of two odd letters (`H̃₁ H̃₃`, `H̃₁ H̃₅`,
`H̃₃ H̃₃` at `1/6`, `1/3`).  Two instances of `dfay_2` (weight 4) and six instances of `dfay_4` with `deg4` at `1/3` (weight 6) rewrite
the sums `W4x`, `W6x` of the products at points in `{1/6, 1/3, 1/2}` as `R4x`, `R6x`: products of even letters, `H̃₆(1/3)` and the
derivative letters `qc_{2,1}`, `qc_{4,1}` (**`W4x_eq`**, **`W6x_eq`**).  Points `2/3`, `5/6` are moved to `1/3`, `1/6` by parity, and the
odd letters vanish at `1/2`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Values at `2/3`, `5/6` and `1/2` by parity -/

theorem Ht_1_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 1 (5 / 6) Z = -Ht 1 (1 / 6) Z := by
  have h : Ht 1 (1 - (1 / 6)) Z = (-1) ^ (0 + 1) * Ht 1 (1 / 6) Z := Ht_one_sub 0 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem Ht_2_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 2 (5 / 6) Z = Ht 2 (1 / 6) Z := by
  have h : Ht 2 (1 - (1 / 6)) Z = (-1) ^ (1 + 1) * Ht 2 (1 / 6) Z := Ht_one_sub 1 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem Ht_3_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 3 (5 / 6) Z = -Ht 3 (1 / 6) Z := by
  have h : Ht 3 (1 - (1 / 6)) Z = (-1) ^ (2 + 1) * Ht 3 (1 / 6) Z := Ht_one_sub 2 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem Ht_4_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 4 (5 / 6) Z = Ht 4 (1 / 6) Z := by
  have h : Ht 4 (1 - (1 / 6)) Z = (-1) ^ (3 + 1) * Ht 4 (1 / 6) Z := Ht_one_sub 3 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem Ht_5_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 5 (5 / 6) Z = -Ht 5 (1 / 6) Z := by
  have h : Ht 5 (1 - (1 / 6)) Z = (-1) ^ (4 + 1) * Ht 5 (1 / 6) Z := Ht_one_sub 4 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem Ht_6_fivesixths {Z : ℝ} (hZ : 0 < Z) : Ht 6 (5 / 6) Z = Ht 6 (1 / 6) Z := by
  have h : Ht 6 (1 - (1 / 6)) Z = (-1) ^ (5 + 1) * Ht 6 (1 / 6) Z := Ht_one_sub 5 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  rw [h]
  ring

theorem qc_0_fivesixths (Z : ℝ) : qc 0 1 (5 / 6) Z = qc 0 1 (1 / 6) Z := by
  have h := qc_one_sub 0 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_0_fivesixths (Z : ℝ) : qs 0 1 (5 / 6) Z = -qs 0 1 (1 / 6) Z := by
  have h := qs_one_sub 0 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qc_1_fivesixths (Z : ℝ) : qc 1 1 (5 / 6) Z = qc 1 1 (1 / 6) Z := by
  have h := qc_one_sub 1 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_1_fivesixths (Z : ℝ) : qs 1 1 (5 / 6) Z = -qs 1 1 (1 / 6) Z := by
  have h := qs_one_sub 1 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qc_2_fivesixths (Z : ℝ) : qc 2 1 (5 / 6) Z = qc 2 1 (1 / 6) Z := by
  have h := qc_one_sub 2 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_2_fivesixths (Z : ℝ) : qs 2 1 (5 / 6) Z = -qs 2 1 (1 / 6) Z := by
  have h := qs_one_sub 2 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qc_3_fivesixths (Z : ℝ) : qc 3 1 (5 / 6) Z = qc 3 1 (1 / 6) Z := by
  have h := qc_one_sub 3 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_3_fivesixths (Z : ℝ) : qs 3 1 (5 / 6) Z = -qs 3 1 (1 / 6) Z := by
  have h := qs_one_sub 3 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qc_4_fivesixths (Z : ℝ) : qc 4 1 (5 / 6) Z = qc 4 1 (1 / 6) Z := by
  have h := qc_one_sub 4 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_4_fivesixths (Z : ℝ) : qs 4 1 (5 / 6) Z = -qs 4 1 (1 / 6) Z := by
  have h := qs_one_sub 4 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qc_5_fivesixths (Z : ℝ) : qc 5 1 (5 / 6) Z = qc 5 1 (1 / 6) Z := by
  have h := qc_one_sub 5 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem qs_5_fivesixths (Z : ℝ) : qs 5 1 (5 / 6) Z = -qs 5 1 (1 / 6) Z := by
  have h := qs_one_sub 5 1 (1 / 6) Z
  rw [show (1 : ℝ) - (1 / 6) = (5 / 6) by norm_num] at h
  exact h

theorem Ht_1_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 1 (2 / 3) Z = -Ht 1 (1 / 3) Z := by
  have h : Ht 1 (1 - (1 / 3)) Z = (-1) ^ (0 + 1) * Ht 1 (1 / 3) Z := Ht_one_sub 0 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem Ht_2_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 2 (2 / 3) Z = Ht 2 (1 / 3) Z := by
  have h : Ht 2 (1 - (1 / 3)) Z = (-1) ^ (1 + 1) * Ht 2 (1 / 3) Z := Ht_one_sub 1 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem Ht_3_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 3 (2 / 3) Z = -Ht 3 (1 / 3) Z := by
  have h : Ht 3 (1 - (1 / 3)) Z = (-1) ^ (2 + 1) * Ht 3 (1 / 3) Z := Ht_one_sub 2 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem Ht_4_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 4 (2 / 3) Z = Ht 4 (1 / 3) Z := by
  have h : Ht 4 (1 - (1 / 3)) Z = (-1) ^ (3 + 1) * Ht 4 (1 / 3) Z := Ht_one_sub 3 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem Ht_5_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 5 (2 / 3) Z = -Ht 5 (1 / 3) Z := by
  have h : Ht 5 (1 - (1 / 3)) Z = (-1) ^ (4 + 1) * Ht 5 (1 / 3) Z := Ht_one_sub 4 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem Ht_6_twothirds {Z : ℝ} (hZ : 0 < Z) : Ht 6 (2 / 3) Z = Ht 6 (1 / 3) Z := by
  have h : Ht 6 (1 - (1 / 3)) Z = (-1) ^ (5 + 1) * Ht 6 (1 / 3) Z := Ht_one_sub 5 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  rw [h]
  ring

theorem qc_0_twothirds (Z : ℝ) : qc 0 1 (2 / 3) Z = qc 0 1 (1 / 3) Z := by
  have h := qc_one_sub 0 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_0_twothirds (Z : ℝ) : qs 0 1 (2 / 3) Z = -qs 0 1 (1 / 3) Z := by
  have h := qs_one_sub 0 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qc_1_twothirds (Z : ℝ) : qc 1 1 (2 / 3) Z = qc 1 1 (1 / 3) Z := by
  have h := qc_one_sub 1 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_1_twothirds (Z : ℝ) : qs 1 1 (2 / 3) Z = -qs 1 1 (1 / 3) Z := by
  have h := qs_one_sub 1 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qc_2_twothirds (Z : ℝ) : qc 2 1 (2 / 3) Z = qc 2 1 (1 / 3) Z := by
  have h := qc_one_sub 2 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_2_twothirds (Z : ℝ) : qs 2 1 (2 / 3) Z = -qs 2 1 (1 / 3) Z := by
  have h := qs_one_sub 2 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qc_3_twothirds (Z : ℝ) : qc 3 1 (2 / 3) Z = qc 3 1 (1 / 3) Z := by
  have h := qc_one_sub 3 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_3_twothirds (Z : ℝ) : qs 3 1 (2 / 3) Z = -qs 3 1 (1 / 3) Z := by
  have h := qs_one_sub 3 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qc_4_twothirds (Z : ℝ) : qc 4 1 (2 / 3) Z = qc 4 1 (1 / 3) Z := by
  have h := qc_one_sub 4 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_4_twothirds (Z : ℝ) : qs 4 1 (2 / 3) Z = -qs 4 1 (1 / 3) Z := by
  have h := qs_one_sub 4 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qc_5_twothirds (Z : ℝ) : qc 5 1 (2 / 3) Z = qc 5 1 (1 / 3) Z := by
  have h := qc_one_sub 5 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem qs_5_twothirds (Z : ℝ) : qs 5 1 (2 / 3) Z = -qs 5 1 (1 / 3) Z := by
  have h := qs_one_sub 5 1 (1 / 3) Z
  rw [show (1 : ℝ) - (1 / 3) = (2 / 3) by norm_num] at h
  exact h

theorem Ht_1_half {Z : ℝ} (hZ : 0 < Z) : Ht 1 (1 / 2) Z = 0 := by
  have h : Ht 1 (1 - 1 / 2) Z = (-1) ^ (0 + 1) * Ht 1 (1 / 2) Z := Ht_one_sub 0 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  norm_num at h
  linarith

theorem Ht_3_half {Z : ℝ} (hZ : 0 < Z) : Ht 3 (1 / 2) Z = 0 := by
  have h : Ht 3 (1 - 1 / 2) Z = (-1) ^ (2 + 1) * Ht 3 (1 / 2) Z := Ht_one_sub 2 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  norm_num at h
  linarith

theorem Ht_5_half {Z : ℝ} (hZ : 0 < Z) : Ht 5 (1 / 2) Z = 0 := by
  have h : Ht 5 (1 - 1 / 2) Z = (-1) ^ (4 + 1) * Ht 5 (1 / 2) Z := Ht_one_sub 4 (by norm_num) (by norm_num) hZ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  norm_num at h
  linarith

theorem qs_0_half (Z : ℝ) : qs 0 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 0 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem qs_1_half (Z : ℝ) : qs 1 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 1 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem qs_2_half (Z : ℝ) : qs 2 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 2 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem qs_3_half (Z : ℝ) : qs 3 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 3 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem qs_4_half (Z : ℝ) : qs 4 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 4 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

theorem qs_5_half (Z : ℝ) : qs 5 1 (1 / 2) Z = 0 := by
  have h := qs_one_sub 5 1 (1 / 2) Z
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- The products of `Ψ̃_H(1/6)` of weight 4 at points in `{1/6, 1/3, 1/2}` (odd letters at `1/2` omitted). -/
noncomputable def W4x (Z : ℝ) : ℝ :=
  (-110592 : ℝ) * (Ht 1 (1 / 3) Z * Ht 3 (1 / 6) Z)
    + (-331776 : ℝ) * (Ht 1 (1 / 6) Z * Ht 3 (1 / 3) Z)
    + (110592 : ℝ) * (Ht 1 (1 / 6) Z * Ht 3 (1 / 6) Z)
    + (-516096 : ℝ) * (Ht 2 (1 / 3) Z * Ht 2 (1 / 2) Z)
    + (-9216 : ℝ) * (Ht 2 (1 / 3) Z * Ht 2 (1 / 3) Z)
    + (73728 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 2) Z)
    + (-147456 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 3) Z)
    + (184320 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 6) Z)

/-- The reduced form of `W4x`: no product of two odd letters. -/
noncomputable def R4x (Z : ℝ) : ℝ :=
  (-294912 : ℝ) * (Ht 2 (1 / 3) Z * Ht 2 (1 / 2) Z)
    + (-9216 : ℝ) * (Ht 2 (1 / 3) Z * Ht 2 (1 / 3) Z)
    + (73728 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 2) Z)
    + (-368640 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 3) Z)
    + (184320 : ℝ) * (Ht 2 (1 / 6) Z * Ht 2 (1 / 6) Z)
    + (221184 : ℝ) * (qc 2 1 (1 / 2) Z)
    + (-221184 : ℝ) * (qc 2 1 (1 / 6) Z)

set_option maxHeartbeats 1600000 in
/-- **The Fay reduction of `W4`** (`Z > 0`). -/
theorem W4x_eq {Z : ℝ} (hZ : 0 < Z) : W4x Z = R4x Z := by
  have h0 := dfay_2 (x1 := (1 / 6)) (x2 := (1 / 6)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 6 : ℝ) + 1 / 6 = (1 / 3) by norm_num] at h0
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h0
  have h1 := dfay_2 (x1 := (1 / 6)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 6 : ℝ) + 1 / 3 = (1 / 2) by norm_num] at h1
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h1
  unfold W4x R4x
  linear_combination (110592 : ℝ) * h0 + (-110592 : ℝ) * h1

/-- The products of `Ψ̃_H(1/6)` of weight 6 at points in `{1/6, 1/3, 1/2}` (odd letters at `1/2` omitted). -/
noncomputable def W6x (Z : ℝ) : ℝ :=
  (221184 : ℝ) * (Ht 1 (1 / 6) Z * Ht 5 (1 / 3) Z)
    + ((-14336 : ℝ) / 5) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 2) Z)
    + (749568 : ℝ) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 3) Z)
    + (-12288 : ℝ) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 6) Z)
    + (700416 : ℝ) * (Ht 2 (1 / 3) Z * Ht 4 (1 / 2) Z)
    + (36864 : ℝ) * (Ht 2 (1 / 6) Z * Ht 4 (1 / 2) Z)
    + (110592 : ℝ) * (Ht 2 (1 / 6) Z * Ht 4 (1 / 3) Z)
    + (-27648 : ℝ) * (Ht 3 (1 / 3) Z * Ht 3 (1 / 3) Z)
    + (110592 : ℝ) * (Ht 3 (1 / 6) Z * Ht 3 (1 / 3) Z)
    + (-55296 : ℝ) * (Ht 3 (1 / 6) Z * Ht 3 (1 / 6) Z)

/-- The reduced form of `W6x`: no product of two odd letters. -/
noncomputable def R6x (Z : ℝ) : ℝ :=
  (9216 : ℝ) * (Ht 6 (1 / 3) Z)
    + ((-14336 : ℝ) / 5) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 2) Z)
    + (-135168 : ℝ) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 3) Z)
    + (135168 : ℝ) * (Ht 2 (1 / 2) Z * Ht 4 (1 / 6) Z)
    + (-184320 : ℝ) * (Ht 2 (1 / 3) Z * Ht 4 (1 / 2) Z)
    + (-110592 : ℝ) * (Ht 2 (1 / 3) Z * Ht 4 (1 / 3) Z)
    + (-221184 : ℝ) * (Ht 2 (1 / 3) Z * Ht 4 (1 / 6) Z)
    + (184320 : ℝ) * (Ht 2 (1 / 6) Z * Ht 4 (1 / 2) Z)
    + (-110592 : ℝ) * (Ht 2 (1 / 6) Z * Ht 4 (1 / 3) Z)
    + (73728 : ℝ) * (Ht 2 (1 / 6) Z * Ht 4 (1 / 6) Z)
    + (-368640 : ℝ) * (qc 4 1 (1 / 2) Z)
    + (-608256 : ℝ) * (qc 4 1 (1 / 3) Z)

set_option maxHeartbeats 1600000 in
/-- **The Fay reduction of `W6`** (`Z > 0`). -/
theorem W6x_eq {Z : ℝ} (hZ : 0 < Z) : W6x Z = R6x Z := by
  have h0 := dfay_4 (x1 := (1 / 6)) (x2 := (1 / 6)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 6 : ℝ) + 1 / 6 = (1 / 3) by norm_num] at h0
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h0
  have h1 := dfay_4 (x1 := (1 / 6)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 6 : ℝ) + 1 / 3 = (1 / 2) by norm_num] at h1
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h1
  have h2 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 6)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 6 = (1 / 2) by norm_num] at h2
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h2
  have h3 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = (2 / 3) by norm_num] at h3
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h3
  have h4 := dfay_4 (x1 := (1 / 2)) (x2 := (1 / 6)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 2 : ℝ) + 1 / 6 = (2 / 3) by norm_num] at h4
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h4
  have h5 := dfay_4 (x1 := (2 / 3)) (x2 := (1 / 6)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (2 / 3 : ℝ) + 1 / 6 = (5 / 6) by norm_num] at h5
  try simp only [Ht_1_fivesixths hZ, Ht_2_fivesixths hZ, Ht_3_fivesixths hZ, Ht_4_fivesixths hZ, Ht_5_fivesixths hZ, Ht_6_fivesixths hZ, qc_0_fivesixths, qs_0_fivesixths, qc_1_fivesixths, qs_1_fivesixths, qc_2_fivesixths, qs_2_fivesixths, qc_3_fivesixths, qs_3_fivesixths, qc_4_fivesixths, qs_4_fivesixths, qc_5_fivesixths, qs_5_fivesixths, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ, Ht_5_twothirds hZ, Ht_6_twothirds hZ, qc_0_twothirds, qs_0_twothirds, qc_1_twothirds, qs_1_twothirds, qc_2_twothirds, qs_2_twothirds, qc_3_twothirds, qs_3_twothirds, qc_4_twothirds, qs_4_twothirds, qc_5_twothirds, qs_5_twothirds, Ht_1_half hZ, Ht_3_half hZ, Ht_5_half hZ, qs_0_half, qs_1_half, qs_2_half, qs_3_half, qs_4_half, qs_5_half] at h5
  have h6 := deg4 (a := (1 / 3)) (by norm_num) (by norm_num) hZ
  unfold W6x R6x
  linear_combination (18432 : ℝ) * h0 + (221184 : ℝ) * h1 + (-36864 : ℝ) * h2 + (4608 : ℝ) * h3 + (36864 : ℝ) * h4 + (-9216 : ℝ) * h5 + (-9216 : ℝ) * h6

end Tower.C6
