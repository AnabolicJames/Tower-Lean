import Mathlib
import Tower.C6.C3Ring

/-!
# The anchor, Ψ-side constant step 1: the even products at the thirds in the level-6 ring

Written by `tools/gen_anchorring.py`.  The flat integrand of the anchor (the `Pq` part of `Ψ^S(1/3 - s)` at `s = 0`, completed: soft points
read as level 1) has letters at `1/3`, `2/3` and `0`.  After parity and the Fay reduction of the odd products at `1/3`, the even products
left are `H̃₂(⅓)²`, `H̃₂(0)H̃₂(⅓)` (weight 4) and `H̃₂H̃₄` at `(⅓,⅓), (0,⅓), (⅓,0), (0,0)` (weight 6).  In the ring of `Level6.lean`
(**`QA4_eq`**, **`QA6_eq`**) they are combinations of `E_k(q), E_k(q³)` and `θE_{k-2}(q), θE_{k-2}(q³)` only: no cusp form, level 3.
-/

namespace Tower.C6

open Tower.RV6

/-- `1 · 576 · W4` of the anchor (the even products of the flat integrand, scaled to integers). -/
noncomputable def QA4 : PowerSeries ℝ :=
  (-248832 : PowerSeries ℝ) * (LT2third * LT2third)
    + (-718848 : PowerSeries ℝ) * (LT2zero * LT2third)

set_option maxHeartbeats 4000000 in
/-- **The even products of the anchor, weight 4, in the level-6 ring.** -/
theorem QA4_eq : (5 : PowerSeries ℝ) * QA4 = (1714176 : PowerSeries ℝ) * e4_1 + (-138848256 : PowerSeries ℝ) * e4_3 + (-13271040 : PowerSeries ℝ) * theta e2_1 + (-656916480 : PowerSeries ℝ) * theta e2_3 := by
  have h := ram6
  have r1 := Rf1_eq_zero h
  have r2 := Rf2_eq_zero h
  have r3 := Rf3_eq_zero h
  have r4 := Rf4_eq_zero h
  have r5 := Rf5_eq_zero h
  have r6 := Rf6_eq_zero h
  have r7 := Rf7_eq_zero h
  have r8 := Rf8_eq_zero h
  have r9 := Rf9_eq_zero h
  simp only [Rf1, Rf2, Rf3, Rf4, Rf5, Rf6, Rf7, Rf8, Rf9] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  have hP := PsiS_Gamf
  simp only [Gamf] at hP
  have hA := TAs_e2
  have hB := TBs_e2
  unfold Ram6 at h
  obtain ⟨ht1, ht2, ht3, ht6, hu1, hu2, hu3, hu6, -, -, -, -⟩ := h
  unfold QA4 LT2third LT2zero
  linear_combination ((1105920 : PowerSeries ℝ)) * ht1
    + ((54743040 : PowerSeries ℝ)) * ht3
    + ((-2820096 : PowerSeries ℝ)) * r1
    + ((-8460288 : PowerSeries ℝ)) * r3
    + ((7050240 : PowerSeries ℝ)) * r9

/-- `5 · 5760 · W6` of the anchor (the even products of the flat integrand, scaled to integers). -/
noncomputable def QA6 : PowerSeries ℝ :=
  (5529600 : PowerSeries ℝ) * (LT2third * LF4third)
    + (3870720 : PowerSeries ℝ) * (LT2zero * LF4third)
    + (16384 : PowerSeries ℝ) * (LT2zero * LF4zero)
    + (6082560 : PowerSeries ℝ) * (LT2third * LF4zero)

set_option maxHeartbeats 4000000 in
/-- **The even products of the anchor, weight 6, in the level-6 ring.** -/
theorem QA6_eq : (7 : PowerSeries ℝ) * QA6 = (40460288 : PowerSeries ℝ) * e6_1 + (-29829980160 : PowerSeries ℝ) * e6_3 + (-117497856 : PowerSeries ℝ) * theta e4_1 + (-31979888640 : PowerSeries ℝ) * theta e4_3 := by
  have h := ram6
  have r1 := Rf1_eq_zero h
  have r2 := Rf2_eq_zero h
  have r3 := Rf3_eq_zero h
  have r4 := Rf4_eq_zero h
  have r5 := Rf5_eq_zero h
  have r6 := Rf6_eq_zero h
  have r7 := Rf7_eq_zero h
  have r8 := Rf8_eq_zero h
  have r9 := Rf9_eq_zero h
  simp only [Rf1, Rf2, Rf3, Rf4, Rf5, Rf6, Rf7, Rf8, Rf9] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  have hP := PsiS_Gamf
  simp only [Gamf] at hP
  have hA := TAs_e2
  have hB := TBs_e2
  unfold Ram6 at h
  obtain ⟨ht1, ht2, ht3, ht6, hu1, hu2, hu3, hu6, -, -, -, -⟩ := h
  unfold QA6 LF4third LF4zero LT2third LT2zero
  linear_combination ((39165952 : PowerSeries ℝ)) * hu1
    + ((10659962880 : PowerSeries ℝ)) * hu3
    + ((-79626240 : PowerSeries ℝ)) * r5
    + ((-2149908480 : PowerSeries ℝ)) * r7
    + ((139345920 : PowerSeries ℝ) * (e2_1) + (-418037760 : PowerSeries ℝ) * (e2_3)) * r1
    + ((-418037760 : PowerSeries ℝ) * (e2_1) + (1254113280 : PowerSeries ℝ) * (e2_3)) * r3
    + ((1950842880 : PowerSeries ℝ) * (e2_2) + (-2508226560 : PowerSeries ℝ) * (e2_3) + (-836075520 : PowerSeries ℝ) * (e2_6)) * r9

end Tower.C6
