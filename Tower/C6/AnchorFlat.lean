import Mathlib
import Tower.C6.AnchorRing
import Tower.C6.C3Integrand
import Tower.C6.AnchorCot

/-!
# The anchor, Ψ-side constant step 2: the flat integrand at the thirds

Written by `tools/gen_anchorflat.py`.  The flat integrand `AFlat` is the completed integrand of the `Pq` part of `Ψ^S(1/3 - s)` at `s = 0`:
the `PiF` at the points `1/3, 2/3`, the `PiF0` (level-1 letter first) where one point is soft, `Z^n (H̃⁰H̃⁰ - κ⁰κ⁰)` where both are, and
the soft odd letters dropped.  Parity moves `2/3` to `1/3`; **`fay_third_13`**, **`fay_third_33`**, **`fay_third_15`** remove the odd
products at `1/3`; the even products are `QA4`, `QA6` on the axis (**`QA4_axis`**, **`QA6_axis`**).  **`aflat_integrand`**:
`AFlat Z = Z⁴ JA4 Z + Z⁶ JA6 Z`, `JA4` in `Σσ₃(n)e^{-2πndZ}, Σnσ₁(n)e^{-2πndZ}`, `JA6` in `Σσ₅, Σnσ₃` (`d = 1, 3`): no constants, no cusp form.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`H̃₁H̃₃` at `1/3`** (`dfay_2` at `(1/3, 1/3)`). -/
theorem fay_third_13 {Z : ℝ} (hZ : 0 < Z) :
    Ht 1 (1 / 3) Z * Ht 3 (1 / 3) Z = -qc 2 1 (1 / 3) Z - Ht 2 (1 / 3) Z ^ 2 / 2 := by
  have h := dfay_2 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    qc_2_twothirds] at h
  linear_combination (1 / 4 : ℝ) * h

/-- **`H̃₃²` at `1/3`** (`dfay_4` at `(1/3, 1/3)` and `deg4`). -/
theorem fay_third_33 {Z : ℝ} (hZ : 0 < Z) :
    Ht 3 (1 / 3) Z ^ 2 = 4 * (Ht 2 (1 / 3) Z * Ht 4 (1 / 3) Z) - Ht 6 (1 / 3) Z / 3 + 2 * qc 4 1 (1 / 3) Z := by
  have h4 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    Ht_4_twothirds hZ, Ht_5_twothirds hZ, qc_4_twothirds] at h4
  have hd := deg4 (a := (1 / 3)) (by norm_num) (by norm_num) hZ
  linear_combination (-1 / 6 : ℝ) * h4 + (1 / 3 : ℝ) * hd

/-- **`H̃₁H̃₅` at `1/3`** (`dfay_4` at `(1/3, 1/3)` and `deg4`). -/
theorem fay_third_15 {Z : ℝ} (hZ : 0 < Z) :
    Ht 1 (1 / 3) Z * Ht 5 (1 / 3) Z = -8 * (Ht 2 (1 / 3) Z * Ht 4 (1 / 3) Z) + Ht 6 (1 / 3) Z / 2 - 4 * qc 4 1 (1 / 3) Z := by
  have h4 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    Ht_4_twothirds hZ, Ht_5_twothirds hZ, qc_4_twothirds] at h4
  have hd := deg4 (a := (1 / 3)) (by norm_num) (by norm_num) hZ
  linear_combination (1 / 2 : ℝ) * h4 + (-1 / 2 : ℝ) * hd

theorem kap_one_twothirds : kap 1 (2 / 3) = -kap 1 (1 / 3) := by
  have h := kap_one_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  exact h

/-! ## `QA4`, `QA6` on the axis -/

/-- `QA4` at `q = e^{-2πy}`. -/
noncomputable def QA4R (y : ℝ) : ℝ :=
  (-248832 : ℝ) * (LT2thirdR y * LT2thirdR y) + (-718848 : ℝ) * (LT2zeroR y * LT2thirdR y)

open Tower.RV6 in
theorem ev_QA4 {y : ℝ} (hy : 0 < y) : Ev y QA4 (QA4R y) := by
  unfold QA4 QA4R
  exact (Ev.add hy (Ev.cmul (-248832) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LT2third hy))) (Ev.cmul (-718848) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LT2third hy))))

set_option maxHeartbeats 1000000 in
open Tower.RV6 in
/-- **`QA4_eq` on the axis.** -/
theorem QA4_axis {y : ℝ} (hy : 0 < y) :
    5 * QA4R y = (1714176 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-138848256 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (-13271040 : ℝ) * ((-24) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y) + (-656916480 : ℝ) * ((-72) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * y)) := by
  have h1 : Ev y ((5 : PowerSeries ℝ) * QA4) (5 * QA4R y) := Ev.cmul 5 (by simp only [map_ofNat]) (ev_QA4 hy)
  have h2 : Ev y ((1714176 : PowerSeries ℝ) * e4_1 + (-138848256 : PowerSeries ℝ) * e4_3 + (-13271040 : PowerSeries ℝ) * theta e2_1 + (-656916480 : PowerSeries ℝ) * theta e2_3) ((1714176 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) y) + (-138848256 : ℝ) * (1 + 240 * RV6.qa (RV6.sig 3) (3 * y)) + (-13271040 : ℝ) * ((-24) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y) + (-656916480 : ℝ) * ((-72) * RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * y))) :=
    (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (1714176) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_1 hy)) (Ev.cmul (-138848256) (by simp only [map_neg, map_one, map_ofNat]) (ev_e4_3 hy))) (Ev.cmul (-13271040) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_1 hy))) (Ev.cmul (-656916480) (by simp only [map_neg, map_one, map_ofNat]) (ev_th2_3 hy)))
  rw [QA4_eq] at h1
  exact h1.2.symm.trans h2.2

/-- `QA6` at `q = e^{-2πy}`. -/
noncomputable def QA6R (y : ℝ) : ℝ :=
  (5529600 : ℝ) * (LT2thirdR y * LF4thirdR y) + (3870720 : ℝ) * (LT2zeroR y * LF4thirdR y) + (16384 : ℝ) * (LT2zeroR y * LF4zeroR y) + (6082560 : ℝ) * (LT2thirdR y * LF4zeroR y)

open Tower.RV6 in
theorem ev_QA6 {y : ℝ} (hy : 0 < y) : Ev y QA6 (QA6R y) := by
  unfold QA6 QA6R
  exact (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (5529600) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4third hy))) (Ev.cmul (3870720) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LF4third hy)))) (Ev.cmul (16384) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2zero hy) (ev_LF4zero hy)))) (Ev.cmul (6082560) (by simp only [map_neg, map_one, map_ofNat]) (Ev.mul hy (ev_LT2third hy) (ev_LF4zero hy))))

set_option maxHeartbeats 1000000 in
open Tower.RV6 in
/-- **`QA6_eq` on the axis.** -/
theorem QA6_axis {y : ℝ} (hy : 0 < y) :
    7 * QA6R y = (40460288 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) y) + (-29829980160 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (3 * y)) + (-117497856 : ℝ) * ((240) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y) + (-31979888640 : ℝ) * ((720) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * y)) := by
  have h1 : Ev y ((7 : PowerSeries ℝ) * QA6) (7 * QA6R y) := Ev.cmul 7 (by simp only [map_ofNat]) (ev_QA6 hy)
  have h2 : Ev y ((40460288 : PowerSeries ℝ) * e6_1 + (-29829980160 : PowerSeries ℝ) * e6_3 + (-117497856 : PowerSeries ℝ) * theta e4_1 + (-31979888640 : PowerSeries ℝ) * theta e4_3) ((40460288 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) y) + (-29829980160 : ℝ) * (1 + (-504) * RV6.qa (RV6.sig 5) (3 * y)) + (-117497856 : ℝ) * ((240) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y) + (-31979888640 : ℝ) * ((720) * RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * y))) :=
    (Ev.add hy (Ev.add hy (Ev.add hy (Ev.cmul (40460288) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_1 hy)) (Ev.cmul (-29829980160) (by simp only [map_neg, map_one, map_ofNat]) (ev_e6_3 hy))) (Ev.cmul (-117497856) (by simp only [map_neg, map_one, map_ofNat]) (ev_th4_1 hy))) (Ev.cmul (-31979888640) (by simp only [map_neg, map_one, map_ofNat]) (ev_th4_3 hy)))
  rw [QA6_eq] at h1
  exact h1.2.symm.trans h2.2

/-! ## The flat integrand -/

/-- The flat integrand of the anchor at the thirds. -/
noncomputable def AFlat (Z : ℝ) : ℝ :=
  (110592 : ℝ) * PiF 1 3 (1 / 3) (1 / 3) 4 Z
    + (-331776 : ℝ) * PiF 1 3 (1 / 3) (2 / 3) 4 Z
    + (-110592 : ℝ) * PiF 1 3 (2 / 3) (1 / 3) 4 Z
    + (-294912 : ℝ) * PiF0 2 2 (1 / 3) 4 Z
    + (18432 : ℝ) * PiF0 2 2 (2 / 3) 4 Z
    + (184320 : ℝ) * PiF 2 2 (1 / 3) (1 / 3) 4 Z
    + (-147456 : ℝ) * PiF 2 2 (1 / 3) (2 / 3) 4 Z
    + (73728 : ℝ) * PiF0 2 2 (1 / 3) 4 Z
    + (-9216 : ℝ) * PiF 2 2 (2 / 3) (2 / 3) 4 Z
    + (-516096 : ℝ) * PiF0 2 2 (2 / 3) 4 Z
    + (221184 : ℝ) * PiF 1 5 (1 / 3) (2 / 3) 6 Z
    + (12288 : ℝ) * PiF0 2 4 (1 / 3) 6 Z
    + (24576 : ℝ) * PiF0 2 4 (2 / 3) 6 Z
    + (10240 : ℝ) * (Z ^ 6 * (Ht0 2 Z * Ht0 4 Z - kap0 2 * kap0 4))
    + (294912 : ℝ) * PiF0 4 2 (1 / 3) 6 Z
    + (110592 : ℝ) * PiF 2 4 (1 / 3) (2 / 3) 6 Z
    + (36864 : ℝ) * PiF0 4 2 (1 / 3) 6 Z
    + (184320 : ℝ) * PiF0 4 2 (2 / 3) 6 Z
    + (700416 : ℝ) * PiF0 4 2 (2 / 3) 6 Z
    + (-4096 : ℝ) * (Z ^ 6 * (Ht0 4 Z * Ht0 2 Z - kap0 4 * kap0 2))
    + (-12288 : ℝ) * PiF0 2 4 (1 / 3) 6 Z
    + (749568 : ℝ) * PiF0 2 4 (2 / 3) 6 Z
    + ((-14336 : ℝ) / 5) * (Z ^ 6 * (Ht0 2 Z * Ht0 4 Z - kap0 2 * kap0 4))
    + (-55296 : ℝ) * PiF 3 3 (1 / 3) (1 / 3) 6 Z
    + (110592 : ℝ) * PiF 3 3 (1 / 3) (2 / 3) 6 Z
    + (-27648 : ℝ) * PiF 3 3 (2 / 3) (2 / 3) 6 Z

/-- The weight-4 part of the flat integrand, divided by `Z^4`. -/
noncomputable def JA4 (Z : ℝ) : ℝ :=
  (142848 : ℝ) * (RV6.qa (RV6.sig 3) Z) + (-11570688 : ℝ) * (RV6.qa (RV6.sig 3) (3 * Z)) + (387072 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) Z) + (8957952 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * Z))

/-- The weight-6 part of the flat integrand, divided by `Z^6`. -/
noncomputable def JA6 (Z : ℝ) : ℝ :=
  ((-1376768 : ℝ) / 25) * (RV6.qa (RV6.sig 5) Z) + ((204913152 : ℝ) / 5) * (RV6.qa (RV6.sig 5) (3 * Z)) + ((-1943552 : ℝ) / 5) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) Z) + (-53747712 : ℝ) * (RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * Z))

set_option maxHeartbeats 8000000 in
/-- **The flat integrand of the anchor**: `AFlat Z = Z⁴ JA4 Z + Z⁶ JA6 Z`. -/
theorem aflat_integrand {Z : ℝ} (hZ : 0 < Z) : AFlat Z = Z ^ 4 * JA4 Z + Z ^ 6 * JA6 Z := by
  obtain ⟨k2t, k3t, k4t, k5t, k6t⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)
  obtain ⟨k2w, k3w, k4w, k5w, k6w⟩ := kap_solved (a := (2 / 3)) (by norm_num) (by norm_num)
  have p1 := Ht_1_twothirds hZ
  have p2 := Ht_2_twothirds hZ
  have p3 := Ht_3_twothirds hZ
  have p4 := Ht_4_twothirds hZ
  have p5 := Ht_5_twothirds hZ
  have p6 := Ht_6_twothirds hZ
  have f13 := fay_third_13 hZ
  have f33 := fay_third_33 hZ
  have f15 := fay_third_15 hZ
  have hL2third := LT2third_eq hZ
  have hL4third := LF4third_eq hZ
  have hL2zero := LT2zero_eq hZ
  have hL4zero := LF4zero_eq hZ
  have hQA4 := QA4_axis hZ
  unfold QA4R at hQA4
  have hQA6 := QA6_axis hZ
  unfold QA6R at hQA6
  have hH6 : Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3) := Ht6_third_eq Z
  have hq21 := qc_third 2 1 hZ
  have hq41 := qc_third 4 1 hZ
  have hq50 := qc_third 5 0 hZ
  have c21_1 : qc 2 1 0 Z = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) Z := qc_one_zero 1 hZ
  have c41_1 : qc 4 1 0 Z = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) Z := qc_one_zero 3 hZ
  have c50_1 := qc_zero_sig 5 hZ
  have c21_3 : qc 2 1 0 (3 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) (3 * Z) := qc_one_zero 1 (by linarith : (0 : ℝ) < 3 * Z)
  have c41_3 : qc 4 1 0 (3 * Z) = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) (3 * Z) := qc_one_zero 3 (by linarith : (0 : ℝ) < 3 * Z)
  have c50_3 := qc_zero_sig 5 (by linarith : (0 : ℝ) < 3 * Z)
  have k23 := kap_one_twothirds
  have k3sq := kap1_third_sq
  have k02 := kap0_two
  have k04 := kap0_four
  unfold AFlat PiF PiF0 JA4 JA6
  linear_combination ((-110592 : ℝ) * Z ^ 4 * (Ht 3 (1 / 3) Z)) * p1
    + ((884736 : ℝ) * Z ^ 6 * (Ht0 4 Z) + (-497664 : ℝ) * Z ^ 4 * (Ht0 2 Z) + (-156672 : ℝ) * Z ^ 4 * (Ht 2 (1 / 3) Z) + (-9216 : ℝ) * Z ^ 4 * (Ht 2 (2 / 3) Z)) * p2
    + ((138240 : ℝ) * Z ^ 6 * (Ht 3 (1 / 3) Z) + (-27648 : ℝ) * Z ^ 6 * (Ht 3 (2 / 3) Z) + (-331776 : ℝ) * Z ^ 4 * (Ht 1 (1 / 3) Z)) * p3
    + ((774144 : ℝ) * Z ^ 6 * (Ht0 2 Z) + (110592 : ℝ) * Z ^ 6 * (Ht 2 (1 / 3) Z)) * p4
    + ((221184 : ℝ) * Z ^ 6 * (Ht 1 (1 / 3) Z)) * p5
    + ((552960 : ℝ) * Z ^ 4) * f13
    + ((-193536 : ℝ) * Z ^ 6) * f33
    + ((-221184 : ℝ) * Z ^ 6) * f15
    + ((46080 : ℝ) * Z ^ 6 * (Ht 4 (1 / 3) Z) + (50688 : ℝ) * Z ^ 6 * (Ht0 4 Z) + (-29952 : ℝ) * Z ^ 4 * (Ht0 2 Z) + (-10368 : ℝ) * Z ^ 4 * (Ht 2 (1 / 3) Z) + (-432 : ℝ) * Z ^ 4 * (LT2thirdR Z)) * hL2third
    + (((16128 : ℝ) / 5) * Z ^ 6 * (Ht0 2 Z) + (192 : ℝ) * Z ^ 6 * (LT2thirdR Z)) * hL4third
    + (((2048 : ℝ) / 15) * Z ^ 6 * (Ht0 4 Z) + ((672 : ℝ) / 5) * Z ^ 6 * (LF4thirdR Z) + (-1248 : ℝ) * Z ^ 4 * (LT2thirdR Z)) * hL2zero
    + (((1056 : ℝ) / 5) * Z ^ 6 * (LT2thirdR Z) + ((128 : ℝ) / 225) * Z ^ 6 * (LT2zeroR Z)) * hL4zero
    + (((1 : ℝ) / 2880) * Z ^ 4) * hQA4
    + (((1 : ℝ) / 201600) * Z ^ 6) * hQA6
    + ((-46080 : ℝ) * Z ^ 6) * hH6
    + ((-552960 : ℝ) * Z ^ 4) * hq21
    + ((497664 : ℝ) * Z ^ 6) * hq41
    + ((-92160 : ℝ) * Z ^ 6) * hq50
    + ((276480 : ℝ) * Z ^ 4) * c21_1
    + ((-248832 : ℝ) * Z ^ 6) * c41_1
    + ((46080 : ℝ) * Z ^ 6) * c50_1
    + ((-7464960 : ℝ) * Z ^ 4) * c21_3
    + ((60466176 : ℝ) * Z ^ 6) * c41_3
    + ((-33592320 : ℝ) * Z ^ 6) * c50_3
    + ((-221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 3))) * k5w
    + ((-442368 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (-774144 : ℝ) * Z ^ 6 * (kap0 2) + (-110592 : ℝ) * Z ^ 6 * (kap 2 (1 / 3))) * k4w
    + ((884736 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (1548288 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap0 2) + (221184 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) + (55296 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 2 (2 / 3)) + (-1327104 : ℝ) * Z ^ 6 * (kap 2 (2 / 3)) * (kap 1 (1 / 3)) + (-110592 : ℝ) * Z ^ 6 * (kap 3 (1 / 3)) + (27648 : ℝ) * Z ^ 6 * (kap 3 (2 / 3)) + (331776 : ℝ) * Z ^ 4 * (kap 1 (1 / 3))) * k3w
    + ((-110592 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (5308416 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (4644864 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap0 2) + (663552 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) + (110592 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 2 (2 / 3)) + (-27648 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (-3538944 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 2 (2 / 3)) * (kap 1 (1 / 3)) + (884736 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 3 (1 / 3)) + (-1548288 : ℝ) * Z ^ 6 * (kap0 2) * (kap 2 (2 / 3)) + (387072 : ℝ) * Z ^ 6 * (kap0 2) + (-221184 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 2 (2 / 3)) + (55296 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) + (-884736 : ℝ) * Z ^ 6 * (kap0 4) + (-9216 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (663552 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (497664 : ℝ) * Z ^ 4 * (kap0 2) + (147456 : ℝ) * Z ^ 4 * (kap 2 (1 / 3)) + (9216 : ℝ) * Z ^ 4 * (kap 2 (2 / 3)) + (-2304 : ℝ) * Z ^ 4) * k2w
    + ((110592 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (-5419008 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (-4644864 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap0 2) + (-663552 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) + (5419008 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (55296 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (4644864 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap0 2) * (kap 1 (1 / 3)) + (663552 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) + (-5419008 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-2267136 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (221184 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 3 (1 / 3)) + (-4644864 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap0 2) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-1548288 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap0 2) + (-663552 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) + (884736 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap0 4) + (5419008 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (2267136 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-221184 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 3 (1 / 3)) + (6912 : ℝ) * Z ^ 6 * (kap 1 (2 / 3)) + (4644864 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (1548288 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 3)) + (663552 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (221184 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) + (-884736 : ℝ) * Z ^ 6 * (kap0 4) * (kap 1 (1 / 3)) + (-5419008 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-2267136 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (221184 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 3 (1 / 3)) + (-228096 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (55296 : ℝ) * Z ^ 6 * (kap 3 (1 / 3)) + (9216 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) + (-672768 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) + (-497664 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap0 2) + (-147456 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 2 (1 / 3)) + (672768 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (4608 : ℝ) * Z ^ 4 * (kap 1 (2 / 3)) + (497664 : ℝ) * Z ^ 4 * (kap0 2) * (kap 1 (1 / 3)) + (147456 : ℝ) * Z ^ 4 * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) + (-672768 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-170496 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) + (110592 : ℝ) * Z ^ 4 * (kap 3 (1 / 3))) * k23
    + ((-46080 : ℝ) * Z ^ 6) * k6t
    + ((92160 : ℝ) * Z ^ 6 * (kap 1 (1 / 3))) * k5t
    + ((-368640 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) + (184320 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3))) * k4t
    + ((1953792 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) + (-589824 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-55296 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) + (331776 : ℝ) * Z ^ 6 * (kap 3 (1 / 3)) + (-221184 : ℝ) * Z ^ 4 * (kap 1 (1 / 3))) * k3t
    + ((-737280 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 2 (1 / 3)) + (5013504 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (184320 : ℝ) * Z ^ 6 * (kap 2 (1 / 3)) + (-331776 : ℝ) * Z ^ 6 * (kap0 4) + (-6856704 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-1769472 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-59904 : ℝ) * Z ^ 6 + (221184 : ℝ) * Z ^ 4 * (kap0 2) + (-184320 : ℝ) * Z ^ 4 * (kap 2 (1 / 3)) + (-405504 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (9216 : ℝ) * Z ^ 4) * k2t
    + ((-4644864 : ℝ) * Z ^ 6 * (kap0 2) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (-1935360 : ℝ) * Z ^ 6 * (kap0 2) + (1216512 : ℝ) * Z ^ 6 * (kap0 4) + (12275712 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (6773760 : ℝ) * Z ^ 6 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (1294848 : ℝ) * Z ^ 6 + (-718848 : ℝ) * Z ^ 4 * (kap0 2) + (1078272 : ℝ) * Z ^ 4 * (kap 1 (1 / 3)) * (kap 1 (1 / 3)) + (352512 : ℝ) * Z ^ 4) * k3sq
    + (((-16384 : ℝ) / 5) * Z ^ 6 * (kap0 4) + (-258048 : ℝ) * Z ^ 6 + (-239616 : ℝ) * Z ^ 4) * k02
    + (((6086656 : ℝ) / 15) * Z ^ 6) * k04

end Tower.C6
