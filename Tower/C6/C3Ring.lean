import Mathlib
import Tower.C6.C3Letters

/-!
# The Gram rung, C3 step 4: the product parts of `Ψ̃_H(1/6)` in the level-6 ring

Written by `tools/gen_c3ring.py`.  The even letters are pure combinations of Eisenstein series: `24 H̃₂(y)` and `240 H̃₄(y)`
(`y = 0, 1/6, 1/3, 1/2`) are `LT2y`, `LF4y`, integer combinations of `E₂(q^d)`, `E₄(q^d)` (`d ∣ 6`).  The products of `W4`, `W6`
(the level-1 terms of `Ψ̃_H` and the products of `R4x`, `R6x`) are `Q4`, `Q6`, and in the ring of `Level6.lean`
(**`Q4_eq`**, **`Q6_eq`**): `Q4` is a combination of `E₄(q^d)` and `θE₂(q^d)`, and `Q6` a multiple of the newform
`f₆₆ = Ψ^W (T_A + T_B)` plus a combination of `E₆(q^d)` and `θE₄(q^d)`.  The proofs are `linear_combination`s over Ramanujan's
identities `Ram6`, the nine relations `Rf1`–`Rf9`, `PsiS_Gamf`, `TAs_e2`, `TBs_e2`, with multipliers from an exact reduction.
-/

namespace Tower.C6

open Tower.RV6

/-- `24 Ht_2(0)` as a power series. -/
noncomputable def LT2zero : PowerSeries ℝ := (-2 : PowerSeries ℝ) * e2_1

/-- `24 Ht_2(1/2)` as a power series. -/
noncomputable def LT2half : PowerSeries ℝ := (2 : PowerSeries ℝ) * e2_1 + (-8 : PowerSeries ℝ) * e2_2

/-- `24 Ht_2(1/3)` as a power series. -/
noncomputable def LT2third : PowerSeries ℝ := (1 : PowerSeries ℝ) * e2_1 + (-9 : PowerSeries ℝ) * e2_3

/-- `24 Ht_2(1/6)` as a power series. -/
noncomputable def LT2sixth : PowerSeries ℝ := (-1 : PowerSeries ℝ) * e2_1 + (4 : PowerSeries ℝ) * e2_2 + (9 : PowerSeries ℝ) * e2_3 + (-36 : PowerSeries ℝ) * e2_6

/-- `240 Ht_4(0)` as a power series. -/
noncomputable def LF4zero : PowerSeries ℝ := (2 : PowerSeries ℝ) * e4_1

/-- `240 Ht_4(1/2)` as a power series. -/
noncomputable def LF4half : PowerSeries ℝ := (-2 : PowerSeries ℝ) * e4_1 + (32 : PowerSeries ℝ) * e4_2

/-- `240 Ht_4(1/3)` as a power series. -/
noncomputable def LF4third : PowerSeries ℝ := (-1 : PowerSeries ℝ) * e4_1 + (81 : PowerSeries ℝ) * e4_3

/-- `240 Ht_4(1/6)` as a power series. -/
noncomputable def LF4sixth : PowerSeries ℝ := (1 : PowerSeries ℝ) * e4_1 + (-16 : PowerSeries ℝ) * e4_2 + (-81 : PowerSeries ℝ) * e4_3 + (1296 : PowerSeries ℝ) * e4_6

/-- `1 · 576 · PW4` (the products of `W4`, scaled to integer coefficients). -/
noncomputable def Q4 : PowerSeries ℝ :=
  (-294912 : PowerSeries ℝ) * (LT2zero * LT2sixth)
    + (18432 : PowerSeries ℝ) * (LT2zero * LT2third)
    + (184320 : PowerSeries ℝ) * (LT2sixth * LT2sixth)
    + (-368640 : PowerSeries ℝ) * (LT2sixth * LT2third)
    + (73728 : PowerSeries ℝ) * (LT2sixth * LT2half)
    + (-9216 : PowerSeries ℝ) * (LT2third * LT2third)
    + (-294912 : PowerSeries ℝ) * (LT2third * LT2half)

set_option maxHeartbeats 4000000 in
/-- **The product part of weight 4 in the level-6 ring.** -/
theorem Q4_eq : (5 : PowerSeries ℝ) * Q4 = (92160 : PowerSeries ℝ) * e4_1 + (-1179648 : PowerSeries ℝ) * e4_2 + (-7464960 : PowerSeries ℝ) * e4_3 + (95551488 : PowerSeries ℝ) * e4_6 + (19906560 : PowerSeries ℝ) * theta e2_1 + (-53084160 : PowerSeries ℝ) * theta e2_2 + (-238878720 : PowerSeries ℝ) * theta e2_3 + (-477757440 : PowerSeries ℝ) * theta e2_6 := by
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
  unfold Q4 LT2half LT2sixth LT2third LT2zero
  linear_combination ((-1658880 : PowerSeries ℝ)) * ht1
    + ((4423680 : PowerSeries ℝ)) * ht2
    + ((19906560 : PowerSeries ℝ)) * ht3
    + ((39813120 : PowerSeries ℝ)) * ht6
    + ((1566720 : PowerSeries ℝ)) * r1
    + ((-1916928 : PowerSeries ℝ)) * r2
    + ((-17418240 : PowerSeries ℝ)) * r3
    + ((-27869184 : PowerSeries ℝ)) * r4
    + ((-5760000 : PowerSeries ℝ)) * r9

/-- `5 · 5760 · PW6` (the products of `W6`, scaled to integer coefficients). -/
noncomputable def Q6 : PowerSeries ℝ :=
  (61440 : PowerSeries ℝ) * (LT2zero * LF4sixth)
    + (122880 : PowerSeries ℝ) * (LT2zero * LF4third)
    + (51200 : PowerSeries ℝ) * (LT2zero * LF4half)
    + (1474560 : PowerSeries ℝ) * (LT2sixth * LF4zero)
    + (921600 : PowerSeries ℝ) * (LT2third * LF4zero)
    + (-20480 : PowerSeries ℝ) * (LT2half * LF4zero)
    + (-552960 : PowerSeries ℝ) * (LT2sixth * LF4third)
    + (921600 : PowerSeries ℝ) * (LT2sixth * LF4half)
    + (-921600 : PowerSeries ℝ) * (LT2third * LF4half)
    + (675840 : PowerSeries ℝ) * (LT2half * LF4sixth)
    + (-675840 : PowerSeries ℝ) * (LT2half * LF4third)
    + (-14336 : PowerSeries ℝ) * (LT2half * LF4half)
    + (-1105920 : PowerSeries ℝ) * (LT2third * LF4sixth)
    + (-552960 : PowerSeries ℝ) * (LT2third * LF4third)
    + (368640 : PowerSeries ℝ) * (LT2sixth * LF4sixth)

set_option maxHeartbeats 4000000 in
/-- **The product part of weight 6 in the level-6 ring.** -/
theorem Q6_eq : (147 : PowerSeries ℝ) * Q6 = (133772083200 : PowerSeries ℝ) * Tower.RV6.PsiS * (TAs + TBs) + (-77209600 : PowerSeries ℝ) * e6_1 + (812646400 : PowerSeries ℝ) * e6_2 + (56703836160 : PowerSeries ℝ) * e6_3 + (-619173642240 : PowerSeries ℝ) * e6_6 + (-5588803584 : PowerSeries ℝ) * theta e4_1 + (-1040449536 : PowerSeries ℝ) * theta e4_2 + (118513704960 : PowerSeries ℝ) * theta e4_3 := by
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
  unfold Q6 LF4half LF4sixth LF4third LF4zero LT2half LT2sixth LT2third LT2zero
  linear_combination ((1862934528 : PowerSeries ℝ)) * hu1
    + ((346816512 : PowerSeries ℝ)) * hu2
    + ((-39504568320 : PowerSeries ℝ)) * hu3
    + ((-5160960 : PowerSeries ℝ) * (TAs) + (-5160960 : PowerSeries ℝ) * (TBs)) * hP
    + ((4730880 : PowerSeries ℝ) * (e4_1) + (18923520 : PowerSeries ℝ) * (e4_2) + (-731566080 : PowerSeries ℝ) * (e4_3) + (-2926264320 : PowerSeries ℝ) * (e4_6) + (5376000 : PowerSeries ℝ) * (e2_1) * (e2_1) + (-21504000 : PowerSeries ℝ) * (e2_1) * (e2_2) + (-290304000 : PowerSeries ℝ) * (e2_1) * (e2_3) + (580608000 : PowerSeries ℝ) * (e2_1) * (e2_6) + (21504000 : PowerSeries ℝ) * (e2_2) * (e2_2) + (580608000 : PowerSeries ℝ) * (e2_2) * (e2_3) + (-1161216000 : PowerSeries ℝ) * (e2_2) * (e2_6) + (3919104000 : PowerSeries ℝ) * (e2_3) * (e2_3) + (-15676416000 : PowerSeries ℝ) * (e2_3) * (e2_6) + (15676416000 : PowerSeries ℝ) * (e2_6) * (e2_6)) * hA
    + ((4730880 : PowerSeries ℝ) * (e4_1) + (18923520 : PowerSeries ℝ) * (e4_2) + (-731566080 : PowerSeries ℝ) * (e4_3) + (-2926264320 : PowerSeries ℝ) * (e4_6) + (5376000 : PowerSeries ℝ) * (e2_1) * (e2_1) + (-21504000 : PowerSeries ℝ) * (e2_1) * (e2_2) + (-290304000 : PowerSeries ℝ) * (e2_1) * (e2_3) + (580608000 : PowerSeries ℝ) * (e2_1) * (e2_6) + (21504000 : PowerSeries ℝ) * (e2_2) * (e2_2) + (580608000 : PowerSeries ℝ) * (e2_2) * (e2_3) + (-1161216000 : PowerSeries ℝ) * (e2_2) * (e2_6) + (3919104000 : PowerSeries ℝ) * (e2_3) * (e2_3) + (-15676416000 : PowerSeries ℝ) * (e2_3) * (e2_6) + (15676416000 : PowerSeries ℝ) * (e2_6) * (e2_6)) * hB
    + ((-1785724928 : PowerSeries ℝ)) * r5
    + ((-188284928 : PowerSeries ℝ)) * r6
    + ((61809868800 : PowerSeries ℝ)) * r7
    + ((77396705280 : PowerSeries ℝ)) * r8
    + ((2439069696 : PowerSeries ℝ) * (e2_1) + (-326172672 : PowerSeries ℝ) * (e2_2) + (-1548288000 : PowerSeries ℝ) * (e2_3) + (-10559324160 : PowerSeries ℝ) * (e2_6)) * r1
    + ((-2205622272 : PowerSeries ℝ) * (e2_1) + (7012368384 : PowerSeries ℝ) * (e2_2) + (11619901440 : PowerSeries ℝ) * (e2_3) + (-31043174400 : PowerSeries ℝ) * (e2_6)) * r2
    + ((-3901685760 : PowerSeries ℝ) * (e2_1) + (25360957440 : PowerSeries ℝ) * (e2_2) + (-87787929600 : PowerSeries ℝ) * (e2_3) + (122903101440 : PowerSeries ℝ) * (e2_6)) * r3
    + ((-2438553600 : PowerSeries ℝ) * (e2_1) + (-65353236480 : PowerSeries ℝ) * (e2_2) + (215080427520 : PowerSeries ℝ) * (e2_3) + (-219469824000 : PowerSeries ℝ) * (e2_6)) * r4
    + ((-32256000 : PowerSeries ℝ) * (e2_1) + (33319673856 : PowerSeries ℝ) * (e2_2) + (-40539082752 : PowerSeries ℝ) * (e2_3) + (-18687320064 : PowerSeries ℝ) * (e2_6)) * r9

end Tower.C6
