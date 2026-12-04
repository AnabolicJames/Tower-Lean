import Mathlib
import Tower.C6.AnchorPsiDec

/-!
# The anchor, Ψ-side step 7: the limit `Ψ^S(1/3 - s) - Sing(s) → c₀`

Written by `tools/gen_anchorlim.py`.  The Laurent parts of the soft letters against their partners give
`Σ_K Λ_K·AQ_K = ASing + Ag0 + s·ARS` (**`anchor_G_eq`**), with `ASing` the singular part (`ζ(7)/π⁵` times `s⁻¹, …, s⁻⁴`).  With `psiS_anchor_eq`,
the continuity of the `Pq` part (`continuous_APqS`), of the interior letters at `1/3, 2/3` (`continuousAt_ARegS`) and `kapK_soft`:

**`psiS_anchor_lim`**: `Ψ^S(1/3 - s) - ASing s → 4·APqS 0 + ARegS 0 + ACS 0 + Ag0` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- The singular part of `Ψ^S(1/3 - s)`. -/
noncomputable def ASing (s : ℝ) : ℝ :=
  ((-20480 : ℝ) / 81) * zr 7 / (π ^ 5 * s ^ 1)
    + ((49792 : ℝ) / 405) * zr 7 / (π ^ 5 * s ^ 2)
    + ((-5120 : ℝ) / 243) * zr 7 / (π ^ 5 * s ^ 3)
    + ((-39808 : ℝ) / 10935) * zr 7 / (π ^ 5 * s ^ 4)

/-- The constant of the Laurent part. -/
noncomputable def Ag0 : ℝ :=
  ((247232 : ℝ) / 9) * zr 7 / π ^ 5
    + ((169664 : ℝ) / 45) * zr 7 / π ^ 3
    + ((-1517696 : ℝ) / 42525) * zr 7 / π ^ 1
    + (-12288 : ℝ) * zr 5 / π ^ 3
    + ((-13312 : ℝ) / 45) * zr 5 / π ^ 1

noncomputable def ARS (s : ℝ) : ℝ :=
  ((4894976 : ℝ) / 15) * zr 7 / π ^ 5
    + ((209920 : ℝ) / 3) * zr 7 / π ^ 3
    + ((-18944 : ℝ) / 27) * zr 7 / π ^ 1
    + (-73728 : ℝ) * zr 5 / π ^ 3
    + ((-20480 : ℝ) / 3) * zr 5 / π ^ 1
    + ((-146692096 : ℝ) / 105) * s * zr 7 / π ^ 5
    + (-319104 : ℝ) * s * zr 7 / π ^ 3
    + ((652736 : ℝ) / 225) * s * zr 7 / π ^ 1
    + ((1741824 : ℝ) / 5) * s * zr 5 / π ^ 3
    + (27648 : ℝ) * s * zr 5 / π ^ 1
    + (-1203456 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + ((154624 : ℝ) / 9) * s ^ 2 * zr 7 / π ^ 1
    + (116736 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (3671424 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + ((-207296 : ℝ) / 5) * s ^ 3 * zr 7 / π ^ 1
    + (-340992 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + ((-2113152 : ℝ) / 25) * s ^ 4 * zr 7 / π ^ 1
    + ((4455552 : ℝ) / 25) * s ^ 5 * zr 7 / π ^ 1

set_option maxHeartbeats 1600000 in
theorem anchor_G_eq {s : ℝ} (hs : s ≠ 0) :
    LK1 s * AQ1 s + LK2 s * AQ2 s + LK3 s * AQ3 s + LK4 s * AQ4 s + LK5 s * AQ5 s = ASing s + Ag0 + s * ARS s := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  unfold LK1 LK2 LK3 LK4 LK5 AQ1 AQ2 AQ3 AQ4 AQ5 ASing Ag0 ARS
  field_simp
  ring

theorem continuous_APqS : Continuous APqS := by
  have q0 : Continuous (fun s : ℝ => (110592 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q1 : Continuous (fun s : ℝ => (-331776 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q2 : Continuous (fun s : ℝ => (221184 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (1 - 3 * s) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q3 : Continuous (fun s : ℝ => (-110592 : ℝ) * Pq 1 3 (2 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q4 : Continuous (fun s : ℝ => (221184 : ℝ) * Pq 1 3 (2 * (1 / 3 - s)) (1 - 3 * s) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q5 : Continuous (fun s : ℝ => (36864 : ℝ) * Pq 1 3 (1 - 3 * s) (1 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q6 : Continuous (fun s : ℝ => (331776 : ℝ) * Pq 1 3 (1 - 3 * s) (2 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 1 3 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q7 : Continuous (fun s : ℝ => (-294912 : ℝ) * Pq 2 2 0 (1 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q8 : Continuous (fun s : ℝ => (18432 : ℝ) * Pq 2 2 0 (2 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q9 : Continuous (fun s : ℝ => (184320 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q10 : Continuous (fun s : ℝ => (-147456 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q11 : Continuous (fun s : ℝ => (73728 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (1 - 3 * s) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q12 : Continuous (fun s : ℝ => (-9216 : ℝ) * Pq 2 2 (2 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q13 : Continuous (fun s : ℝ => (-516096 : ℝ) * Pq 2 2 (2 * (1 / 3 - s)) (1 - 3 * s) 4) :=
    continuous_const.mul (continuous_Pq_comp 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q14 : Continuous (fun s : ℝ => (221184 : ℝ) * Pq 1 5 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q15 : Continuous (fun s : ℝ => (-147456 : ℝ) * Pq 1 5 (1 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q16 : Continuous (fun s : ℝ => (-147456 : ℝ) * Pq 1 5 (2 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q17 : Continuous (fun s : ℝ => (-221184 : ℝ) * Pq 1 5 (1 - 3 * s) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q18 : Continuous (fun s : ℝ => (12288 : ℝ) * Pq 2 4 0 (1 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q19 : Continuous (fun s : ℝ => (24576 : ℝ) * Pq 2 4 0 (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q20 : Continuous (fun s : ℝ => (10240 : ℝ) * Pq 2 4 0 (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q21 : Continuous (fun s : ℝ => (294912 : ℝ) * Pq 4 2 0 (1 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q22 : Continuous (fun s : ℝ => (110592 : ℝ) * Pq 2 4 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q23 : Continuous (fun s : ℝ => (36864 : ℝ) * Pq 2 4 (1 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q24 : Continuous (fun s : ℝ => (184320 : ℝ) * Pq 4 2 0 (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q25 : Continuous (fun s : ℝ => (700416 : ℝ) * Pq 2 4 (2 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q26 : Continuous (fun s : ℝ => (-4096 : ℝ) * Pq 4 2 0 (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q27 : Continuous (fun s : ℝ => (-12288 : ℝ) * Pq 2 4 (1 - 3 * s) (1 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q28 : Continuous (fun s : ℝ => (749568 : ℝ) * Pq 2 4 (1 - 3 * s) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q29 : Continuous (fun s : ℝ => ((-14336 : ℝ) / 5) * Pq 2 4 (1 - 3 * s) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q30 : Continuous (fun s : ℝ => (-55296 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q31 : Continuous (fun s : ℝ => (110592 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q32 : Continuous (fun s : ℝ => (-73728 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q33 : Continuous (fun s : ℝ => (-27648 : ℝ) * Pq 3 3 (2 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q34 : Continuous (fun s : ℝ => (-1069056 : ℝ) * Pq 3 3 (2 * (1 / 3 - s)) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  have q35 : Continuous (fun s : ℝ => ((-17408 : ℝ) / 5) * Pq 3 3 (1 - 3 * s) (1 - 3 * s) 6) :=
    continuous_const.mul (continuous_Pq_comp 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by fun_prop)
      (by fun_prop))
  unfold APqS
  exact (((((((((((((((((((((((((((((((((((q0).add q1).add q2).add q3).add q4).add q5).add q6).add q7).add q8).add q9).add q10).add q11).add q12).add q13).add q14).add q15).add q16).add q17).add q18).add q19).add q20).add q21).add q22).add q23).add q24).add q25).add q26).add q27).add q28).add q29).add q30).add q31).add q32).add q33).add q34).add q35

theorem continuousAt_ARegS : ContinuousAt ARegS 0 := by
  have k1_1 : ContinuousAt (fun s : ℝ => kap 1 (1 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 0 (x := 1 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (1 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (1 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c1_1 : Continuous (fun s : ℝ => (-61440 : ℝ) * zr 7 / π ^ 4
    + (16384 : ℝ) * zr 5 / π ^ 2
    + (2211840 : ℝ) * s * zr 7 / π ^ 4
    + (-423936 : ℝ) * s * zr 5 / π ^ 2
    + (-11612160 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (2267136 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (16588800 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-3428352 : ℝ) * s ^ 3 * zr 5 / π ^ 2) := by fun_prop
  have r1_1 : ContinuousAt (fun s : ℝ => kap 1 (1 * (1 / 3 - s)) * ((-61440 : ℝ) * zr 7 / π ^ 4
    + (16384 : ℝ) * zr 5 / π ^ 2
    + (2211840 : ℝ) * s * zr 7 / π ^ 4
    + (-423936 : ℝ) * s * zr 5 / π ^ 2
    + (-11612160 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (2267136 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (16588800 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-3428352 : ℝ) * s ^ 3 * zr 5 / π ^ 2)) 0 :=
    k1_1.mul c1_1.continuousAt
  have k1_2 : ContinuousAt (fun s : ℝ => kap 1 (2 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 0 (x := 2 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (2 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (2 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c1_2 : Continuous (fun s : ℝ => (-4096 : ℝ) * zr 5 / π ^ 2
    + (1658880 : ℝ) * s * zr 7 / π ^ 4
    + (-350208 : ℝ) * s * zr 5 / π ^ 2
    + (-14929920 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (3041280 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (29859840 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-5861376 : ℝ) * s ^ 3 * zr 5 / π ^ 2) := by fun_prop
  have r1_2 : ContinuousAt (fun s : ℝ => kap 1 (2 * (1 / 3 - s)) * ((-4096 : ℝ) * zr 5 / π ^ 2
    + (1658880 : ℝ) * s * zr 7 / π ^ 4
    + (-350208 : ℝ) * s * zr 5 / π ^ 2
    + (-14929920 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (3041280 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (29859840 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-5861376 : ℝ) * s ^ 3 * zr 5 / π ^ 2)) 0 :=
    k1_2.mul c1_2.continuousAt
  have k2_1 : ContinuousAt (fun s : ℝ => kap 2 (1 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 1 (x := 1 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (1 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (1 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c2_1 : Continuous (fun s : ℝ => (34816 : ℝ) * zr 7 / π ^ 3
    + ((-16384 : ℝ) / 3) * zr 5 / π ^ 1
    + (-122880 : ℝ) * s * zr 7 / π ^ 3
    + (49152 : ℝ) * s * zr 5 / π ^ 1
    + (-691200 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (-368640 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (9676800 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (1474560 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-17832960 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (-1990656 : ℝ) * s ^ 4 * zr 5 / π ^ 1) := by fun_prop
  have r2_1 : ContinuousAt (fun s : ℝ => kap 2 (1 * (1 / 3 - s)) * ((34816 : ℝ) * zr 7 / π ^ 3
    + ((-16384 : ℝ) / 3) * zr 5 / π ^ 1
    + (-122880 : ℝ) * s * zr 7 / π ^ 3
    + (49152 : ℝ) * s * zr 5 / π ^ 1
    + (-691200 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (-368640 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (9676800 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (1474560 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-17832960 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (-1990656 : ℝ) * s ^ 4 * zr 5 / π ^ 1)) 0 :=
    k2_1.mul c2_1.continuousAt
  have k2_2 : ContinuousAt (fun s : ℝ => kap 2 (2 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 1 (x := 2 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (2 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (2 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c2_2 : Continuous (fun s : ℝ => (110592 : ℝ) * zr 7 / π ^ 3
    + ((-34816 : ℝ) / 5) * zr 5 / π ^ 1
    + (-8192 : ℝ) * s * zr 5 / π ^ 1
    + (-23639040 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (2285568 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (141834240 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (-13934592 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-212751360 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (21123072 : ℝ) * s ^ 4 * zr 5 / π ^ 1) := by fun_prop
  have r2_2 : ContinuousAt (fun s : ℝ => kap 2 (2 * (1 / 3 - s)) * ((110592 : ℝ) * zr 7 / π ^ 3
    + ((-34816 : ℝ) / 5) * zr 5 / π ^ 1
    + (-8192 : ℝ) * s * zr 5 / π ^ 1
    + (-23639040 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (2285568 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (141834240 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (-13934592 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-212751360 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (21123072 : ℝ) * s ^ 4 * zr 5 / π ^ 1)) 0 :=
    k2_2.mul c2_2.continuousAt
  have k3_1 : ContinuousAt (fun s : ℝ => kap 3 (1 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 2 (x := 1 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (1 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (1 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c3_1 : Continuous (fun s : ℝ => ((-20480 : ℝ) / 3) * zr 7 / π ^ 2
    + ((8192 : ℝ) / 9) * zr 5
    + (68608 : ℝ) * s * zr 7 / π ^ 2
    + ((-16384 : ℝ) / 3) * s * zr 5
    + (307200 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (-40960 : ℝ) * s ^ 2 * zr 5
    + (-5621760 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (417792 : ℝ) * s ^ 3 * zr 5
    + (20044800 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-1179648 : ℝ) * s ^ 4 * zr 5
    + (-21731328 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + (1105920 : ℝ) * s ^ 5 * zr 5) := by fun_prop
  have r3_1 : ContinuousAt (fun s : ℝ => kap 3 (1 * (1 / 3 - s)) * (((-20480 : ℝ) / 3) * zr 7 / π ^ 2
    + ((8192 : ℝ) / 9) * zr 5
    + (68608 : ℝ) * s * zr 7 / π ^ 2
    + ((-16384 : ℝ) / 3) * s * zr 5
    + (307200 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (-40960 : ℝ) * s ^ 2 * zr 5
    + (-5621760 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (417792 : ℝ) * s ^ 3 * zr 5
    + (20044800 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-1179648 : ℝ) * s ^ 4 * zr 5
    + (-21731328 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + (1105920 : ℝ) * s ^ 5 * zr 5)) 0 :=
    k3_1.mul c3_1.continuousAt
  have k3_2 : ContinuousAt (fun s : ℝ => kap 3 (2 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 2 (x := 2 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (2 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (2 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c3_2 : Continuous (fun s : ℝ => (5120 : ℝ) * zr 7 / π ^ 2
    + ((-4096 : ℝ) / 3) * zr 5
    + (801792 : ℝ) * s * zr 7 / π ^ 2
    + ((-192512 : ℝ) / 5) * s * zr 5
    + (-184320 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (24576 : ℝ) * s ^ 2 * zr 5
    + (-71884800 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (3022848 : ℝ) * s ^ 3 * zr 5
    + (325969920 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-13492224 : ℝ) * s ^ 4 * zr 5
    + (-392159232 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + ((80289792 : ℝ) / 5) * s ^ 5 * zr 5) := by fun_prop
  have r3_2 : ContinuousAt (fun s : ℝ => kap 3 (2 * (1 / 3 - s)) * ((5120 : ℝ) * zr 7 / π ^ 2
    + ((-4096 : ℝ) / 3) * zr 5
    + (801792 : ℝ) * s * zr 7 / π ^ 2
    + ((-192512 : ℝ) / 5) * s * zr 5
    + (-184320 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (24576 : ℝ) * s ^ 2 * zr 5
    + (-71884800 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (3022848 : ℝ) * s ^ 3 * zr 5
    + (325969920 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-13492224 : ℝ) * s ^ 4 * zr 5
    + (-392159232 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + ((80289792 : ℝ) / 5) * s ^ 5 * zr 5)) 0 :=
    k3_2.mul c3_2.continuousAt
  have k4_1 : ContinuousAt (fun s : ℝ => kap 4 (1 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 3 (x := 1 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (1 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (1 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c4_1 : Continuous (fun s : ℝ => (27648 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-1244160 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (4478976 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (-4478976 : ℝ) * s ^ 6 * zr 7 / π ^ 1) := by fun_prop
  have r4_1 : ContinuousAt (fun s : ℝ => kap 4 (1 * (1 / 3 - s)) * ((27648 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-1244160 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (4478976 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (-4478976 : ℝ) * s ^ 6 * zr 7 / π ^ 1)) 0 :=
    k4_1.mul c4_1.continuousAt
  have k4_2 : ContinuousAt (fun s : ℝ => kap 4 (2 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 3 (x := 2 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (2 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (2 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c4_2 : Continuous (fun s : ℝ => ((1617920 : ℝ) / 189) * zr 7 / π ^ 1
    + ((20480 : ℝ) / 3) * s * zr 7 / π ^ 1
    + (-1673216 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-40960 : ℝ) * s ^ 3 * zr 7 / π ^ 1
    + (75847680 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (-273162240 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (273272832 : ℝ) * s ^ 6 * zr 7 / π ^ 1) := by fun_prop
  have r4_2 : ContinuousAt (fun s : ℝ => kap 4 (2 * (1 / 3 - s)) * (((1617920 : ℝ) / 189) * zr 7 / π ^ 1
    + ((20480 : ℝ) / 3) * s * zr 7 / π ^ 1
    + (-1673216 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-40960 : ℝ) * s ^ 3 * zr 7 / π ^ 1
    + (75847680 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (-273162240 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (273272832 : ℝ) * s ^ 6 * zr 7 / π ^ 1)) 0 :=
    k4_2.mul c4_2.continuousAt
  have k5_2 : ContinuousAt (fun s : ℝ => kap 5 (2 * (1 / 3 - s))) 0 := by
    have hd := hasDerivAt_kap 4 (x := 2 * (1 / 3 - 0)) (by norm_num) (by norm_num)
    have hc : ContinuousAt (fun s : ℝ => (2 * (1 / 3 - s))) 0 := by fun_prop
    have h := ContinuousAt.comp (f := fun s : ℝ => (2 * (1 / 3 - s))) (x := 0) hd.continuousAt hc
    exact h
  have c5_2 : Continuous (fun s : ℝ => ((57344 : ℝ) / 81) * zr 7
    + ((3481600 : ℝ) / 189) * s * zr 7
    + ((-40960 : ℝ) / 3) * s ^ 2 * zr 7
    + ((-3039232 : ℝ) / 3) * s ^ 3 * zr 7
    + (40960 : ℝ) * s ^ 4 * zr 7
    + (26910720 : ℝ) * s ^ 5 * zr 7
    + (-80658432 : ℝ) * s ^ 6 * zr 7
    + ((483508224 : ℝ) / 7) * s ^ 7 * zr 7) := by fun_prop
  have r5_2 : ContinuousAt (fun s : ℝ => kap 5 (2 * (1 / 3 - s)) * (((57344 : ℝ) / 81) * zr 7
    + ((3481600 : ℝ) / 189) * s * zr 7
    + ((-40960 : ℝ) / 3) * s ^ 2 * zr 7
    + ((-3039232 : ℝ) / 3) * s ^ 3 * zr 7
    + (40960 : ℝ) * s ^ 4 * zr 7
    + (26910720 : ℝ) * s ^ 5 * zr 7
    + (-80658432 : ℝ) * s ^ 6 * zr 7
    + ((483508224 : ℝ) / 7) * s ^ 7 * zr 7)) 0 :=
    k5_2.mul c5_2.continuousAt
  unfold ARegS
  exact ((((((((r1_1).add r1_2).add r2_1).add r2_2).add r3_1).add r3_2).add r4_1).add r4_2).add r5_2

theorem continuous_ACS : Continuous ACS := by
  unfold ACS
  fun_prop

theorem continuous_AQ1 : Continuous AQ1 := by
  unfold AQ1
  fun_prop

theorem continuous_AQ2 : Continuous AQ2 := by
  unfold AQ2
  fun_prop

theorem continuous_AQ3 : Continuous AQ3 := by
  unfold AQ3
  fun_prop

theorem continuous_AQ4 : Continuous AQ4 := by
  unfold AQ4
  fun_prop

theorem continuous_AQ5 : Continuous AQ5 := by
  unfold AQ5
  fun_prop

theorem continuous_ARS : Continuous ARS := by
  unfold ARS
  fun_prop

theorem psiS_anchor_lim :
    Tendsto (fun s => PsiS (1 / 3 - s) - ASing s) (𝓝[>] 0) (𝓝 (4 * APqS 0 + ARegS 0 + ACS 0 + Ag0)) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hev : (fun s => (4 * APqS s + ARegS s + ACS s) + (((((kap 1 (1 - 3 * s) - LK1 s) * AQ1 s + (kap 2 (1 - 3 * s) - LK2 s) * AQ2 s) + (kap 3 (1 - 3 * s) - LK3 s) * AQ3 s) + (kap 4 (1 - 3 * s) - LK4 s) * AQ4 s) + (kap 5 (1 - 3 * s) - LK5 s) * AQ5 s) + (Ag0 + s * ARS s))
      =ᶠ[𝓝[>] 0] (fun s => PsiS (1 / 3 - s) - ASing s) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    obtain ⟨ha0, ha1⟩ := soft_small hs.1 hs.2
    have hs13 : s < 1 / 3 := by linarith
    rw [psiS_anchor_eq hs.1 hs13]
    have hG := anchor_G_eq (ne_of_gt hs.1)
    linear_combination (-1 : ℝ) * hG
  refine Tendsto.congr' hev ?_
  have hF : Tendsto (fun s => 4 * APqS s + ARegS s + ACS s) (𝓝[>] 0) (𝓝 (4 * APqS 0 + ARegS 0 + ACS 0)) := by
    have h1 : ContinuousAt (fun s => 4 * APqS s) 0 := continuousAt_const.mul continuous_APqS.continuousAt
    have h2 : ContinuousAt (fun s => 4 * APqS s + ARegS s) 0 := h1.add continuousAt_ARegS
    have h3 : ContinuousAt (fun s => 4 * APqS s + ARegS s + ACS s) 0 := h2.add continuous_ACS.continuousAt
    exact h3.tendsto.mono_left nhdsWithin_le_nhds
  have hK1 : Tendsto (fun s => (kap 1 (1 - 3 * s) - LK1 s) * AQ1 s) (𝓝[>] 0) (𝓝 0) := by
    have h := kap1_soft.mul ((continuous_AQ1.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    exact h
  have hK2 : Tendsto (fun s => (kap 2 (1 - 3 * s) - LK2 s) * AQ2 s) (𝓝[>] 0) (𝓝 0) := by
    have h := kap2_soft.mul ((continuous_AQ2.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    exact h
  have hK3 : Tendsto (fun s => (kap 3 (1 - 3 * s) - LK3 s) * AQ3 s) (𝓝[>] 0) (𝓝 0) := by
    have h := kap3_soft.mul ((continuous_AQ3.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    exact h
  have hK4 : Tendsto (fun s => (kap 4 (1 - 3 * s) - LK4 s) * AQ4 s) (𝓝[>] 0) (𝓝 0) := by
    have h := kap4_soft.mul ((continuous_AQ4.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    exact h
  have hK5 : Tendsto (fun s => (kap 5 (1 - 3 * s) - LK5 s) * AQ5 s) (𝓝[>] 0) (𝓝 0) := by
    have h := kap5_soft.mul ((continuous_AQ5.tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at h
    exact h
  have hR : Tendsto (fun s => Ag0 + s * ARS s) (𝓝[>] 0) (𝓝 Ag0) := by
    have h : Continuous (fun s => Ag0 + s * ARS s) := continuous_const.add (continuous_id'.mul continuous_ARS)
    exact (h.tendsto' 0 Ag0 (by simp)).mono_left nhdsWithin_le_nhds
  have hall := (hF.add (((((hK1).add hK2).add hK3).add hK4).add hK5)).add hR
  have e : 4 * APqS 0 + ARegS 0 + ACS 0 + Ag0
      = (4 * APqS 0 + ARegS 0 + ACS 0) + ((((0 + 0) + 0) + 0) + 0) + Ag0 := by ring
  rw [e]
  exact hall

end Tower.C6
