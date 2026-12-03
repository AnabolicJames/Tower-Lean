import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder
import Tower.C6.TwPole
import Tower.RV5.Defs
import Tower.RV5.Tw5Scale
import Tower.RV5.Tw5LadderS
import Tower.RV5.Tw5Max23
import Tower.RV5.Tw5Quad
import Tower.RV5.Det5

/-!
# The quadratic relation of the pair `I₀²K₀³`, `I₀K₀⁴`

**`quad23 : Quad23`**, with no hypotheses:

`104 IKM(2,3;1) IKM(1,4;1) = 225 (IKM(2,3;3) IKM(1,4;1) + IKM(2,3;1) IKM(1,4;3))`.

This removes one of the two hypotheses of `Det5.lean`.  The Casoratian route again, for the Mellin transforms
`t5A23`, `t5A` of `I₀²K₀³`, `I₀K₀⁴` (`t5Hyp23_bessel`):

* `I₀²K₀³` is admissible (`twAdm_twMono_2030`: `I₀²K₀³ ≤ 8 e^{-t}` for `t ≥ 1`, from `I₀ ≤ e^t`, `K₀ ≤ 2 e^{-t}`), although
  the general criterion `twAdm_twMono` does not apply to it; the regular part and the pole `3! e^{κs}/s⁴` follow as in
  `Tower/C6/TwPole.lean` (`twAdm_besselIK_sub_twLg_of`, `twM_besselIK_pole_of`);
* its Mellin recurrence is `t5Rec_twMono_2030` (`Tw5LadderS.lean`, the scaled ladder);
* `t5_quad_abstract23` (`Tw5Max23.lean`) is the relation.

With `ikm23_1_pos`, the determinant of Zhou and Broadhurst depends on `SumRule5` alone:
**`r51_eq_det_of_sumRule`**, **`mu5_eq_det_of_sumRule`**, **`rv5_iff_det_of_sumRule`**.  `SumRule5` itself is proved in
`Tw5Quad2.lean`, which states the three results with no hypotheses.
-/

namespace Tower.RV5

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
open Tower.C6

/-! ## Admissibility of `I₀² K₀³` -/

/-- `I₀(t)² K₀(t)³ ≤ 8 e^{-t}` for `t ≥ 1`. -/
theorem twMono_2030_le_exp {t : ℝ} (ht : 1 ≤ t) : twMono 2 0 3 0 t ≤ 8 * Real.exp (-t) := by
  have h0 : 0 < t := by linarith
  have hX : besselI0 t ≤ Real.exp t := Tower.RV6.besselI0_le_exp h0
  have hZ := besselK0_le_two_exp (x := t) (by linarith)
  have hX0 : 0 ≤ besselI0 t := (Tower.RV6.besselI0_pos t).le
  have hZ0 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have e1 : besselI0 t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ hX0 hX 2
  have e3 : besselK0 t ^ 3 ≤ (2 * Real.exp (-t)) ^ 3 := pow_le_pow_left₀ hZ0 hZ 3
  have h1 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp : Real.exp t ^ 2 * (2 * Real.exp (-t)) ^ 3 = 8 * Real.exp (-t) := by
    have h2 : Real.exp t ^ 2 * (2 * Real.exp (-t)) ^ 3
        = 8 * (Real.exp t * Real.exp (-t)) ^ 2 * Real.exp (-t) := by ring
    rw [h2, h1]
    ring
  have hm : twMono 2 0 3 0 t = besselI0 t ^ 2 * besselK0 t ^ 3 := by
    unfold twMono
    ring
  rw [hm, ← hexp]
  exact mul_le_mul e1 e3 (pow_nonneg hZ0 3) (pow_nonneg (Real.exp_pos t).le 2)

/-- The monomial `I₀² K₀³` is admissible. -/
theorem twAdm_twMono_2030 : TwAdm 0 (twMono 2 0 3 0) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (2 + 0)) (C' := 8) (k := 0) (m := 3)
    (continuousOn_twMono 2 0 3 0) (by rw [Nat.cast_zero, neg_zero]) (fun t ht ht1 => ?_)
    (fun t ht => ?_)
  · rw [abs_of_nonneg (twMono_nonneg 2 0 3 0 ht), pow_zero, one_mul]
    have h1 := twMono_le_small 2 0 3 0 ht ht1
    rw [pow_zero, mul_one] at h1
    exact h1
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMono_nonneg 2 0 3 0 ht0)]
    exact twMono_2030_le_exp ht

theorem t5Adm_f23 : TwAdm 0 (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3) := by
  rw [← twMono_zero_eq]
  exact twAdm_twMono_2030

/-! ## Regular part and pole, from admissibility alone -/

/-- `twAdm_besselIK_sub_twLg` of `Tower/C6/TwPole.lean`, with the admissibility of `I₀^a K₀^{n+1}` as a
hypothesis. -/
theorem twAdm_besselIK_sub_twLg_of {a n : ℕ}
    (hA : TwAdm 0 (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1))) :
    TwAdm (-2) (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) := by
  have h2 := twAdm_twLg_pow n
  refine ⟨hA.cont.sub h2.cont, hA.top.sub h2.top, fun b hb => ?_⟩
  exact isBigO_nhdsGT_of_bound (C := (a : ℝ) * Real.exp 1 ^ a + ((n + 1 : ℕ) : ℝ)) (k := 2)
    (m := n + 1 + 1) (fun t ht ht1 => abs_besselIK_sub_twLg_le a (n + 1) ht ht1)
    (by rw [Nat.cast_ofNat]; exact hb)

/-- `twM_besselIK_pole` of `Tower/C6/TwPole.lean`, with the admissibility of `I₀^a K₀^{n+1}` as a hypothesis. -/
theorem twM_besselIK_pole_of {a n : ℕ}
    (hA : TwAdm 0 (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1))) {s : ℂ} (hs : 0 < s.re) :
    twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1)) s
      = twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) s
        + ((n + 1).factorial : ℂ) * Complex.exp (twKap * s) / s ^ (n + 2) := by
  have h1 : TwAdm 0 (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) :=
    (twAdm_besselIK_sub_twLg_of hA).mono (by norm_num)
  have h2 := twAdm_twLg_pow n
  have e : (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1))
      = fun t : ℝ => (besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1))
          + twLg t ^ (n + 1) := by
    funext t
    ring
  calc twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1)) s
      = twM (fun t : ℝ => (besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1))
          + twLg t ^ (n + 1)) s := by rw [← e]
    _ = twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) s
          + twM (fun t : ℝ => twLg t ^ (n + 1)) s := twM_add h1 h2 hs
    _ = _ := by rw [twM_twLg_pow n hs]

/-! ## The functions of `T5Hyp23` -/

/-- `A(s) = ∫₀^∞ I₀(t)² K₀(t)³ t^{s-1} dt`. -/
noncomputable def t5A23 (s : ℂ) : ℂ := twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3) s

/-- The regular part of `t5A23` at `0`: the Mellin transform of `I₀² K₀³ - twLg³`. -/
noncomputable def t5Ar23 (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 - twLg t ^ 3) s

theorem t5Adm_reg23 : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 - twLg t ^ 3) :=
  twAdm_besselIK_sub_twLg_of (a := 2) (n := 2) t5Adm_f23

/-- `A(s) = Ar(s) + 3! e^{a₀ s}/s⁴` for `Re s > 0`. -/
theorem t5A23_pole {s : ℂ} (hs : 0 < s.re) :
    t5A23 s = t5Ar23 s + 6 * Complex.exp (twKap * s) / s ^ 4 := by
  have h := twM_besselIK_pole_of (a := 2) (n := 2) t5Adm_f23 hs
  have e : ((2 + 1).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [e] at h
  exact h

/-- The Mellin recurrence of `t5A23`. -/
theorem t5Rec_t5A23 {s : ℂ} (hs : 0 < s.re) :
    t5Rec s (t5A23 s) (t5A23 (s + 2)) (t5A23 (s + 4)) (t5A23 (s + 6)) = 0 := by
  have h := t5Rec_twMono_2030 hs
  rw [twMono_zero_eq] at h
  exact h

/-- **The Mellin transforms of `I₀² K₀³` and `I₀ K₀⁴` satisfy the hypotheses of `Tw5Max23.lean`.** -/
theorem t5Hyp23_bessel : T5Hyp23 t5A23 t5A t5Ar23 t5Ar (twKap : ℂ) where
  diffA := t5Adm_f23.differentiableOn
  diffB := t5Adm_fA.differentiableOn
  bddA := t5Adm_f23.bdd_strip
  bddB := t5Adm_fA.bdd_strip
  recA := fun _ hs => t5Rec_t5A23 hs
  recB := fun _ hs => t5Rec_t5A hs
  diffAr := t5Adm_reg23.differentiableOn
  diffBr := t5Adm_regA.differentiableOn
  poleA := fun _ hs => t5A23_pole hs
  poleB := fun _ hs => t5A_pole hs

/-! ## The relation -/

theorem t5A23_two : t5A23 2 = ((ikm23_1 : ℝ) : ℂ) := twM_two _

theorem t5A23_four : t5A23 4 = ((ikm23_3 : ℝ) : ℂ) := t5twM_four _

/-- **The quadratic relation of the pair `I₀²K₀³`, `I₀K₀⁴`**:
`104 IKM(2,3;1) IKM(1,4;1) = 225 (IKM(2,3;3) IKM(1,4;1) + IKM(2,3;1) IKM(1,4;3))`. -/
theorem quad23 : Quad23 := by
  have h := t5_quad_abstract23 t5Hyp23_bessel
  rw [t5A23_two, t5A23_four, t5A_two, t5A_four] at h
  have h2 : ((104 * ikm23_1 * ikm14_1 : ℝ) : ℂ)
      = ((225 * (ikm23_3 * ikm14_1 + ikm23_1 * ikm14_3) : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h2

/-! ## `IKM(2,3;1) > 0` -/

theorem integrableOn_ikm23_1 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t) (Set.Ioi 0) := by
  have h2 : (0 : ℝ) < (2 : ℂ).re := by norm_num
  have h := t5Adm_f23.mellinConvergent h2
  have hc : IntegrableOn (fun t : ℝ => ((besselI0 t ^ 2 * besselK0 t ^ 3 * t : ℝ) : ℂ))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    show (t : ℂ) ^ ((2 : ℂ) - 1) • ((besselI0 t ^ 2 * besselK0 t ^ 3 : ℝ) : ℂ)
      = ((besselI0 t ^ 2 * besselK0 t ^ 3 * t : ℝ) : ℂ)
    rw [e, Complex.cpow_one, smul_eq_mul]
    push_cast
    ring
  refine IntegrableOn.congr_fun hc.re (fun t _ => ?_) measurableSet_Ioi
  show (((besselI0 t ^ 2 * besselK0 t ^ 3 * t : ℝ) : ℂ)).re = besselI0 t ^ 2 * besselK0 t ^ 3 * t
  exact Complex.ofReal_re _

theorem ikm23_1_pos : 0 < ikm23_1 := by
  have hpos : ∀ t : ℝ, 0 < t → 0 < besselI0 t ^ 2 * besselK0 t ^ 3 * t := fun t ht =>
    mul_pos (mul_pos (pow_pos (Tower.RV6.besselI0_pos t) 2) (pow_pos (Tower.RV6.besselK0_pos ht) 3)) ht
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hpos t ht).le)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t) := by
    intro t ht
    exact Function.mem_support.mpr (hpos t ht).ne'
  unfold ikm23_1
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn integrableOn_ikm23_1,
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ## The determinant, from the sum rule alone -/

/-- **Zhou's determinant for `R₅,₁`, from `SumRule5`.** -/
theorem r51_eq_det_of_sumRule (hB : SumRule5) : R51 = Real.sqrt 15 * π / 4 * detN5 :=
  r51_eq_det_of quad23 hB ikm23_1_pos.ne'

/-- **Zhou's (1.9), from `SumRule5`**: `μ₅ = (15√15/(2π³)) detN5`. -/
theorem mu5_eq_det_of_sumRule (hB : SumRule5) : mu5 = 15 * Real.sqrt 15 / (2 * π ^ 3) * detN5 :=
  mu5_eq_det_of quad23 hB ikm23_1_pos.ne'

/-- **The conjecture of Rodriguez Villegas for five steps and Broadhurst's determinant (101)**, from `SumRule5`:
for every real `L`, `μ₅ = 6 (√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`. -/
theorem rv5_iff_det_of_sumRule (hB : SumRule5) (L : ℝ) :
    mu5 = 6 * (Real.sqrt 15 / (2 * π)) ^ 5 * L ↔ detN5 = 45 / (8 * π ^ 2) * L :=
  rv5_iff_det_of quad23 hB ikm23_1_pos.ne' L

end Tower.RV5
