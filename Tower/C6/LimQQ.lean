import Mathlib
import Tower.C6.QQDom
import Tower.C6.PoleQ

/-!
# The limit `LimQQ`, from `RungC0`

`Y(s) - (256/π⁷) poleQ(s) = ∫₀^∞ FQ(s, ·)` for `0 < s ≤ 1` (`YS_sub_poleQ`: the polar part is `pole_ctQ`),
split at `y = 1`; dominated convergence on each piece (the dominations of `QQDom`) gives

* **`limQQ_of_C0 : RungC0 → LimQQ`**,
* `rungQQb_of_C0 : RungC0 → RungQQb`,
* **`c6_of_R2_QQa_C0_Gram : RungR2 → RungQQa → RungC0 → RungGram → L(f, 7) = (128π²/6075) det M₂`**.
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (xm xm_pos Pax)

/-! ## Integrability of `FQ s` on the two pieces -/

theorem integrableOn_FQ_Ioc (hC : RungC0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IntegrableOn (FQ s) (Set.Ioc (0 : ℝ) 1) := by
  have hm : AEStronglyMeasurable (FQ s) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ((continuousOn_FQ s).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖FQ s y‖ ≤ KF0 := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact FQ_bound_Ioc hC hy hs0 hs1
  have hK : IntegrableOn (fun _ : ℝ => KF0) (Set.Ioc (0 : ℝ) 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  exact Integrable.mono' hK hm hb

theorem integrableOn_FQ_Ioi {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IntegrableOn (FQ s) (Set.Ioi (1 : ℝ)) := by
  have hm : AEStronglyMeasurable (FQ s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ((continuousOn_FQ s).mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioi (1 : ℝ))), ‖FQ s y‖ ≤ GQ y := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact FQ_bound_Ioi (Set.mem_Ioi.mp hy) hs0 hs1
  exact Integrable.mono' integrableOn_GQ hm hb

theorem integrableOn_fQ_Ioc (hC : RungC0) : IntegrableOn fQ (Set.Ioc (0 : ℝ) 1) :=
  IntegrableOn.congr_fun (integrableOn_FQ_Ioc hC (le_refl 0) zero_le_one)
    (fun y _ => FQ_zero y) measurableSet_Ioc

theorem integrableOn_fQ_Ioi : IntegrableOn fQ (Set.Ioi (1 : ℝ)) :=
  IntegrableOn.congr_fun (integrableOn_FQ_Ioi (le_refl 0) zero_le_one)
    (fun y _ => FQ_zero y) measurableSet_Ioi

/-! ## Dominated convergence on each piece -/

theorem tendsto_intQ_Ioc (hC : RungC0) :
    Tendsto (fun s : ℝ => ∫ y in Set.Ioc (0 : ℝ) 1, FQ s y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ y in Set.Ioc (0 : ℝ) 1, fQ y)) := by
  have hm : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (FQ s) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    Eventually.of_forall (fun s =>
      ((continuousOn_FQ s).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  have hb : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖FQ s y‖ ≤ KF0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact FQ_bound_Ioc hC hy hs.1.le hs.2.le
  have hK : Integrable (fun _ : ℝ => KF0) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hl : ∀ᵐ y ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      Tendsto (fun s : ℝ => FQ s y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fQ y)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun y _ => tendsto_FQ y)
  have hD := tendsto_integral_filter_of_dominated_convergence (F := FQ) (f := fQ)
    (fun _ : ℝ => KF0) hm hb hK hl
  exact hD

theorem tendsto_intQ_Ioi1 :
    Tendsto (fun s : ℝ => ∫ y in Set.Ioi (1 : ℝ), FQ s y)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ y in Set.Ioi (1 : ℝ), fQ y)) := by
  have hm : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (FQ s) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Eventually.of_forall (fun s =>
      ((continuousOn_FQ s).mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi)
  have hb : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ y ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ‖FQ s y‖ ≤ GQ y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact FQ_bound_Ioi (Set.mem_Ioi.mp hy) hs.1.le hs.2.le
  have hl : ∀ᵐ y ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      Tendsto (fun s : ℝ => FQ s y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (fQ y)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun y _ => tendsto_FQ y)
  have hD := tendsto_integral_filter_of_dominated_convergence (F := FQ) (f := fQ) GQ hm hb
    integrableOn_GQ hl
  exact hD

/-! ## Assembling the limit -/

/-- `ct(y) e^{-πs/(6y)}` is integrable on `(0, ∞)` for `s > 0` (three Gamma integrands). -/
theorem integrableOn_ctQ_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => ctQ y * Real.exp (-(π * s / (6 * y)))) (Set.Ioi 0) := by
  have ha : 0 < π * s / 6 := div_pos (mul_pos Real.pi_pos hs) (by norm_num)
  have i6 := integrableOn_exp_div_pow ha 6
  have i3 := integrableOn_exp_div_pow ha 3
  have i0 := integrableOn_exp_div_pow ha 0
  have hsum : IntegrableOn (fun y : ℝ => 2 / 2187 * (Real.exp (-(π * s / 6 / y)) / y ^ (6 + 2))
      + 4 * C0 / 81 * (Real.exp (-(π * s / 6 / y)) / y ^ (3 + 2))
      + 2 * C0 ^ 2 / 3 * (Real.exp (-(π * s / 6 / y)) / y ^ (0 + 2))) (Set.Ioi 0) :=
    Integrable.add (Integrable.add (Integrable.const_mul i6 _) (Integrable.const_mul i3 _))
      (Integrable.const_mul i0 _)
  refine IntegrableOn.congr_fun hsum (fun y _ => ?_) measurableSet_Ioi
  show 2 / 2187 * (Real.exp (-(π * s / 6 / y)) / y ^ (6 + 2))
      + 4 * C0 / 81 * (Real.exp (-(π * s / 6 / y)) / y ^ (3 + 2))
      + 2 * C0 ^ 2 / 3 * (Real.exp (-(π * s / 6 / y)) / y ^ (0 + 2))
    = ctQ y * Real.exp (-(π * s / (6 * y)))
  have e : π * s / (6 * y) = π * s / 6 / y := by rw [div_div]
  rw [e]
  unfold ctQ
  ring

/-- `Y(s) - (256/π⁷) poleQ(s) = ∫₀¹ FQ(s, ·) + ∫₁^∞ FQ(s, ·)` for `0 < s ≤ 1`. -/
theorem YS_sub_poleQ (hC : RungC0) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    YS s - 256 / π ^ 7 * poleQ s
      = (∫ y in Set.Ioc (0 : ℝ) 1, FQ s y) + ∫ y in Set.Ioi (1 : ℝ), FQ s y := by
  have hP := integrableOn_ctQ_exp hs0
  have hFc := integrableOn_FQ_Ioc hC hs0.le hs1
  have hFi := integrableOn_FQ_Ioi hs0.le hs1
  have hF : IntegrableOn (FQ s) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hFc.union hFi
  have hJ : IntegrableOn (fun y : ℝ => Pax y * A0 y ^ 2 * xm y ^ (-s)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.add hF hP) (fun y _ => ?_) measurableSet_Ioi
    show FQ s y + ctQ y * Real.exp (-(π * s / (6 * y))) = Pax y * A0 y ^ 2 * xm y ^ (-s)
    unfold FQ
    ring
  have hsub := integral_sub hJ hP
  have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hFc hFi
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
  rw [← pole_ctQ hs0]
  unfold YS
  rw [← hsub]
  exact hu

theorem fQ_split (hC : RungC0) :
    ∫ y in Set.Ioi (0 : ℝ), fQ y
      = (∫ y in Set.Ioc (0 : ℝ) 1, fQ y) + ∫ y in Set.Ioi (1 : ℝ), fQ y := by
  have hu := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_fQ_Ioc hC) integrableOn_fQ_Ioi
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hu
  exact hu

/-- **`LimQQ` from Ramanujan's `ζ(3)` at level six.** -/
theorem limQQ_of_C0 (hC : RungC0) : LimQQ := by
  unfold LimQQ
  have h := (tendsto_intQ_Ioc hC).add tendsto_intQ_Ioi1
  have e : ∫ y in Set.Ioi (0 : ℝ), (Pax y * A0 y ^ 2 - ctQ y) = ∫ y in Set.Ioi (0 : ℝ), fQ y := rfl
  rw [e, fQ_split hC]
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  exact (YS_sub_poleQ hC hs.1 hs.2.le).symm

/-- The modular side of Lemma QQ from `RungC0`. -/
theorem rungQQb_of_C0 (hC : RungC0) : RungQQb := rungQQb_of_lim (limQQ_of_C0 hC)

/-- **Conjecture 6 from `RungR2`, the Bessel side of Lemma QQ, `RungC0` and the Gram rung.** -/
theorem c6_of_R2_QQa_C0_Gram (h2 : RungR2) (ha : RungQQa) (hC : RungC0) (hG : RungGram) :
    Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_QQa_LimQQ_Gram h2 ha (limQQ_of_C0 hC) hG

end Tower.C6
