import Mathlib
import Tower.C6.QMin
import Tower.RV6.BPH

/-!
# RungQQa, step Q2 closed: `X(s) = j(s) (s T(s) - H(s))`

With `H(s) = ∫_τ ∫_t G(τ) G(t) k_H(s, τ, t)` (`HS`), the kernel form of `X` (`XF_eq_fubini`) splits into the
`min^s` part `s T(s)` (`fubini_minF`) and `H`:

**`XF_eq_sTS_sub_HS`**: `X(s) = j(s) (s T(s) - H(s))` for `0 < s ≤ 1`,

the proof of part 1's `pairS_eq_sB_sub_H` with `G` on both sides.
-/

namespace Tower.C6

open Real MeasureTheory Filter Set Topology
open Tower.RV6 (thF0 thF1 hdom_thF1 abs_thF1_le_log Eb one_le_Eb pdom_far_le Eb_pow_le_rpow jS kerH min_rpow_le
  integrableOn_kerH_mul integral_abs_kerH_le continuous_kerH)

/-- `|G(t)| ≤ C_b t^{-1-b}` on `(0, ∞)` for `0 < b ≤ 2`. -/
theorem abs_gF_le_rpow {b : ℝ} (hb0 : 0 < b) (hb2 : b ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → |gF t| ≤ C * t ^ (-(1 + b)) := by
  obtain ⟨C1, hC1⟩ := abs_thF1_le_log
  obtain ⟨C2, hC2, hC2b⟩ := Eb_pow_le_rpow 3 hb0
  obtain ⟨C3, hC3, hfar⟩ := pdom_far_le (pdom_of_hdom hdom_thF1)
  refine ⟨|C1| * C2 + C3, by positivity, fun t ht => ?_⟩
  have e : t ^ (-(1 + b)) = t ^ (-b) / t := by
    rw [show -(1 + b) = -b + -1 by ring, Real.rpow_add ht, Real.rpow_neg_one, div_eq_mul_inv]
  have hq : 0 < t ^ (-b) := Real.rpow_pos_of_pos ht _
  show |-thF1 t / t| ≤ (|C1| * C2 + C3) * t ^ (-(1 + b))
  rw [abs_div, abs_neg, abs_of_pos ht, e, mul_div_assoc', div_le_div_iff_of_pos_right ht]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hE1 := one_le_Eb ht ht1
    have a1 : |thF1 t| ≤ |C1| * Eb t ^ 3 :=
      (hC1 t ht ht1).trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (pow_nonneg (by linarith) 3))
    have a2 := hC2b t ht ht1
    have hC : 0 ≤ C3 * t ^ (-b) := mul_nonneg hC3 hq.le
    calc |thF1 t| ≤ |C1| * Eb t ^ 3 := a1
      _ ≤ |C1| * (C2 * t ^ (-b)) := mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
      _ ≤ (|C1| * C2 + C3) * t ^ (-b) := by nlinarith
  · have h1 := hfar t ht1
    have hm : t ^ (-(2 : ℝ)) ≤ t ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hC : 0 ≤ |C1| * C2 * t ^ (-b) := mul_nonneg (mul_nonneg (abs_nonneg _) hC2) hq.le
    calc |thF1 t| ≤ C3 * t ^ (-(2 : ℝ)) := h1
      _ ≤ C3 * t ^ (-b) := mul_le_mul_of_nonneg_left hm hC3
      _ ≤ (|C1| * C2 + C3) * t ^ (-b) := by nlinarith

/-- `H(s) = ∫_τ ∫_t G(τ) G(t) k_H(s, τ, t)`. -/
noncomputable def HS (s : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), gF τ * gF t * kerH s τ t

theorem integrableOn_gF_gamF {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    IntegrableOn (fun τ : ℝ => gF τ * gamF s τ) (Ioi 0) := by
  obtain ⟨M, hM, hMb⟩ := abs_gamF_le_rpow hs0 hs2
  refine Integrable.mono' ((integrableOn_gF_rpow hs0).const_mul M)
    ((continuousOn_gF.mul (continuousOn_gamF hs0 hs2)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
  have hτ0 : (0 : ℝ) < τ := hτ
  rw [Real.norm_eq_abs, abs_mul]
  calc |gF τ| * |gamF s τ| ≤ |gF τ| * (M * τ ^ (s / 2)) :=
        mul_le_mul_of_nonneg_left (hMb τ hτ0) (abs_nonneg _)
    _ = M * (|gF τ| * τ ^ (s / 2)) := by ring

theorem integrableOn_gF_min {s τ : ℝ} (hs0 : 0 < s) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => gF t * min τ t ^ s) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ => gF t * min τ t ^ s) (Ioi 0) :=
    continuousOn_gF.mul
      (((continuous_const : Continuous fun _ : ℝ => τ).min continuous_id).rpow_const
        (fun _ => Or.inr hs0.le)).continuousOn
  refine Integrable.mono' ((integrableOn_gF_rpow hs0).const_mul (τ ^ (s / 2)))
    (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
  have ht0 : (0 : ℝ) < t := ht
  have hm0 : 0 ≤ min τ t ^ s := Real.rpow_nonneg (le_min hτ.le ht0.le) s
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0]
  calc |gF t| * min τ t ^ s ≤ |gF t| * (τ ^ (s / 2) * t ^ (s / 2)) :=
        mul_le_mul_of_nonneg_left (min_rpow_le hs0 hτ.le ht0.le) (abs_nonneg _)
    _ = τ ^ (s / 2) * (|gF t| * t ^ (s / 2)) := by ring

/-- **`X(s) = j(s) (s T(s) - H(s))`** for `0 < s ≤ 1`. -/
theorem XF_eq_sTS_sub_HS {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    XF s = jS s * (s * TS s - HS s) := by
  have hs2 : s < 2 := by linarith
  obtain ⟨C, hC0, hC⟩ := abs_gF_le_rpow (b := s / 2) (by linarith) (by linarith)
  have hC' : ∀ t : ℝ, 0 < t → |gF t| ≤ C * t ^ (-(1 + s / 2)) := hC
  have hp1 : s - 1 < 1 + s / 2 := by linarith
  have hp3 : 1 + s / 2 < 3 := by linarith
  have hexp : 1 + s - (1 + s / 2) = s / 2 := by ring
  -- the inner integral of `G k_H`
  have iK : ∀ τ : ℝ, 0 < τ → IntegrableOn (fun t : ℝ => gF t * kerH s τ t) (Ioi 0) :=
    fun τ hτ => integrableOn_kerH_mul hs0.le hs2.le hτ hp1 hp3 continuousOn_gF hC0 hC'
  have h1 : 0 < 3 - (1 + s / 2) := by linarith
  have h2 : 0 < 1 + s / 2 + 1 - s := by linarith
  obtain ⟨K, hK0, bK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ →
      |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t| ≤ K * τ ^ (s / 2) := by
    refine ⟨s ^ 2 / 2 * C * (1 / (3 - (1 + s / 2)) + 1 / (1 + s / 2 + 1 - s)),
      mul_nonneg (mul_nonneg (by positivity) hC0)
        (add_nonneg (one_div_nonneg.2 h1.le) (one_div_nonneg.2 h2.le)), fun τ hτ => ?_⟩
    have h := integral_abs_kerH_le hs0.le hs2.le hτ hp1 hp3 continuousOn_gF hC0 hC'
    rw [hexp] at h
    exact (abs_integral_le_integral_abs).trans h
  -- measurability of the inner integral
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t)
      ((volume : Measure ℝ).restrict (Ioi 0)) := by
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => gF p.2 * kerH s p.1 p.2)
        (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod ((volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have m2 : MapsTo (fun q : ℝ × ℝ => q.2) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun q hq => hq.2
      exact (continuousOn_gF.comp continuous_snd.continuousOn m2).mul (continuous_kerH hs0.le).continuousOn
    exact hprod.integral_prod_right'
  have iOut : IntegrableOn (fun τ : ℝ => gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t) (Ioi 0) := by
    refine Integrable.mono' ((integrableOn_gF_rpow hs0).const_mul K)
      ((continuousOn_gF.aestronglyMeasurable measurableSet_Ioi).mul hmeas)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun τ hτ => ?_))
    have hτ0 : (0 : ℝ) < τ := hτ
    rw [Real.norm_eq_abs, abs_mul]
    calc |gF τ| * |∫ t in Ioi (0 : ℝ), gF t * kerH s τ t|
        ≤ |gF τ| * (K * τ ^ (s / 2)) := mul_le_mul_of_nonneg_left (bK τ hτ0) (abs_nonneg _)
      _ = K * (|gF τ| * τ ^ (s / 2)) := by ring
  have hHe : HS s = ∫ τ in Ioi (0 : ℝ), gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t := by
    unfold HS
    refine setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
    show ∫ t in Ioi (0 : ℝ), gF τ * gF t * kerH s τ t = gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  have hin : EqOn (fun τ : ℝ => ∫ t in Ioi (0 : ℝ), gF τ * gF t * (min τ t ^ s - kerH s τ t))
      (fun τ : ℝ => s * (gF τ * gamF s τ) - gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t) (Ioi 0) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have e : (fun t : ℝ => gF τ * gF t * (min τ t ^ s - kerH s τ t))
        = fun t : ℝ => gF τ * (gF t * min τ t ^ s) - gF τ * (gF t * kerH s τ t) := by
      funext t
      ring
    show ∫ t in Ioi (0 : ℝ), gF τ * gF t * (min τ t ^ s - kerH s τ t)
      = s * (gF τ * gamF s τ) - gF τ * ∫ t in Ioi (0 : ℝ), gF t * kerH s τ t
    rw [e, integral_sub ((integrableOn_gF_min hs0 hτ0).const_mul _) ((iK τ hτ0).const_mul _),
      integral_const_mul, integral_const_mul, inner_min_integralF hs0 hs1 hτ0]
    ring
  rw [XF_eq_fubini hs0 hs1, setIntegral_congr_fun measurableSet_Ioi hin,
    integral_sub ((integrableOn_gF_gamF hs0 hs2).const_mul s) iOut, integral_const_mul,
    outer_min_integralF hs0 hs1, ← hHe]

end Tower.C6
