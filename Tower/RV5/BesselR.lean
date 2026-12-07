import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV5.Defs

/-!
# Five steps: the declarations of `Tower/RV6/BesselR.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (Bser R62_integrand_le R62_integrand_le_of_le_one besselI0 besselI0_pos besselI1
  besselI1_nonneg besselI1_pos besselK0 besselK0_nonneg besselK0_pos continuousOn_besselK0
  continuous_besselI0 continuous_besselI1 one_le_besselI0)

/-- `I₀ I₁ K₀⁵ ≤ I₀² I₁ K₀⁵` on `(0, ∞)`, because `I₀ ≥ 1`. -/
theorem R51_integrand_le_six {t : ℝ} (ht : 0 < t) :
    besselI0 t * besselI1 t * besselK0 t ^ 5 ≤ besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 5 := by
  have h1 := one_le_besselI0 t
  have hI1 := besselI1_nonneg ht.le
  have hK5 : 0 ≤ besselK0 t ^ 5 := pow_nonneg (besselK0_nonneg t) 5
  have h2 : besselI0 t ≤ besselI0 t ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hI1) hK5

/-- For `t ≥ 1`: `I₀(t) I₁(t) K₀(t)⁵ ≤ κ⁴ e^{-2t}`, `κ = e K₀(1)`. -/
theorem R51_integrand_le {t : ℝ} (ht : 1 ≤ t) :
    besselI0 t * besselI1 t * besselK0 t ^ 5
      ≤ (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-(2 * t)) :=
  le_trans (R51_integrand_le_six (lt_of_lt_of_le one_pos ht)) (R62_integrand_le ht)

/-- For `0 < t ≤ 1`: `I₀(t) I₁(t) K₀(t)⁵ ≤ 9375 e² B(1)`. -/
theorem R51_integrand_le_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    besselI0 t * besselI1 t * besselK0 t ^ 5 ≤ Real.exp 1 ^ 2 * Bser 1 * 9375 :=
  le_trans (R51_integrand_le_six ht0) (R62_integrand_le_of_le_one ht0 ht1)

theorem R51_integrand_pos {t : ℝ} (ht : 0 < t) :
    0 < besselI0 t * besselI1 t * besselK0 t ^ 5 :=
  mul_pos (mul_pos (besselI0_pos t) (besselI1_pos ht)) (pow_pos (besselK0_pos ht) 5)

theorem continuousOn_R51_integrand :
    ContinuousOn (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
      (Set.Ioi (0 : ℝ)) :=
  ((continuous_besselI0.mul continuous_besselI1).continuousOn).mul
    (continuousOn_besselK0.pow 5)

/-- The integrand of `R₅,₁` is integrable on `(0, ∞)`. -/
theorem integrableOn_R51_integrand :
    IntegrableOn (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
      (Set.Ioi (0 : ℝ)) := by
  have hcont := continuousOn_R51_integrand
  have h01 : IntegrableOn (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
      (Set.Ioc (0 : ℝ) 1) := by
    have hm : AEStronglyMeasurable
        (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm (Real.exp 1 ^ 2 * Bser 1 * 9375)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (R51_integrand_pos ht.1).le]
    exact R51_integrand_le_of_le_one ht.1 ht.2
  have h1 : IntegrableOn (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
      (Set.Ioi (1 : ℝ)) := by
    have hm : AEStronglyMeasurable
        (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hcont.mono (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))).aestronglyMeasurable
        measurableSet_Ioi
    have hb : Integrable (fun t : ℝ => (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-t))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Integrable.const_mul (integrableOn_exp_neg_Ioi 1) ((Real.exp 1 * besselK0 1) ^ 4)
    show Integrable (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
      (volume.restrict (Set.Ioi (1 : ℝ)))
    refine Integrable.mono' hb hm
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h := R51_integrand_le ht1.le
    have hexp : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hC : 0 ≤ (Real.exp 1 * besselK0 1) ^ 4 :=
      pow_nonneg (mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)) 4
    rw [Real.norm_eq_abs, abs_of_nonneg (R51_integrand_pos ht0).le]
    exact le_trans h (mul_le_mul_of_nonneg_left hexp hC)
  have hu := h01.union h1
  rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hu
  exact hu

theorem R51_integral_pos :
    0 < ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5 :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => (R51_integrand_pos (show (0 : ℝ) < t from ht)).le)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    exact Function.mem_support.mpr (R51_integrand_pos ht').ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn integrableOn_R51_integrand,
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **`R₅,₁ > 0`.** -/
theorem R51_pos : 0 < R51 := by
  unfold R51
  exact mul_pos (by norm_num) R51_integral_pos

end Tower.RV5
