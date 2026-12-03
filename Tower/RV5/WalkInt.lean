import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselJ
import Tower.RV5.Defs

/-!
# Five steps: the declarations of `Tower/RV6/BesselJ.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (abs_besselJ0_le_one besselJ0 besselJ0_sq_le besselJE continuous_besselJ0
  one_sub_besselJ0_le)

theorem pow_five_bound {a : ℝ} (ha : |a| ≤ 1) : 0 ≤ 1 - a ^ 5 ∧ 1 - a ^ 5 ≤ 5 * (1 - a) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hk : ∀ k : ℕ, a ^ k ≤ 1 := by
    intro k
    have h1 : a ^ k ≤ |a ^ k| := le_abs_self _
    have h2 : |a ^ k| = |a| ^ k := abs_pow a k
    have h3 : |a| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
    linarith
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  rw [pow_one] at h1
  have hS : 1 + a + a ^ 2 + a ^ 3 + a ^ 4 ≤ 5 := by linarith
  have hS0 : 0 ≤ 1 + a + a ^ 2 + a ^ 3 + a ^ 4 := by
    have e : 1 + a + a ^ 2 + a ^ 3 + a ^ 4 = (1 + a) * (1 + a ^ 2) + a ^ 4 := by ring
    have ha1 : 0 ≤ 1 + a := by linarith
    have ha2 : 0 ≤ 1 + a ^ 2 := by positivity
    have ha4 : 0 ≤ a ^ 4 := by positivity
    rw [e]
    exact add_nonneg (mul_nonneg ha1 ha2) ha4
  have h1a : 0 ≤ 1 - a := by linarith
  have e : 1 - a ^ 5 = (1 - a) * (1 + a + a ^ 2 + a ^ 3 + a ^ 4) := by ring
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_nonneg h1a hS0
  · rw [e, mul_comm 5 (1 - a)]
    exact mul_le_mul_of_nonneg_left hS h1a

/-- `|J₀(t)⁵| ≤ 1` for `t ≥ 0`. -/
theorem abs_besselJ0_pow_five_le_one {t : ℝ} (ht : 0 ≤ t) : |besselJ0 t ^ 5| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_besselJ0_le_one ht)

/-- `|J₀(t)⁵| ≤ J₀(t)²` for `t ≥ 0`: the odd power is handled through its absolute value. -/
theorem abs_besselJ0_pow_five_le_sq {t : ℝ} (ht : 0 ≤ t) :
    |besselJ0 t ^ 5| ≤ besselJ0 t * besselJ0 t := by
  have hJ := abs_besselJ0_le_one ht
  have h0 := abs_nonneg (besselJ0 t)
  have e : |besselJ0 t ^ 5| = |besselJ0 t| ^ 2 * |besselJ0 t| ^ 3 := by
    rw [abs_pow]
    ring
  have h3 : |besselJ0 t| ^ 3 ≤ 1 := pow_le_one₀ h0 hJ
  have h2 : |besselJ0 t| ^ 2 = besselJ0 t * besselJ0 t := by
    rw [sq_abs]
    ring
  have hsq : 0 ≤ besselJ0 t * besselJ0 t := mul_self_nonneg _
  rw [e, h2]
  calc besselJ0 t * besselJ0 t * |besselJ0 t| ^ 3
      ≤ besselJ0 t * besselJ0 t * 1 := mul_le_mul_of_nonneg_left h3 hsq
    _ = besselJ0 t * besselJ0 t := mul_one _

/-- On `(0, 1]` the integrand is bounded by `6`. -/
theorem walk_integrand_abs_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |(Real.exp (-t) - besselJ0 t ^ 5) / t| ≤ 6 := by
  have hJ := abs_besselJ0_le_one ht0.le
  obtain ⟨hp0, hp1⟩ := pow_five_bound hJ
  have h1J := one_sub_besselJ0_le ht0.le
  have he1 : Real.exp (-t) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (by linarith : -t ≤ 0)
    rw [Real.exp_zero] at h
    exact h
  have he2 : -t + 1 ≤ Real.exp (-t) := Real.add_one_le_exp (-t)
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le]
  constructor
  · linarith
  · linarith

/-- On `[1, ∞)` the integrand is bounded by `e^{-t} + 2 E(1)/(1 + t²)`. -/
theorem walk_integrand_abs_le_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    |(Real.exp (-t) - besselJ0 t ^ 5) / t|
      ≤ Real.exp (-t) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsq := besselJ0_sq_le ht
  have hsq' : besselJ0 t * besselJ0 t * t ≤ besselJE 1 := (le_div_iff₀ ht0).mp hsq
  have hA2n : 0 ≤ besselJ0 t * besselJ0 t := mul_self_nonneg _
  obtain ⟨h5l, h5u⟩ := abs_le.mp (abs_besselJ0_pow_five_le_sq ht0.le)
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hw : 0 < (1 + t ^ 2)⁻¹ := inv_pos.mpr hpos
  have htt : 1 * 1 ≤ t * t := mul_le_mul ht ht zero_le_one ht0.le
  have ht2 : 0 ≤ t ^ 2 - 1 := by
    rw [pow_two]
    linarith
  have e1 : (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have e2 : (1 + t ^ 2)⁻¹ * (t ^ 2 - 1)
      = 2 * (1 + t ^ 2)⁻¹ * t ^ 2 - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
  have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (t ^ 2 - 1) := mul_nonneg hw.le ht2
  have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ * t ^ 2 := by linarith
  have hi : Real.exp (-t) ≤ Real.exp (-t) * t :=
    le_mul_of_one_le_right (Real.exp_pos _).le ht
  have hii : besselJ0 t * besselJ0 t ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by
    calc besselJ0 t * besselJ0 t
        ≤ besselJ0 t * besselJ0 t * (2 * (1 + t ^ 2)⁻¹ * t ^ 2) :=
          le_mul_of_one_le_right hA2n h2w
      _ = besselJ0 t * besselJ0 t * t * (2 * (1 + t ^ 2)⁻¹ * t) := by ring
      _ ≤ besselJE 1 * (2 * (1 + t ^ 2)⁻¹ * t) :=
          mul_le_mul_of_nonneg_right hsq'
            (mul_nonneg (mul_nonneg zero_le_two hw.le) ht0.le)
      _ = 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
  have e : (Real.exp (-t) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹) * t
      = Real.exp (-t) * t + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
  have hexp := Real.exp_pos (-t)
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le, e]
  constructor
  · linarith
  · linarith

theorem measurable_walk_integrand :
    Measurable fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t := by
  have h1 : Continuous fun t : ℝ => Real.exp (-t) - besselJ0 t ^ 5 :=
    (Real.continuous_exp.comp continuous_neg).sub (continuous_besselJ0.pow 5)
  exact h1.measurable.div measurable_id

/-- **The walk side exists.** `t ↦ (e^{-t} - J₀(t)⁵)/t` is integrable on `(0, ∞)`. -/
theorem integrableOn_walk_integrand :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t) (Set.Ioi (0 : ℝ)) := by
  have hm := measurable_walk_integrand
  have h01 : IntegrableOn (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)
      (Set.Ioc (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 6
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_))
    rw [Real.norm_eq_abs]
    exact walk_integrand_abs_le ht.1 ht.2
  have h1 : IntegrableOn (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)
      (Set.Ioi (1 : ℝ)) := by
    have hb1 : Integrable (fun t : ℝ => Real.exp (-t)) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_exp_neg_Ioi 1
    have hb0 : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Set.Ioi (1 : ℝ)) :=
      integrable_inv_one_add_sq.integrableOn
    have hb2 : Integrable (fun t : ℝ => 2 * besselJE 1 * (1 + t ^ 2)⁻¹)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Integrable.const_mul hb0 (2 * besselJE 1)
    have hb : Integrable (fun t : ℝ => Real.exp (-t) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹)
        (volume.restrict (Set.Ioi (1 : ℝ))) := hb1.add hb2
    show Integrable (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)
      (volume.restrict (Set.Ioi (1 : ℝ)))
    refine Integrable.mono' hb hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have ht1 : (1 : ℝ) < t := ht
    rw [Real.norm_eq_abs]
    exact walk_integrand_abs_le_of_one_le ht1.le
  have hu := h01.union h1
  rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hu
  exact hu

end Tower.RV5
