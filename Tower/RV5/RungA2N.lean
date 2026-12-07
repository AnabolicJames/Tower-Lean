import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselJ
import Tower.RV6.KZero
import Tower.RV6.LadderA2
import Tower.RV6.MellinU
import Tower.RV6.RungA2P
import Tower.RV6.RungA2M
import Tower.RV6.RungA2N
import Tower.RV5.Defs
import Tower.RV5.WalkInt
import Tower.RV5.LadderA2
import Tower.RV5.MellinU
import Tower.RV5.RungA2P
import Tower.RV5.RungA2M

/-!
# Five steps: the declarations of `Tower/RV6/RungA2N.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (abs_besselJ0_le_one besselJ0 besselJE besselJE_one_nonneg eulerW expE
  exp_le_one_of_nonpos exp_mul_exp_of_add_eq integrableOn_one_sub_exp_neg_exp_Iic integrable_expE
  integral_one_sub_exp_neg_exp_Iic one_sub_besselJ0_le psiE)

/-- `|J₀(e^u)⁵ - 1| ≤ 5 e^u`. -/
theorem abs_besselJ0_pow_five_sub_one_le (u : ℝ) :
    |besselJ0 (Real.exp u) ^ 5 - 1| ≤ 5 * Real.exp u := by
  have ht : 0 ≤ Real.exp u := (Real.exp_pos u).le
  have ha : |besselJ0 (Real.exp u)| ≤ 1 := abs_besselJ0_le_one ht
  have hb : 0 ≤ 1 - besselJ0 (Real.exp u) ^ 5 ∧ 1 - besselJ0 (Real.exp u) ^ 5 ≤ 5 * (1 - besselJ0 (Real.exp u)) := pow_five_bound ha
  have hc : 1 - besselJ0 (Real.exp u) ≤ Real.exp u := one_sub_besselJ0_le ht
  have h1 : 0 ≤ 1 - besselJ0 (Real.exp u) ^ 5 := hb.1
  have h2 : 1 - besselJ0 (Real.exp u) ^ 5 ≤ 5 * (1 - besselJ0 (Real.exp u)) := hb.2
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- `u ↦ J₀(e^u)⁵ - 1` is integrable on `u ≤ 0`. -/
theorem integrableOn_besselJ0_pow_five_sub_one_Iic :
    Integrable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 - 1) (volume.restrict (Set.Iic (0 : ℝ))) := by
  have hb0 : Integrable (fun u : ℝ => Real.exp u) (volume.restrict (Set.Iic (0 : ℝ))) :=
    integrableOn_exp_Iic 0
  have hb : Integrable (fun u : ℝ => 5 * Real.exp u) (volume.restrict (Set.Iic (0 : ℝ))) :=
    Integrable.const_mul hb0 5
  have hc : Continuous (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 - 1) :=
    continuous_besselJ0_pow_five_exp.sub continuous_const
  refine Integrable.mono' hb hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
  show ‖besselJ0 (Real.exp u) ^ 5 - 1‖ ≤ 5 * Real.exp u
  rw [Real.norm_eq_abs]
  exact abs_besselJ0_pow_five_sub_one_le u

/-- `u ↦ J₀(e^u)⁵` is integrable on `u > 0`. -/
theorem integrableOn_besselJ0_pow_five_Ioi :
    Integrable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hb0 : Integrable (fun u : ℝ => Real.exp (-2 * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 2)
  have hb : Integrable (fun u : ℝ => besselJE 1 ^ 2 * Real.exp (-2 * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) := Integrable.const_mul hb0 (besselJE 1 ^ 2)
  refine Integrable.mono' hb continuous_besselJ0_pow_five_exp.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  have hu0 : (0 : ℝ) < u := hu
  show ‖besselJ0 (Real.exp u) ^ 5‖ ≤ besselJE 1 ^ 2 * Real.exp (-2 * u)
  rw [Real.norm_eq_abs]
  exact besselJ0_pow_five_exp_abs_le_large hu0

/-- For `0 < s < 2`:
`N(s) - 1/s = ∫_{u ≤ 0} (j(u) - 1) e^{su} du + ∫_{u > 0} j(u) e^{su} du`. -/
theorem mellN_sub_inv_eq {s : ℝ} (hs0 : 0 < s) (hs3 : s < 2) :
    mellN s - 1 / s
      = (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
        + ∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) := by
  have hint : Integrable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) :=
    integrable_besselJ0_pow_five_exp hs0 hs3
  have hN : mellN s = ∫ u : ℝ, besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) := rfl
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
        + (∫ u in (Set.Ioi (0 : ℝ))ᶜ, besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
      = ∫ u : ℝ, besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) :=
    integral_add_compl measurableSet_Ioi hint
  rw [Set.compl_Ioi] at hsplit
  have hE : (∫ u in Set.Iic (0 : ℝ), Real.exp (s * u)) = Real.exp (s * 0) / s :=
    integral_exp_mul_Iic hs0 0
  have hE1 : (∫ u in Set.Iic (0 : ℝ), Real.exp (s * u)) = 1 / s := by
    rw [hE, mul_zero s, Real.exp_zero]
  have hiE : IntegrableOn (fun u : ℝ => Real.exp (s * u)) (Set.Iic (0 : ℝ)) :=
    integrableOn_exp_mul_Iic hs0 0
  have hiJ : IntegrableOn (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) (Set.Iic (0 : ℝ)) :=
    hint.integrableOn
  have hsub : (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) - Real.exp (s * u)))
      = (∫ u in Set.Iic (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) - ∫ u in Set.Iic (0 : ℝ), Real.exp (s * u) :=
    integral_sub hiJ hiE
  have hfun : (fun u : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
      = fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) - Real.exp (s * u) := by
    funext u
    show (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u) = besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u) - Real.exp (s * u)
    ring
  have hlow : (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
      = (∫ u in Set.Iic (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) - 1 / s := by
    rw [hfun, hsub, hE1]
  rw [hN, hlow]
  linear_combination (-1 : ℝ) * hsplit

/-- `∫_{u ≤ 0} (j(u) - 1) e^{su} du → ∫_{u ≤ 0} (j(u) - 1) du` as `s → 0+`. -/
theorem tendsto_integral_Iic_besselJ0 :
    Filter.Tendsto (fun s : ℝ => ∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1))) := by
  have hb0 : Integrable (fun u : ℝ => Real.exp u) (volume.restrict (Set.Iic (0 : ℝ))) :=
    integrableOn_exp_Iic 0
  have hbi : Integrable (fun u : ℝ => 5 * Real.exp u) (volume.restrict (Set.Iic (0 : ℝ))) :=
    Integrable.const_mul hb0 5
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hmeas : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (fun u : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
        (volume.restrict (Set.Iic (0 : ℝ))) := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hc : Continuous (fun u : ℝ => Real.exp (s * u)) := by fun_prop
    have hc1 : Continuous (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 - 1) :=
      continuous_besselJ0_pow_five_exp.sub continuous_const
    exact (hc1.mul hc).aestronglyMeasurable
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂(volume.restrict (Set.Iic (0 : ℝ))),
      ‖(besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u)‖ ≤ 5 * Real.exp u := by
    filter_upwards [hmem] with s hs
    refine ae_restrict_of_forall_mem measurableSet_Iic (fun u hu => ?_)
    show ‖(besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u)‖ ≤ 5 * Real.exp u
    have hu0 : u ≤ 0 := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (s * u))]
    have h1 : |besselJ0 (Real.exp u) ^ 5 - 1| ≤ 5 * Real.exp u := abs_besselJ0_pow_five_sub_one_le u
    have h2 : Real.exp (s * u) ≤ 1 :=
      exp_le_one_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs.1.le hu0)
    have h6 : (0 : ℝ) ≤ 5 * Real.exp u := mul_nonneg (by norm_num) (Real.exp_pos u).le
    have h3 : |besselJ0 (Real.exp u) ^ 5 - 1| * Real.exp (s * u) ≤ 5 * Real.exp u * 1 :=
      mul_le_mul h1 h2 (Real.exp_pos (s * u)).le h6
    rw [mul_one (5 * Real.exp u)] at h3
    exact h3
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Iic (0 : ℝ))), Filter.Tendsto
      (fun s : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (besselJ0 (Real.exp u) ^ 5 - 1)) := by
    refine Filter.Eventually.of_forall (fun u => ?_)
    have hc : Continuous (fun s : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u)) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u)) (nhds 0)
        (nhds ((besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (0 * u))) := hc.tendsto 0
    have e : (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (0 * u) = besselJ0 (Real.exp u) ^ 5 - 1 := by
      rw [zero_mul u, Real.exp_zero, mul_one (besselJ0 (Real.exp u) ^ 5 - 1)]
    rw [e] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hD := tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => 5 * Real.exp u)
    hmeas hbound hbi hlim
  exact hD

/-- `∫_{u > 0} j(u) e^{su} du → ∫_{u > 0} j(u) du` as `s → 0+`. -/
theorem tendsto_integral_Ioi_besselJ0 :
    Filter.Tendsto (fun s : ℝ => ∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5)) := by
  have hb0 : Integrable (fun u : ℝ => Real.exp (-1 * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1)
  have hbi : Integrable (fun u : ℝ => besselJE 1 ^ 2 * Real.exp (-1 * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) := Integrable.const_mul hb0 (besselJE 1 ^ 2)
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hmeas : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hc : Continuous (fun u : ℝ => Real.exp (s * u)) := by fun_prop
    exact (continuous_besselJ0_pow_five_exp.mul hc).aestronglyMeasurable
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)‖ ≤ besselJE 1 ^ 2 * Real.exp (-1 * u) := by
    filter_upwards [hmem] with s hs
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    show ‖besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)‖ ≤ besselJE 1 ^ 2 * Real.exp (-1 * u)
    have hu0 : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (s * u))]
    have h1 : |besselJ0 (Real.exp u) ^ 5| ≤ besselJE 1 ^ 2 * Real.exp (-2 * u) :=
      besselJ0_pow_five_exp_abs_le_large hu0
    have hsu : s * u ≤ u := by
      have h := mul_nonneg (sub_nonneg.mpr hs.2.le) hu0.le
      linarith
    have h2 : Real.exp (s * u) ≤ Real.exp u := Real.exp_le_exp.mpr hsu
    have hE3 : 0 ≤ besselJE 1 ^ 2 * Real.exp (-2 * u) :=
      mul_nonneg (pow_nonneg besselJE_one_nonneg 2) (Real.exp_pos (-2 * u)).le
    have h3 : |besselJ0 (Real.exp u) ^ 5| * Real.exp (s * u) ≤ besselJE 1 ^ 2 * Real.exp (-2 * u) * Real.exp u :=
      mul_le_mul h1 h2 (Real.exp_pos (s * u)).le hE3
    have e1 : Real.exp (-2 * u) * Real.exp u = Real.exp (-1 * u) :=
      exp_mul_exp_of_add_eq (by ring)
    have e : besselJE 1 ^ 2 * Real.exp (-2 * u) * Real.exp u
        = besselJE 1 ^ 2 * Real.exp (-1 * u) := by
      rw [mul_assoc (besselJE 1 ^ 2) (Real.exp (-2 * u)) (Real.exp u), e1]
    rw [e] at h3
    exact h3
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Ioi (0 : ℝ))), Filter.Tendsto
      (fun s : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (besselJ0 (Real.exp u) ^ 5)) := by
    refine Filter.Eventually.of_forall (fun u => ?_)
    have hc : Continuous (fun s : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) := by fun_prop
    have ht : Filter.Tendsto (fun s : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u)) (nhds 0)
        (nhds (besselJ0 (Real.exp u) ^ 5 * Real.exp (0 * u))) := hc.tendsto 0
    have e : besselJ0 (Real.exp u) ^ 5 * Real.exp (0 * u) = besselJ0 (Real.exp u) ^ 5 := by
      rw [zero_mul u, Real.exp_zero, mul_one (besselJ0 (Real.exp u) ^ 5)]
    rw [e] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => besselJE 1 ^ 2 * Real.exp (-1 * u)) hmeas hbound hbi hlim
  exact hD

/-- `exp(-e^u) - J₀(e^u)⁵ = e^u · g(e^u)` with `g(t) = (e^{-t} - J₀(t)⁵)/t`. -/
theorem walk_exp_fun_eq :
    (fun u : ℝ => Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5)
      = fun u : ℝ => Real.exp u • ((Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) / Real.exp u) := by
  funext u
  show Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5 = Real.exp u • ((Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) / Real.exp u)
  rw [smul_eq_mul, mul_div_cancel₀ _ (Real.exp_pos u).ne']

/-- `u ↦ exp(-e^u) - J₀(e^u)⁵` is integrable on `ℝ`. -/
theorem integrable_walk_exp : Integrable (fun u : ℝ => Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) := by
  have hi : Integrable (fun u : ℝ => Real.exp u • ((Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) / Real.exp u)) :=
    (integrable_comp_exp (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)).mpr integrableOn_walk_integrand
  rw [walk_exp_fun_eq]
  exact hi

/-- `∫_ℝ (exp(-e^u) - J₀(e^u)⁵) du = ∫₀^∞ (e^{-t} - J₀(t)⁵) dt/t`. -/
theorem integral_walk_exp :
    (∫ u : ℝ, (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5)) = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t := by
  have hval : (∫ u : ℝ, Real.exp u • ((Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) / Real.exp u))
      = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t :=
    integral_comp_exp (fun t : ℝ => (Real.exp (-t) - besselJ0 t ^ 5) / t)
  rw [walk_exp_fun_eq, hval]

/-- `∫_{u ≤ 0} (j(u) - 1) du + ∫_{u > 0} j(u) du = eulerW - (walkSide - log 2)`. -/
theorem walk_AB_eq :
    (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1)) + (∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5)
      = eulerW - (walkSide - Real.log 2) := by
  -- the definitions
  have hW : walkSide = Real.log 2 + ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t := rfl
  have hEW : eulerW = expE 1 - ∫ w in (0 : ℝ)..1, psiE w := rfl
  -- the whole line, and its two halves
  have hcomp : (∫ u : ℝ, (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5)) = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t := integral_walk_exp
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5)) + (∫ u in (Set.Ioi (0 : ℝ))ᶜ, (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5))
      = ∫ u : ℝ, (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) :=
    integral_add_compl measurableSet_Ioi integrable_walk_exp
  rw [Set.compl_Ioi] at hsplit
  -- `u > 0`
  have hXfun : (fun u : ℝ => Real.exp (-(1 * Real.exp u))) = fun u : ℝ => Real.exp (-Real.exp u) := by
    funext u
    show Real.exp (-(1 * Real.exp u)) = Real.exp (-Real.exp u)
    rw [one_mul]
  have hX : Integrable (fun u : ℝ => Real.exp (-Real.exp u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    rw [← hXfun]
    exact integrable_expE one_pos
  have hE1 : expE 1 = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.exp u) := by
    show (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 * Real.exp u))) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.exp u)
    rw [hXfun]
  have hU : (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5))
      = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-Real.exp u)) - ∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 :=
    integral_sub hX integrableOn_besselJ0_pow_five_Ioi
  -- `u ≤ 0`
  have hAdd : (∫ u in Set.Iic (0 : ℝ), ((besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u))))
      = (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1)) + ∫ u in Set.Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)) :=
    integral_add integrableOn_besselJ0_pow_five_sub_one_Iic integrableOn_one_sub_exp_neg_exp_Iic
  have hLfun : (fun u : ℝ => Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5) = fun u : ℝ => -((besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u))) := by
    funext u
    show Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5 = -((besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u)))
    ring
  have hneg : (∫ u in Set.Iic (0 : ℝ), -((besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u))))
      = -∫ u in Set.Iic (0 : ℝ), ((besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u))) :=
    integral_neg (fun u : ℝ => (besselJ0 (Real.exp u) ^ 5 - 1) + (1 - Real.exp (-Real.exp u)))
  have hL : (∫ u in Set.Iic (0 : ℝ), (Real.exp (-Real.exp u) - besselJ0 (Real.exp u) ^ 5))
      = -((∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1)) + ∫ u in Set.Iic (0 : ℝ), (1 - Real.exp (-Real.exp u))) := by
    rw [hLfun, hneg, hAdd]
  -- the change of variables `w = e^u` on `u ≤ 0`
  have hPsi : (∫ u in Set.Iic (0 : ℝ), (1 - Real.exp (-Real.exp u))) = ∫ w in (0 : ℝ)..1, psiE w :=
    integral_one_sub_exp_neg_exp_Iic
  linear_combination hW - hEW - hcomp - hsplit - hE1 + hU + hL - hPsi

/-- **Sub-rung A2N.** `N(s) - 1/s → eulerW - (walkSide - log 2)` as `s → 0+`. -/
theorem rungA2N : RungA2N := by
  unfold RungA2N
  have hmem : Set.Ioo (0 : ℝ) 2 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)
  have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun s : ℝ => (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
        + ∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
      (fun s : ℝ => mellN s - 1 / s) := by
    filter_upwards [hmem] with s hs
    exact (mellN_sub_inv_eq hs.1 hs.2).symm
  have hsum : Filter.Tendsto
      (fun s : ℝ => (∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1) * Real.exp (s * u))
        + ∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5 * Real.exp (s * u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((∫ u in Set.Iic (0 : ℝ), (besselJ0 (Real.exp u) ^ 5 - 1)) + (∫ u in Set.Ioi (0 : ℝ), besselJ0 (Real.exp u) ^ 5))) :=
    tendsto_integral_Iic_besselJ0.add tendsto_integral_Ioi_besselJ0
  rw [walk_AB_eq] at hsum
  exact Filter.Tendsto.congr' hev hsum

end Tower.RV5
