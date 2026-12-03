import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.BesselAlgebra
import Tower.RV6.LadderA2
import Tower.RV6.TrigA2
import Tower.RV6.MellinU
import Tower.RV6.RungA2P
import Tower.RV5.Defs
import Tower.RV5.BesselR
import Tower.RV5.LadderA2
import Tower.RV5.MellinU

/-!
# Five steps: the declarations of `Tower/RV6/RungA2P.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselI0 besselI1 besselIK_exp_abs_le_large besselIK_exp_abs_le_small besselK0
  exp_mul_exp_of_add_eq hasDerivAt_besselI0 hasDerivAt_besselK0 hasDerivAt_pow_mul_pow_of_wronskian
  integrable_besselIK_exp mellM tendsto_mul_exp_atBot_of_bound tendsto_mul_exp_atTop_of_bound
  wronskian)

/-- `(I₀² K₀⁵)' = 7 I₀ I₁ K₀⁵ - 5 I₀ K₀⁴/t` for `t > 0`. -/
theorem hasDerivAt_besselIK25 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => besselI0 x ^ 2 * besselK0 x ^ 5)
      (7 * besselI0 t * besselI1 t * besselK0 t ^ 5
        - 5 * besselI0 t ^ 1 * besselK0 t ^ 4 / t) t := by
  have h0 := hasDerivAt_pow_mul_pow_of_wronskian 1 4 (hasDerivAt_besselI0 t)
    (hasDerivAt_besselK0 ht) (wronskian ht)
  first
    | exact h0.congr_deriv (by norm_num)
    | exact h0.congr_deriv (by push_cast; ring)

/-- The derivative of `u ↦ I₀(e^u)² K₀(e^u)⁵ e^{su}`. -/
theorem hasDerivAt_phi25 (s u : ℝ) :
    HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 2 * besselK0 (Real.exp y) ^ 5 * Real.exp (s * y))
      (7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))) u := by
  have hE : 0 < Real.exp u := Real.exp_pos u
  have hF := hasDerivAt_besselIK25 hE
  have hc0 := hF.comp u (Real.hasDerivAt_exp u)
  have hc : HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 2 * besselK0 (Real.exp y) ^ 5)
      ((7 * besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5
          - 5 * besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 / Real.exp u) * Real.exp u) u := hc0
  have he : HasDerivAt (fun y : ℝ => Real.exp (s * y)) (Real.exp (s * u) * (s * 1)) u :=
    ((hasDerivAt_id' u).const_mul s).exp
  have hm : HasDerivAt (fun y : ℝ => besselI0 (Real.exp y) ^ 2 * besselK0 (Real.exp y) ^ 5 * Real.exp (s * y))
      ((7 * besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5
          - 5 * besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 / Real.exp u) * Real.exp u * Real.exp (s * u)
        + besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * (Real.exp (s * u) * (s * 1))) u :=
    hc.mul he
  refine hm.congr_deriv ?_
  have h1 : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
  have h2 : Real.exp u * Real.exp (s * u) = Real.exp ((s + 1) * u) :=
    exp_mul_exp_of_add_eq (by ring)
  rw [← h2]
  linear_combination
    (-5 * besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u)) * h1

/-- For `0 < s ≤ 1`: `M₁,₄(s) = (7/5) P(s) + (s/5) M₂,₅(s)`. -/
theorem mellM14_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    mellM 1 4 s = 7 / 5 * mellP s + s / 5 * mellM 2 5 s := by
  have hsP0 : 0 < s + 1 := by linarith
  have hsP3 : s + 1 < 3 := by linarith
  have hs3 : s < 3 := by linarith
  have iP : Integrable (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)) :=
    integrable_besselP_exp hsP0 hsP3
  have iQ : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u)) :=
    integrable_besselIK_exp 1 1 hs0 hs3
  have iR : Integrable (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u)) :=
    integrable_besselIK_exp 2 1 hs0 hs3
  have i8P : Integrable (fun u : ℝ => 7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))) :=
    iP.const_mul 7
  have i5Q : Integrable (fun u : ℝ => 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))) :=
    iQ.const_mul 5
  have isR : Integrable (fun u : ℝ => s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))) :=
    iR.const_mul s
  have i1 : Integrable (fun u : ℝ =>
      7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))) := i8P.sub i5Q
  have hint : Integrable (fun u : ℝ =>
      7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))) := i1.add isR
  have hbot : Filter.Tendsto (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))
      Filter.atBot (nhds 0) :=
    tendsto_mul_exp_atBot_of_bound
      (g := fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5)
      (A := Real.exp 1 ^ 2) (b := 5) (pow_nonneg (Real.exp_pos 1).le 2)
      (fun _ hu => besselIK_exp_abs_le_small 2 5 hu) hs0
  have htop : Filter.Tendsto (fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))
      Filter.atTop (nhds 0) :=
    tendsto_mul_exp_atTop_of_bound
      (g := fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5)
      (B := 27 / 8 * (Real.exp 1 * besselK0 1) ^ (2 + 1 + 2)) (α := 3)
      (fun _ hu => besselIK_exp_abs_le_large 2 1 hu) hs3
  have hftc0 := integral_of_hasDerivAt_of_tendsto (fun u => hasDerivAt_phi25 s u) hint hbot htop
  have hftc : ∫ u : ℝ, (7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))) = 0 - 0 := hftc0
  have e1 : ∫ u : ℝ, (7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))
        + s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u)))
      = (∫ u : ℝ, (7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))))
        + ∫ u : ℝ, s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u)) :=
    integral_add i1 isR
  have e2 : ∫ u : ℝ, (7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        - 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u)))
      = (∫ u : ℝ, 7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)))
        - ∫ u : ℝ, 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u)) :=
    integral_sub i8P i5Q
  have e3 : ∫ u : ℝ, 7 * (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
      = 7 * ∫ u : ℝ, besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u) :=
    integral_const_mul 7 _
  have e4 : ∫ u : ℝ, 5 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u))
      = 5 * ∫ u : ℝ, besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u) :=
    integral_const_mul 5 _
  have e5 : ∫ u : ℝ, s * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u))
      = s * ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u) :=
    integral_const_mul s _
  have hM24 : mellM 1 4 s = ∫ u : ℝ, besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4 * Real.exp (s * u) := rfl
  have hP : mellP s = ∫ u : ℝ, besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u) := rfl
  have hM35 : mellM 2 5 s = ∫ u : ℝ, besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 5 * Real.exp (s * u) := rfl
  rw [hM24, hP, hM35]
  linear_combination (-1 / 5 : ℝ) * hftc + (1 / 5 : ℝ) * e1 + (1 / 5 : ℝ) * e2
    + (1 / 5 : ℝ) * e3 - (1 / 5 : ℝ) * e4 + (1 / 5 : ℝ) * e5

/-- `(7/5) P(s) → R₅,₁` as `s → 0+`. -/
theorem tendsto_mellP :
    Filter.Tendsto (fun s : ℝ => 7 / 5 * mellP s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds R51) := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  have h23 : (2 : ℝ) < 3 := by norm_num
  have ib1 : Integrable (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)) :=
    integrable_besselP_exp one_pos h13
  have ib2 : Integrable (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u)) :=
    integrable_besselP_exp two_pos h23
  have ib : Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)
        + besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u)) := ib1.add ib2
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hmeas : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)) volume := by
    refine Filter.Eventually.of_forall (fun s => ?_)
    have hc : Continuous (fun u : ℝ => Real.exp ((s + 1) * u)) := by fun_prop
    exact (continuous_besselP_exp.mul hc).aestronglyMeasurable
  have hbound : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ᵐ u ∂(volume : Measure ℝ),
      ‖besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)‖
        ≤ besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)
          + besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u) := by
    filter_upwards [hmem] with s hs
    refine Filter.Eventually.of_forall (fun u => ?_)
    show ‖besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)‖
        ≤ besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)
          + besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u)
    have hP0 : 0 ≤ besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 :=
      (R51_integrand_pos (Real.exp_pos u)).le
    have hE : 0 < Real.exp ((s + 1) * u) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0 hE.le)]
    have hle : Real.exp ((s + 1) * u) ≤ Real.exp (1 * u) + Real.exp (2 * u) := by
      rcases lt_or_ge 0 u with hu | hu
      · have h1 : (s + 1) * u ≤ 2 * u := by
          have h := mul_nonneg (sub_nonneg.mpr hs.2.le) hu.le
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        have h3 := Real.exp_pos (1 * u)
        linarith
      · have h1 : (s + 1) * u ≤ 1 * u := by
          have h := mul_nonpos_of_nonneg_of_nonpos hs.1.le hu
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        have h3 := Real.exp_pos (2 * u)
        linarith
    have h4 := mul_le_mul_of_nonneg_left hle hP0
    have e : besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5
          * (Real.exp (1 * u) + Real.exp (2 * u))
        = besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)
          + besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u) := by ring
    rw [e] at h4
    exact h4
  have hlim : ∀ᵐ u ∂(volume : Measure ℝ), Filter.Tendsto
      (fun s : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u)) := by
    refine Filter.Eventually.of_forall (fun u => ?_)
    have hc : Continuous
        (fun s : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u)) := by
      fun_prop
    have ht : Filter.Tendsto
        (fun s : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((s + 1) * u))
        (nhds 0)
        (nhds (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp ((0 + 1) * u))) := hc.tendsto 0
    have e : ((0 : ℝ) + 1) * u = u := by ring
    rw [e] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (1 * u)
      + besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp (2 * u))
    hmeas hbound ib hlim
  have hD' : Filter.Tendsto (fun s : ℝ => mellP s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ u : ℝ, besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u)) := hD
  have h8 : Filter.Tendsto (fun s : ℝ => 7 / 5 * mellP s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (7 / 5 * ∫ u : ℝ, besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u)) :=
    hD'.const_mul (7 / 5)
  have hval : (∫ u : ℝ, Real.exp u • (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5))
      = ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 :=
    integral_comp_exp (fun t : ℝ => besselI0 t * besselI1 t * besselK0 t ^ 5)
  have hfun : (fun u : ℝ => besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u)
      = fun u : ℝ => Real.exp u • (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5) := by
    funext u
    show besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u
      = Real.exp u • (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5)
    rw [smul_eq_mul, mul_comm (besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5) (Real.exp u)]
  have hR : (7 / 5 * ∫ u : ℝ, besselI0 (Real.exp u) * besselI1 (Real.exp u) * besselK0 (Real.exp u) ^ 5 * Real.exp u)
      = 7 / 5 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 := by
    rw [hfun, hval]
  have hR2 : (7 / 5 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5)
      = R51 := rfl
  rw [hR, hR2] at h8
  exact h8

/-- **Sub-rung A2P.** -/
theorem rungA2P : RungA2P := by
  unfold RungA2P
  exact ⟨fun s hs0 hs1 => mellM14_eq hs0 hs1, tendsto_mellP⟩

end Tower.RV5
