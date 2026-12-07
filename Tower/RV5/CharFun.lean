import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselJ
import Tower.RV6.BesselInt
import Tower.RV6.CharFun
import Tower.RV5.Defs
import Tower.RV5.WalkInt

/-!
# Five steps: the declarations of `Tower/RV6/CharFun.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselJ0 besselJ0_eq_besG besselJ0_mul_norm cexpR cexpR_add cexpR_re cexpR_sum
  cexp_two_pi_I continuous_cexpR_shift integral_cexpR_shift)

/-- `X(τ) = 1 + e(τ₁) + ⋯ + e(τ₄)`, the argument of the norm in `mu5`. -/
noncomputable def cubeX (τ : Fin 4 → ℝ) : ℂ :=
  (1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j))

theorem mu5_eq_cubeX : mu5 = ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, Real.log ‖cubeX τ‖ := rfl

theorem cubeX_re (τ : Fin 4 → ℝ) : (cubeX τ).re = 1 + ∑ j, Real.cos (2 * π * τ j) := by
  have h : ∀ j : Fin 4, (Complex.exp (2 * π * Complex.I * (τ j))).re = Real.cos (2 * π * τ j) := by
    intro j
    rw [cexp_two_pi_I, Complex.exp_ofReal_mul_I_re]
  unfold cubeX
  rw [Complex.add_re, Complex.one_re, Complex.re_sum]
  simp only [h]

theorem cubeX_im (τ : Fin 4 → ℝ) : (cubeX τ).im = ∑ j, Real.sin (2 * π * τ j) := by
  have h : ∀ j : Fin 4, (Complex.exp (2 * π * Complex.I * (τ j))).im = Real.sin (2 * π * τ j) := by
    intro j
    rw [cexp_two_pi_I, Complex.exp_ofReal_mul_I_im]
  unfold cubeX
  rw [Complex.add_im, Complex.one_im, Complex.im_sum, zero_add]
  simp only [h]

/-- `Re X cos 2πθ - Im X sin 2πθ = cos 2πθ + ∑ cos 2π(τ_j + θ)`. -/
theorem cubeX_rot (τ : Fin 4 → ℝ) (θ : ℝ) :
    (cubeX τ).re * Real.cos (2 * π * θ) - (cubeX τ).im * Real.sin (2 * π * θ)
      = Real.cos (2 * π * θ) + ∑ j, Real.cos (2 * π * (τ j + θ)) := by
  have h : ∀ j : Fin 4, Real.cos (2 * π * (τ j + θ))
      = Real.cos (2 * π * τ j) * Real.cos (2 * π * θ)
        - Real.sin (2 * π * τ j) * Real.sin (2 * π * θ) := by
    intro j
    rw [mul_add, Real.cos_add]
  have hsum : ∑ j, Real.cos (2 * π * (τ j + θ))
      = (∑ j, Real.cos (2 * π * τ j)) * Real.cos (2 * π * θ)
        - (∑ j, Real.sin (2 * π * τ j)) * Real.sin (2 * π * θ) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => h j)
  rw [cubeX_re, cubeX_im, hsum]
  ring

/-- The restriction of Lebesgue measure to the cube `[0,1]⁴` is the product of the restrictions
to `[0,1]`. -/
theorem cube_restrict :
    (volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)
      = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
  have hset : Set.Icc (0 : Fin 4 → ℝ) 1 = Set.univ.pi (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1) :=
    (Set.pi_univ_Icc (0 : Fin 4 → ℝ) 1).symm
  show (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)
      = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  rw [hset]
  exact Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ))
    (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)

instance cube_isFiniteMeasure :
    IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := by
  rw [cube_restrict]
  infer_instance

/-- The integral over the cube of a product of one function of each coordinate. -/
theorem integral_cube_prod (f : ℝ → ℂ) :
    ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, ∏ j : Fin 4, f (τ j)
      = (∫ u in Set.Icc (0 : ℝ) 1, f u) ^ 4 := by
  rw [cube_restrict]
  have h := integral_fintype_prod_eq_pow (ι := Fin 4) (𝕜 := ℂ) f
    (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  rw [Fintype.card_fin] at h
  exact h

/-- `∫_{[0,1]⁴} cos(t (cos 2πθ + ∑ cos 2π(τ_j + θ))) dτ = cos(t cos 2πθ) J₀(t)⁵`. -/
theorem integral_cube_cos {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ))))
      = Real.cos (t * Real.cos (2 * π * θ)) * besselJ0 t ^ 4 := by
  have hg1 : Integrable (fun u : ℝ => cexpR (t * Real.cos (2 * π * (u + θ))))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := (continuous_cexpR_shift t θ).integrableOn_Icc
  have hprod : Integrable
      (fun τ : Fin 4 → ℝ => ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ))))
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := by
    rw [cube_restrict]
    exact Integrable.fintype_prod
      (f := fun _ : Fin 4 => fun u : ℝ => cexpR (t * Real.cos (2 * π * (u + θ))))
      (fun _ => hg1)
  have hF : Integrable (fun τ : Fin 4 → ℝ => cexpR (t * Real.cos (2 * π * θ))
      * ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ))))
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := hprod.const_mul _
  have hpt : ∀ τ : Fin 4 → ℝ,
      Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ))))
        = (cexpR (t * Real.cos (2 * π * θ))
            * ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ)))).re := by
    intro τ
    rw [← cexpR_sum, ← cexpR_add, cexpR_re, mul_add, Finset.mul_sum]
  have hfun : (fun τ : Fin 4 → ℝ =>
      Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))))
      = fun τ : Fin 4 → ℝ => (cexpR (t * Real.cos (2 * π * θ))
          * ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ)))).re := funext hpt
  have hre : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, (cexpR (t * Real.cos (2 * π * θ))
        * ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ)))).re
      = (∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cexpR (t * Real.cos (2 * π * θ))
        * ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ)))).re :=
    Complex.reCLM.integral_comp_comm hF
  have hpr : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        ∏ j : Fin 4, cexpR (t * Real.cos (2 * π * (τ j + θ)))
      = (∫ u in Set.Icc (0 : ℝ) 1, cexpR (t * Real.cos (2 * π * (u + θ)))) ^ 4 :=
    integral_cube_prod (fun u : ℝ => cexpR (t * Real.cos (2 * π * (u + θ))))
  rw [hfun, hre, integral_const_mul, hpr, integral_cexpR_shift ht θ, ← Complex.ofReal_pow,
    Complex.re_mul_ofReal, cexpR_re]

theorem continuous_cube_cos (t : ℝ) :
    Continuous fun p : (Fin 4 → ℝ) × ℝ =>
      Real.cos (t * (Real.cos (2 * π * p.2)
        + ∑ j : Fin 4, Real.cos (2 * π * (p.1 j + p.2)))) := by
  have h2 : Continuous fun p : (Fin 4 → ℝ) × ℝ => Real.cos (2 * π * p.2) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_snd)
  have h3 : ∀ j : Fin 4,
      Continuous fun p : (Fin 4 → ℝ) × ℝ => Real.cos (2 * π * (p.1 j + p.2)) := by
    intro j
    have ha : Continuous fun p : (Fin 4 → ℝ) × ℝ => p.1 j :=
      (continuous_apply j).comp continuous_fst
    have hb : Continuous fun p : (Fin 4 → ℝ) × ℝ => p.1 j + p.2 := ha.add continuous_snd
    have hc : Continuous fun p : (Fin 4 → ℝ) × ℝ => 2 * π * (p.1 j + p.2) :=
      continuous_const.mul hb
    exact Real.continuous_cos.comp hc
  have h4 : Continuous fun p : (Fin 4 → ℝ) × ℝ =>
      ∑ j : Fin 4, Real.cos (2 * π * (p.1 j + p.2)) :=
    continuous_finsetSum _ (fun j _ => h3 j)
  have h5 : Continuous fun p : (Fin 4 → ℝ) × ℝ =>
      Real.cos (2 * π * p.2) + ∑ j : Fin 4, Real.cos (2 * π * (p.1 j + p.2)) := h2.add h4
  have h6 : Continuous fun p : (Fin 4 → ℝ) × ℝ =>
      t * (Real.cos (2 * π * p.2) + ∑ j : Fin 4, Real.cos (2 * π * (p.1 j + p.2))) :=
    continuous_const.mul h5
  exact Real.continuous_cos.comp h6

/-- **The characteristic function of the walk.** `∫_{[0,1]⁴} J₀(t |X(τ)|) dτ = J₀(t)⁵`. -/
theorem integral_cube_besselJ0 {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, besselJ0 (t * ‖cubeX τ‖) = besselJ0 t ^ 5 := by
  have h1 : ∀ τ : Fin 4 → ℝ, besselJ0 (t * ‖cubeX τ‖)
      = ∫ θ in Set.Ioc (0 : ℝ) 1,
          Real.cos (t * (Real.cos (2 * π * θ)
            + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))) := by
    intro τ
    rw [besselJ0_mul_norm ht (cubeX τ)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
    show Real.cos (t * ((cubeX τ).re * Real.cos (2 * π * θ)
        - (cubeX τ).im * Real.sin (2 * π * θ)))
      = Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ))))
    rw [cubeX_rot]
  have hfun : (fun τ : Fin 4 → ℝ => besselJ0 (t * ‖cubeX τ‖))
      = fun τ : Fin 4 → ℝ => ∫ θ in Set.Ioc (0 : ℝ) 1,
          Real.cos (t * (Real.cos (2 * π * θ)
            + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))) := funext h1
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (τ : Fin 4 → ℝ) (θ : ℝ) =>
      Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))))
      (((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) :=
    (continuous_cube_cos t).aestronglyMeasurable
  have hint : Integrable (Function.uncurry fun (τ : Fin 4 → ℝ) (θ : ℝ) =>
      Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))))
      (((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall (fun p => ?_))
    show ‖Real.cos (t * (Real.cos (2 * π * p.2)
      + ∑ j : Fin 4, Real.cos (2 * π * (p.1 j + p.2))))‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsw : ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, ∫ θ in Set.Ioc (0 : ℝ) 1,
        Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ))))
      = ∫ θ in Set.Ioc (0 : ℝ) 1, ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))) :=
    integral_integral_swap hint
  have hfun2 : (fun θ : ℝ => ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1,
        Real.cos (t * (Real.cos (2 * π * θ) + ∑ j : Fin 4, Real.cos (2 * π * (τ j + θ)))))
      = fun θ : ℝ => Real.cos (t * Real.cos (2 * π * θ)) * besselJ0 t ^ 4 :=
    funext (fun θ => integral_cube_cos ht θ)
  have hG : ∫ θ in Set.Ioc (0 : ℝ) 1, Real.cos (t * Real.cos (2 * π * θ)) = besselJ0 t :=
    (besselJ0_eq_besG ht).symm
  rw [hfun, hsw, hfun2, integral_mul_const, hG]
  ring

/-- The same with the factors of the argument in the other order. -/
theorem integral_cube_besselJ0' {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, besselJ0 (‖cubeX τ‖ * t) = besselJ0 t ^ 5 := by
  have hfun : (fun τ : Fin 4 → ℝ => besselJ0 (‖cubeX τ‖ * t))
      = fun τ : Fin 4 → ℝ => besselJ0 (t * ‖cubeX τ‖) := by
    funext τ
    rw [mul_comm ‖cubeX τ‖ t]
  rw [hfun]
  exact integral_cube_besselJ0 ht

end Tower.RV5
