import Mathlib
import Tower.RV6.Defs
import Tower.RV6.LadderA2
import Tower.RV6.MellinU
import Tower.RV6.RungA2N
import Tower.RV6.CKernel
import Tower.RV6.CJSeries
import Tower.RV6.CKZero
import Tower.RV6.GPoly
import Tower.RV6.RotRect
import Tower.RV6.RotSides
import Tower.RV6.RungA2R
import Tower.RV5.Defs
import Tower.RV5.LadderA2
import Tower.RV5.MellinU
import Tower.RV5.RungA2N
import Tower.RV5.GPoly
import Tower.RV5.RotRect
import Tower.RV5.RotSides

/-!
# Five steps: the declarations of `Tower/RV6/RungA2R.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselI0 besselI1 besselJ0 besselK0 cJ0 cJ0_I_mul cJ0_ofReal cexp_add_half_pi_mul_I
  cexp_add_mul_I_im cexp_add_mul_I_re cexp_mul_add_half_pi_mul_I continuous_comp_line hE
  hE_ofReal_re hK hK_I_mul integrable_besselIK_exp mellM re_intervalIntegral rungA2T)

theorem continuous_rotE_bottom (s : ℝ) : Continuous (fun x : ℝ => rotE s ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) := by
  have hd : ∀ x : ℝ, DifferentiableAt ℂ (rotE s) ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    intro x
    have hpos : 0 < (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re := by
      rw [cexp_add_mul_I_re, Real.cos_zero, mul_one]
      exact Real.exp_pos x
    exact differentiableAt_rotE s hpos
  exact continuous_comp_line (rotE s) 0 hd

/-- **On the real axis the real part of the rotated integrand is `J₀(e^x)⁵ e^{sx}`.** -/
theorem rotE_bottom_re (s x : ℝ) : (rotE s ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re = besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x) := by
  have e0 : ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (x : ℂ) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
  have e1 : Complex.exp (x : ℂ) = ((Real.exp x : ℝ) : ℂ) := (Complex.ofReal_exp x).symm
  have e2 : Complex.exp ((s : ℂ) * (x : ℂ)) = ((Real.exp (s * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  have hH : (hE ((Real.exp x : ℝ) : ℂ)).re = besselJ0 (Real.exp x) := hE_ofReal_re (Real.exp x)
  have hg : (gpoly ((besselJ0 (Real.exp x) : ℝ) : ℂ) (hE ((Real.exp x : ℝ) : ℂ))).re
      = besselJ0 (Real.exp x) ^ 5 :=
    gpoly_re (besselJ0 (Real.exp x)) (hE ((Real.exp x : ℝ) : ℂ)) hH
  show (gpoly (cJ0 (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))) (hE (Complex.exp ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))
      * Complex.exp ((s : ℂ) * ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I))).re = besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)
  rw [e0, e1, e2, cJ0_ofReal, Complex.re_mul_ofReal, hg]

theorem continuous_rotK_top (s : ℝ) : Continuous (fun x : ℝ => rotK s ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) := by
  have hd : ∀ x : ℝ, DifferentiableAt ℂ (rotK s) ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I) := by
    intro x
    have hpos : 0 < (Complex.exp ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)).im := by
      rw [cexp_add_mul_I_im, Real.sin_pi_div_two, mul_one]
      exact Real.exp_pos x
    exact differentiableAt_rotK s hpos
  exact continuous_comp_line (rotK s) (π / 2) hd

/-- The integrand on the imaginary axis:
`e^{sx} ((12/π⁵) sin(πs/2) K₀⁵ - (30/π⁴) cos(πs/2) I₀K₀⁴ - (20/π³) sin(πs/2) I₀²K₀³)` at `e^x`. -/
noncomputable def topRe (s x : ℝ) : ℝ :=
  Real.exp (s * x)
    * (12 / π ^ 5 * Real.sin (π * s / 2) * besselK0 (Real.exp x) ^ 5
      - 30 / π ^ 4 * Real.cos (π * s / 2)
        * (besselI0 (Real.exp x) * besselK0 (Real.exp x) ^ 4)
      - 20 / π ^ 3 * Real.sin (π * s / 2)
        * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3))

/-- **On the imaginary axis the real part of the rotated integrand is `topRe s x`.** -/
theorem rotK_top_re (s x : ℝ) : (rotK s ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)).re = topRe s x := by
  have h : (gpoly (cJ0 (Complex.exp ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I))) (hK (Complex.exp ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)))
        * Complex.exp ((s : ℂ) * ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I))).re
      = Real.exp (s * x)
    * (12 / π ^ 5 * Real.sin (π * s / 2) * besselK0 (Real.exp x) ^ 5
      - 30 / π ^ 4 * Real.cos (π * s / 2)
        * (besselI0 (Real.exp x) * besselK0 (Real.exp x) ^ 4)
      - 20 / π ^ 3 * Real.sin (π * s / 2)
        * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3)) := by
    rw [cexp_add_half_pi_mul_I, cexp_mul_add_half_pi_mul_I, cJ0_I_mul, hK_I_mul]
    exact gpoly_I_axis_mul_re (besselI0 (Real.exp x)) (besselK0 (Real.exp x))
      (Real.exp (s * x)) (Real.cos (π * s / 2)) (Real.sin (π * s / 2))
  exact h

theorem topRe_eq (s x : ℝ) :
    topRe s x
      = 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := by
  show Real.exp (s * x)
    * (12 / π ^ 5 * Real.sin (π * s / 2) * besselK0 (Real.exp x) ^ 5
      - 30 / π ^ 4 * Real.cos (π * s / 2)
        * (besselI0 (Real.exp x) * besselK0 (Real.exp x) ^ 4)
      - 20 / π ^ 3 * Real.sin (π * s / 2)
        * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3))
      = 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x))
  ring

theorem integrable_topRe {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3) :
    Integrable (fun x : ℝ => topRe s x) := by
  have i15 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x)) := integrable_besselIK_exp 0 3 hs0 hs3
  have i24 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x)) := integrable_besselIK_exp 1 1 hs0 hs3
  have i33 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := integrable_besselIK23_exp hs0 hs3
  have h15 : Integrable (fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))) := i15.const_mul (12 / π ^ 5 * Real.sin (π * s / 2))
  have h24 : Integrable (fun x : ℝ => 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))) := i24.const_mul (30 / π ^ 4 * Real.cos (π * s / 2))
  have h33 : Integrable (fun x : ℝ => 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x))) := i33.const_mul (20 / π ^ 3 * Real.sin (π * s / 2))
  have h12 : Integrable (fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))) := h15.sub h24
  have hall : Integrable (fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x))) := h12.sub h33
  have hfun : (fun x : ℝ => topRe s x)
      = fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := funext (fun x => topRe_eq s x)
  exact (congrArg (fun F : ℝ → ℝ => Integrable F) hfun).mpr hall

theorem integral_topRe {s : ℝ} (hs0 : 0 < s) (hs3 : s < 3) :
    (∫ x : ℝ, topRe s x)
      = 12 / π ^ 5 * Real.sin (π * s / 2) * mellM 0 5 s - 30 / π ^ 4 * Real.cos (π * s / 2) * mellM 1 4 s - 20 / π ^ 3 * Real.sin (π * s / 2) * mellM 2 3 s := by
  have i15 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x)) := integrable_besselIK_exp 0 3 hs0 hs3
  have i24 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x)) := integrable_besselIK_exp 1 1 hs0 hs3
  have i33 : Integrable (fun x : ℝ => besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := integrable_besselIK23_exp hs0 hs3
  have h15 : Integrable (fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))) := i15.const_mul (12 / π ^ 5 * Real.sin (π * s / 2))
  have h24 : Integrable (fun x : ℝ => 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))) := i24.const_mul (30 / π ^ 4 * Real.cos (π * s / 2))
  have h33 : Integrable (fun x : ℝ => 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x))) := i33.const_mul (20 / π ^ 3 * Real.sin (π * s / 2))
  have h12 : Integrable (fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))) := h15.sub h24
  have hfun : (fun x : ℝ => topRe s x)
      = fun x : ℝ => 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := funext (fun x => topRe_eq s x)
  have hI : (∫ x : ℝ, topRe s x)
      = ∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := congrArg (fun F : ℝ → ℝ => ∫ x : ℝ, F x) hfun
  have e1 : (∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))
        - 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)))
      = (∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x)))
        - ∫ x : ℝ, 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x)) := integral_sub h12 h33
  have e2 : (∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))
        - 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x)))
      = (∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))) - ∫ x : ℝ, 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x)) := integral_sub h15 h24
  have m15 : (∫ x : ℝ, 12 / π ^ 5 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x))) = 12 / π ^ 5 * Real.sin (π * s / 2) * ∫ x : ℝ, besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x) := integral_const_mul (12 / π ^ 5 * Real.sin (π * s / 2)) _
  have m24 : (∫ x : ℝ, 30 / π ^ 4 * Real.cos (π * s / 2) * (besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x))) = 30 / π ^ 4 * Real.cos (π * s / 2) * ∫ x : ℝ, besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x) := integral_const_mul (30 / π ^ 4 * Real.cos (π * s / 2)) _
  have m33 : (∫ x : ℝ, 20 / π ^ 3 * Real.sin (π * s / 2) * (besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x))) = 20 / π ^ 3 * Real.sin (π * s / 2) * ∫ x : ℝ, besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x) := integral_const_mul (20 / π ^ 3 * Real.sin (π * s / 2)) _
  have d15 : mellM 0 5 s = ∫ x : ℝ, besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp (s * x) := rfl
  have d24 : mellM 1 4 s = ∫ x : ℝ, besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp (s * x) := rfl
  have d33 : mellM 2 3 s = ∫ x : ℝ, besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp (s * x) := rfl
  rw [e2, m15, m24, m33, ← d15, ← d24, ← d33] at e1
  exact hI.trans e1

/-- **The rotated contour at finite `R`, real parts.** -/
theorem rot_real_identity (s R : ℝ) :
    (∫ x in (-R)..R, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) - (∫ x in (-R)..R, topRe s x) + (Complex.I * sideInt s R - Complex.I * sideInt s (-R)).re = 0 := by
  have h := rect_rot s R
  have hA1 : (∫ x in (-R)..R, rotE s ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re = ∫ x in (-R)..R, (rotE s ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re :=
    re_intervalIntegral ((continuous_rotE_bottom s).intervalIntegrable (-R) R)
  have hAf : (fun x : ℝ => (rotE s ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).re) = fun x : ℝ => besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x) :=
    funext (fun x => rotE_bottom_re s x)
  rw [hAf] at hA1
  have hB1 : (∫ x in (-R)..R, rotK s ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)).re = ∫ x in (-R)..R, (rotK s ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)).re :=
    re_intervalIntegral ((continuous_rotK_top s).intervalIntegrable (-R) R)
  have hBf : (fun x : ℝ => (rotK s ((x : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)).re) = fun x : ℝ => topRe s x :=
    funext (fun x => rotK_top_re s x)
  rw [hBf] at hB1
  have h2 := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at h2
  rw [hA1, hB1] at h2
  rw [Complex.sub_re]
  linarith

/-- **Sub-rung A2R.** -/
theorem rungA2R : RungA2R := by
  unfold RungA2R
  intro s hs0 hs1
  have hs3 : s < 3 := by linarith
  have hs2 : s < 2 := by linarith
  have ha : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) Filter.atTop
      (nhds (∫ x : ℝ, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x))) :=
    intervalIntegral_tendsto_integral (integrable_besselJ0_pow_five_exp hs0 hs2)
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hb : Filter.Tendsto (fun R : ℝ => ∫ x in (-R)..R, topRe s x) Filter.atTop
      (nhds (∫ x : ℝ, topRe s x)) :=
    intervalIntegral_tendsto_integral (integrable_topRe hs0 hs3)
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hS1 : Filter.Tendsto (fun R : ℝ => Complex.I * sideInt s R) Filter.atTop
      (nhds (Complex.I * 0)) := (tendsto_sideInt_atTop hs0 hs1).const_mul Complex.I
  have hS2 : Filter.Tendsto (fun R : ℝ => Complex.I * sideInt s (-R)) Filter.atTop
      (nhds (Complex.I * 0)) := (tendsto_sideInt_neg hs0 hs1).const_mul Complex.I
  have hS : Filter.Tendsto
      (fun R : ℝ => Complex.I * sideInt s R - Complex.I * sideInt s (-R)) Filter.atTop
      (nhds (Complex.I * 0 - Complex.I * 0)) := hS1.sub hS2
  have hSre0 := (Complex.continuous_re.tendsto (Complex.I * 0 - Complex.I * 0)).comp hS
  have hSre : Filter.Tendsto (fun R : ℝ => (Complex.I * sideInt s R - Complex.I * sideInt s (-R)).re) Filter.atTop
      (nhds (Complex.I * 0 - Complex.I * 0).re) := hSre0
  have hlim : Filter.Tendsto
      (fun R : ℝ => (∫ x in (-R)..R, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) - (∫ x in (-R)..R, topRe s x) + (Complex.I * sideInt s R - Complex.I * sideInt s (-R)).re)
      Filter.atTop
      (nhds ((∫ x : ℝ, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) - (∫ x : ℝ, topRe s x)
        + (Complex.I * 0 - Complex.I * 0).re)) := (ha.sub hb).add hSre
  have hconst : (fun R : ℝ =>
        (∫ x in (-R)..R, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) - (∫ x in (-R)..R, topRe s x) + (Complex.I * sideInt s R - Complex.I * sideInt s (-R)).re)
      = fun _ : ℝ => (0 : ℝ) := funext (fun R => rot_real_identity s R)
  rw [hconst] at hlim
  have h0 : (∫ x : ℝ, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x)) - (∫ x : ℝ, topRe s x)
      + (Complex.I * 0 - Complex.I * 0).re = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hz : (Complex.I * (0 : ℂ) - Complex.I * 0).re = 0 := by
    rw [mul_zero, sub_zero, Complex.zero_re]
  rw [hz, add_zero, integral_topRe hs0 hs3] at h0
  have hN : mellN s = ∫ x : ℝ, besselJ0 (Real.exp x) ^ 5 * Real.exp (s * x) := rfl
  linarith

/-- **Rung A2: `log 2 + ∫₀^∞ (e^{-t} - J₀(t)⁵) dt/t = (30/π⁴) R₅,₁`.** -/
theorem rungA2 : RungA2 := rungA2_of_subrungs rungA2R rungA2N rungA2M rungA2P rungA2T

/-- **Rung A: `μ₅ = (30/π⁴) R₅,₁`.** -/
theorem rungA : RungA := rungA_of rungA1 rungA2

/-- **`m(1 + x₁ + ⋯ + x₄) = (42/π⁴) ∫₀^∞ I₀(t) I₁(t) K₀(t)⁵ dt`.** -/
theorem mu5_eq_bessel :
    mu5 = 42 / π ^ 4
      * ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 := by
  have h : mu5 = 30 / π ^ 4 * R51 := rungA
  have hR : R51
      = 7 / 5 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 := rfl
  rw [h, hR]
  ring

end Tower.RV5
