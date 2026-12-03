import Mathlib
import Tower.RV6.Defs
import Tower.RV6.CharFun
import Tower.RV6.RungA1
import Tower.RV6.BesselR
import Tower.RV6.RungA2R
import Tower.RV6.PsiW
import Tower.RV6.Ladder3
import Tower.RV6.EtaRec
import Tower.RV6.BPAsm

/-!
# The six-step theorem: the statements with their convergence made explicit

In Lean a non-integrable integral, a non-summable series, `x / 0` and `log 0` are all `0` by convention, so an
identity `∫ A = ∑ B` alone could be read as "each side is what it claims to be, or zero".  This file states the
facts that rule that reading out:

* **`integrableOn_mu6_integrand`**: `τ ↦ log |1 + e(τ₁) + ⋯ + e(τ_5)|` is Lebesgue integrable on the cube `[0, 1]^5`;
* **`ae_mu6_arg_ne_zero`**: its argument `1 + e(τ₁) + ⋯ + e(τ_5)` is non-zero for almost every `τ`, so the convention
  `log 0 = 0` never enters the integral;
* **`mu6_pos`**: `0 < μ₆`;
* **`summable_abs_Lf5`**: the Dirichlet series `∑ a(n)/n⁵` of `L(f, 5)` converges absolutely; **`Lf5_pos`**;
* **`rv6_full`**: all of these together with `rv6`.
-/

namespace Tower.RV6

open Real MeasureTheory

/-- **The Mahler-measure integrand is integrable on the cube.** -/
theorem integrableOn_mu6_integrand :
    IntegrableOn (fun τ : Fin 5 → ℝ => Real.log ‖(1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j))‖)
      (Set.Icc (0 : Fin 5 → ℝ) 1) := by
  have hf : ∀ n : ℕ, Integrable (cubeG (dampSeq n))
      (volume.restrict (Set.Icc (0 : Fin 5 → ℝ) 1)) := fun n => integrable_cubeG (dampSeq_pos n)
  have hFm : AEStronglyMeasurable (fun τ : Fin 5 → ℝ => Real.log ‖cubeX τ‖)
      (volume.restrict (Set.Icc (0 : Fin 5 → ℝ) 1)) :=
    (Real.measurable_log.comp continuous_norm_cubeX.measurable).aestronglyMeasurable
  have hanti : ∀ᵐ τ ∂((volume : Measure (Fin 5 → ℝ)).restrict (Set.Icc (0 : Fin 5 → ℝ) 1)),
      Antitone fun n : ℕ => cubeG (dampSeq n) τ := by
    refine Filter.Eventually.of_forall (fun τ => ?_)
    intro n m hnm
    exact cubeG_mono (dampSeq_pos m) (dampSeq_anti hnm) τ
  have hlim : ∀ᵐ τ ∂((volume : Measure (Fin 5 → ℝ)).restrict (Set.Icc (0 : Fin 5 → ℝ) 1)),
      Filter.Tendsto (fun n : ℕ => cubeG (dampSeq n) τ) Filter.atTop
        (nhds (Real.log ‖cubeX τ‖)) := by
    filter_upwards [ae_cubeX_ne_zero] with τ hτ
    exact tendsto_cubeG hτ
  obtain ⟨c, hc⟩ := tendsto_integral_cubeG.bddBelow_range
  have hcn : ∀ n : ℕ, c ≤ ∫ τ in Set.Icc (0 : Fin 5 → ℝ) 1, cubeG (dampSeq n) τ :=
    fun n => hc (Set.mem_range_self n)
  exact integrable_of_antitone_of_tendsto hf hFm hanti hlim hcn

/-- **`log 0` never enters**: the argument of the logarithm is non-zero almost everywhere on the cube. -/
theorem ae_mu6_arg_ne_zero :
    ∀ᵐ τ ∂((volume : Measure (Fin 5 → ℝ)).restrict (Set.Icc (0 : Fin 5 → ℝ) 1)),
      (1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j)) ≠ 0 :=
  ae_cubeX_ne_zero

/-- **`μ₆ > 0`.** -/
theorem mu6_pos : 0 < mu6 := by
  rw [rungA]
  exact mul_pos (by positivity) R62_pos

/-- **The Dirichlet series of `L(f, 5)` converges absolutely.** -/
theorem summable_abs_Lf5 : Summable fun n : ℕ => |(aCoeff n : ℝ) / (n : ℝ) ^ 5| := by
  rw [← summable_nat_add_iff 1]
  refine summable_psiW.congr (fun n => ?_)
  rw [rungEW (n + 1), abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 5)]

theorem summable_Lf5 : Summable fun n : ℕ => (aCoeff n : ℝ) / (n : ℝ) ^ 5 :=
  summable_abs_Lf5.of_abs

theorem hasSum_Lf5 : HasSum (fun n : ℕ => (aCoeff n : ℝ) / (n : ℝ) ^ 5) Lf5 :=
  summable_Lf5.hasSum

/-- **`L(f, 5) > 0`**, from the theorem and `μ₆ > 0`. -/
theorem Lf5_pos : 0 < Lf5 := by
  have h := rv6
  have hm := mu6_pos
  have hc : (0 : ℝ) < 648 / π ^ 6 := by positivity
  rw [h] at hm
  exact pos_of_mul_pos_right hm hc.le

/-- **The six-step theorem with its convergence explicit**: the integrand of `μ₆` is integrable on the cube and its
argument vanishes only on a null set, the Dirichlet series of `L(f, 5)` converges absolutely, both sides are
positive, and `μ₆ = (648/π⁶) L(f, 5)`. -/
theorem rv6_full :
    IntegrableOn (fun τ : Fin 5 → ℝ => Real.log ‖(1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j))‖)
        (Set.Icc (0 : Fin 5 → ℝ) 1)
      ∧ (∀ᵐ τ ∂((volume : Measure (Fin 5 → ℝ)).restrict (Set.Icc (0 : Fin 5 → ℝ) 1)),
          (1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j)) ≠ 0)
      ∧ Summable (fun n : ℕ => |(aCoeff n : ℝ) / (n : ℝ) ^ 5|)
      ∧ 0 < mu6 ∧ 0 < Lf5
      ∧ mu6 = 648 / π ^ 6 * Lf5 :=
  ⟨integrableOn_mu6_integrand, ae_mu6_arg_ne_zero, summable_abs_Lf5, mu6_pos, Lf5_pos, rv6⟩

end Tower.RV6
