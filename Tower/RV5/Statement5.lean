import Mathlib
import Tower.RV5.Defs
import Tower.RV5.CharFun
import Tower.RV5.RungA1
import Tower.RV5.BesselR
import Tower.RV5.RungA2R
import Tower.C6.TwInt
import Tower.RV5.Tw5Quad
import Tower.RV5.Tw5Quad23
import Tower.RV5.Tw5Quad2
import Tower.RV5.LF

/-!
# The five-step Mahler measure: the statements with their convergence made explicit

In Lean a non-integrable integral, a non-summable series, `x / 0` and `log 0` are all `0` by convention, so an
identity `∫ A = ∑ B` alone could be read as "each side is what it claims to be, or zero".  This file states the
facts that rule that reading out:

* **`integrableOn_mu5_integrand`**: `τ ↦ log |1 + e(τ₁) + ⋯ + e(τ_4)|` is Lebesgue integrable on the cube `[0, 1]^4`;
* **`ae_mu5_arg_ne_zero`**: its argument `1 + e(τ₁) + ⋯ + e(τ_4)` is non-zero for almost every `τ`, so the convention
  `log 0 = 0` never enters the integral;
* **`mu5_pos`**: `0 < μ₅`;
* the six Bessel moments `IKM(0,5;1)`, `IKM(0,5;3)`, `IKM(1,4;1)`, `IKM(1,4;3)`, `IKM(2,3;1)`, `IKM(2,3;3)` have integrable
  integrands and are positive; **`detN5_pos`**; the Dirichlet series of `L(f, 4)` converges absolutely;
* **`mu5_eq_det_full`**, **`rv5_iff_bm101_full`**: the determinant theorem and the equivalence with all of these attached.
-/

namespace Tower.RV5

open Real MeasureTheory
open Tower.RV6 (dampSeq dampSeq_pos dampSeq_anti integrable_of_antitone_of_tendsto)

/-- **The Mahler-measure integrand is integrable on the cube.** -/
theorem integrableOn_mu5_integrand :
    IntegrableOn (fun τ : Fin 4 → ℝ => Real.log ‖(1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j))‖)
      (Set.Icc (0 : Fin 4 → ℝ) 1) := by
  have hf : ∀ n : ℕ, Integrable (cubeG (dampSeq n))
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) := fun n => integrable_cubeG (dampSeq_pos n)
  have hFm : AEStronglyMeasurable (fun τ : Fin 4 → ℝ => Real.log ‖cubeX τ‖)
      (volume.restrict (Set.Icc (0 : Fin 4 → ℝ) 1)) :=
    (Real.measurable_log.comp continuous_norm_cubeX.measurable).aestronglyMeasurable
  have hanti : ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      Antitone fun n : ℕ => cubeG (dampSeq n) τ := by
    refine Filter.Eventually.of_forall (fun τ => ?_)
    intro n m hnm
    exact cubeG_mono (dampSeq_pos m) (dampSeq_anti hnm) τ
  have hlim : ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      Filter.Tendsto (fun n : ℕ => cubeG (dampSeq n) τ) Filter.atTop
        (nhds (Real.log ‖cubeX τ‖)) := by
    filter_upwards [ae_cubeX_ne_zero] with τ hτ
    exact tendsto_cubeG hτ
  obtain ⟨c, hc⟩ := tendsto_integral_cubeG.bddBelow_range
  have hcn : ∀ n : ℕ, c ≤ ∫ τ in Set.Icc (0 : Fin 4 → ℝ) 1, cubeG (dampSeq n) τ :=
    fun n => hc (Set.mem_range_self n)
  exact integrable_of_antitone_of_tendsto hf hFm hanti hlim hcn

/-- **`log 0` never enters**: the argument of the logarithm is non-zero almost everywhere on the cube. -/
theorem ae_mu5_arg_ne_zero :
    ∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
      (1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j)) ≠ 0 :=
  ae_cubeX_ne_zero

/-- **`μ₅ > 0`.** -/
theorem mu5_pos : 0 < mu5 := by
  rw [rungA]
  exact mul_pos (by positivity) R51_pos

open Tower.C6 (twAdm_integrableOn_mul_pow twAdm_integral_mul_pow_pos)
open Tower.RV6 (besselI0 besselK0)

theorem pos_K5 (t : ℝ) (ht : 0 < t) : 0 < besselK0 t ^ 5 := pow_pos (Tower.RV6.besselK0_pos ht) 5
theorem pos_I1K4 (t : ℝ) (ht : 0 < t) : 0 < besselI0 t * besselK0 t ^ 4 :=
  mul_pos (Tower.RV6.besselI0_pos t) (pow_pos (Tower.RV6.besselK0_pos ht) 4)
theorem pos_I2K3 (t : ℝ) (ht : 0 < t) : 0 < besselI0 t ^ 2 * besselK0 t ^ 3 :=
  mul_pos (pow_pos (Tower.RV6.besselI0_pos t) 2) (pow_pos (Tower.RV6.besselK0_pos ht) 3)

theorem integrableOn_ikm05_1 : IntegrableOn (fun t : ℝ => besselK0 t ^ 5 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow t5Adm_fB 1
theorem integrableOn_ikm05_3 : IntegrableOn (fun t : ℝ => besselK0 t ^ 5 * t ^ 3) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_pow t5Adm_fB 3
theorem integrableOn_ikm14_1 :
    IntegrableOn (fun t : ℝ => besselI0 t * besselK0 t ^ 4 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow t5Adm_fA 1
theorem integrableOn_ikm14_3 :
    IntegrableOn (fun t : ℝ => besselI0 t * besselK0 t ^ 4 * t ^ 3) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_pow t5Adm_fA 3
theorem integrableOn_ikm23_1' :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow t5Adm_f23 1
theorem integrableOn_ikm23_3 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t ^ 3) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_pow t5Adm_f23 3

theorem ikm05_1_pos : 0 < ikm05_1 := by
  simpa [ikm05_1] using twAdm_integral_mul_pow_pos t5Adm_fB pos_K5 1
theorem ikm05_3_pos : 0 < ikm05_3 := twAdm_integral_mul_pow_pos t5Adm_fB pos_K5 3
theorem ikm14_3_pos : 0 < ikm14_3 := twAdm_integral_mul_pow_pos t5Adm_fA pos_I1K4 3
theorem ikm23_3_pos : 0 < ikm23_3 := twAdm_integral_mul_pow_pos t5Adm_f23 pos_I2K3 3

/-- `detN5 > 0`, from Zhou's (1.9) and `μ₅ > 0`. -/
theorem detN5_pos : 0 < detN5 := by
  have h := mu5_eq_det
  have hm := mu5_pos
  rw [h] at hm
  exact pos_of_mul_pos_right hm (by positivity)

theorem summable_abs_Lf4 : Summable fun n : ℕ => |(fCoef (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 4| :=
  summable_Lf4.abs

/-- **Zhou's (1.9) at five steps with its convergence explicit.** -/
theorem mu5_eq_det_full :
    IntegrableOn (fun τ : Fin 4 → ℝ => Real.log ‖(1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j))‖)
        (Set.Icc (0 : Fin 4 → ℝ) 1)
      ∧ (∀ᵐ τ ∂((volume : Measure (Fin 4 → ℝ)).restrict (Set.Icc (0 : Fin 4 → ℝ) 1)),
          (1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (τ j)) ≠ 0)
      ∧ IntegrableOn (fun t : ℝ => besselK0 t ^ 5 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselK0 t ^ 5 * t ^ 3) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 3 * t ^ 3) (Set.Ioi 0)
      ∧ 0 < mu5 ∧ 0 < detN5
      ∧ mu5 = 15 * Real.sqrt 15 / (2 * π ^ 3) * detN5 :=
  ⟨integrableOn_mu5_integrand, ae_mu5_arg_ne_zero, integrableOn_ikm05_1, integrableOn_ikm05_3,
    integrableOn_ikm23_1', integrableOn_ikm23_3, mu5_pos, detN5_pos, mu5_eq_det⟩

/-- **RV(5) ⟺ Broadhurst's (101), with the convergence of `L(f, 4)` attached.** -/
theorem rv5_iff_bm101_full :
    Summable (fun n : ℕ => |(fCoef (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 4|) ∧ (RV5Conj ↔ BM101) :=
  ⟨summable_abs_Lf4, rv5_iff_bm101⟩

end Tower.RV5
