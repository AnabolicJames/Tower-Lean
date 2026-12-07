import Mathlib
import Tower.C6.C6
import Tower.C6.TwInt
import Tower.C6.TwPole
import Tower.C6.QTS
import Tower.C6.BoundD7

/-!
# Conjecture 6: the statement with its convergence made explicit

In Lean a non-integrable integral and a non-summable series are `0` by convention, so the identity
`c6 : Lf7 = 128 * π ^ 2 / 6075 * detM2` alone could be read as "each side is what it claims to be, or zero".
This file states the facts that rule that reading out:

* **`integrableOn_m11`**, **`integrableOn_m12`**, **`integrableOn_m21`**, **`integrableOn_m22`**: the four integrands of
  `det M₂` are integrable on `(0, ∞)`;
* **`summable_abs_Lf7`**: the Dirichlet series `∑ a(n)/n⁷` of `L(f, 7)` converges absolutely;
* **`integrableOn_R82_integrand`**, **`R82_pos`**: the regularised moment `R₈,₂ = (10/7) ∫₀^∞ I₀² I₁ K₀⁷` is a convergent
  positive integral; hence **`detM2_pos`** (by `rungR2`) and **`Lf7_pos`** (by `c6`);
* **`c6_full`**: all of these together with `c6`.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0)

/-! ## The four moments of `det M₂` -/

/-- The integrand of `m₁₁ = ∫₀^∞ K₀⁸ t dt` is integrable. -/
theorem integrableOn_m11 : IntegrableOn (fun t : ℝ => besselK0 t ^ 8 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow twAdm_fB 1

/-- The integrand of `m₂₁ = ∫₀^∞ I₀² K₀⁶ t dt` is integrable. -/
theorem integrableOn_m21 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow twAdm_fA 1

/-- For an admissible `g`, `t ↦ g(t) t³ (1 - 2t²)` is integrable on `(0, ∞)`. -/
theorem twAdm_integrableOn_mul_cubic {g : ℝ → ℝ} (hg : TwAdm 0 g) :
    IntegrableOn (fun t : ℝ => g t * (t ^ 3 * (1 - 2 * t ^ 2))) (Set.Ioi 0) := by
  have h3 : Integrable (fun t : ℝ => g t * t ^ 3) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    twAdm_integrableOn_mul_pow hg 3
  have h5 : Integrable (fun t : ℝ => g t * t ^ 5) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    twAdm_integrableOn_mul_pow hg 5
  have h : Integrable (fun t : ℝ => g t * t ^ 3 - 2 * (g t * t ^ 5)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    h3.sub (h5.const_mul 2)
  show Integrable (fun t : ℝ => g t * (t ^ 3 * (1 - 2 * t ^ 2))) (volume.restrict (Set.Ioi (0 : ℝ)))
  refine h.congr (Filter.Eventually.of_forall (fun t => ?_))
  show g t * t ^ 3 - 2 * (g t * t ^ 5) = g t * (t ^ 3 * (1 - 2 * t ^ 2))
  ring

/-- The integrand of `m₁₂ = ∫₀^∞ K₀⁸ t³ (1 - 2t²) dt` is integrable. -/
theorem integrableOn_m12 :
    IntegrableOn (fun t : ℝ => besselK0 t ^ 8 * (t ^ 3 * (1 - 2 * t ^ 2))) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_cubic twAdm_fB

/-- The integrand of `m₂₂ = ∫₀^∞ I₀² K₀⁶ t³ (1 - 2t²) dt` is integrable. -/
theorem integrableOn_m22 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 * (t ^ 3 * (1 - 2 * t ^ 2))) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_cubic twAdm_fA

/-! ## The Dirichlet series -/

/-- **The Dirichlet series of `L(f, 7)` converges absolutely.** -/
theorem summable_abs_Lf7 : Summable fun n : ℕ => |c66 n / (n : ℝ) ^ 7| := by
  rw [← summable_nat_add_iff 1]
  refine summable_c66.congr (fun n => ?_)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 7)]

/-! ## The regularised moment, and positivity -/

theorem continuousOn_R82_integrand :
    ContinuousOn (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7) (Set.Ioi (0 : ℝ)) :=
  (((Tower.RV6.continuous_besselI0.pow 2).mul Tower.RV6.continuous_besselI1).continuousOn).mul
    (Tower.RV6.continuousOn_besselK0.pow 7)

/-- The integrand of `R₈,₂` is integrable on `(0, ∞)`. -/
theorem integrableOn_R82_integrand :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7) (Set.Ioi (0 : ℝ)) := by
  have hcont := continuousOn_R82_integrand
  have h01 : IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
      (Set.Ioc (0 : ℝ) 1) := by
    have hm : AEStronglyMeasurable
        (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine IntegrableOn.of_bound measure_Ioc_lt_top hm (Real.exp 1 ^ 2 * Tower.RV6.Bser 1 * 2470629)
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Tower.RV6.R82_integrand_pos ht.1).le]
    exact Tower.RV6.R82_integrand_le_of_le_one ht.1 ht.2
  have h1 : IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
      (Set.Ioi (1 : ℝ)) := by
    have hm : AEStronglyMeasurable
        (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hcont.mono (Set.Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))).aestronglyMeasurable
        measurableSet_Ioi
    have hb : Integrable (fun t : ℝ => (Real.exp 1 * besselK0 1) ^ 6 * Real.exp (-t))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      Integrable.const_mul (integrableOn_exp_neg_Ioi 1) ((Real.exp 1 * besselK0 1) ^ 6)
    show Integrable (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7)
      (volume.restrict (Set.Ioi (1 : ℝ)))
    refine Integrable.mono' hb hm
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    have h := Tower.RV6.R82_integrand_le ht1.le
    have hexp : Real.exp (-(2 * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have hC : 0 ≤ (Real.exp 1 * besselK0 1) ^ 6 :=
      pow_nonneg (mul_nonneg (Real.exp_pos 1).le (Tower.RV6.besselK0_nonneg 1)) 6
    rw [Real.norm_eq_abs, abs_of_nonneg (Tower.RV6.R82_integrand_pos ht0).le]
    exact le_trans h (mul_le_mul_of_nonneg_left hexp hC)
  have hu := h01.union h1
  rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hu
  exact hu

theorem R82_integral_pos :
    0 < ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 :=
    ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => (Tower.RV6.R82_integrand_pos (show (0 : ℝ) < t from ht)).le)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ => besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    exact Function.mem_support.mpr (Tower.RV6.R82_integrand_pos ht').ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn integrableOn_R82_integrand,
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **`R₈,₂ > 0`.** -/
theorem R82_pos : 0 < R82 := by
  unfold R82
  exact mul_pos (by norm_num) R82_integral_pos

/-- **`det M₂ > 0`**, from `rungR2` and `R₈,₂ > 0`. -/
theorem detM2_pos : 0 < detM2 := by
  have h : R82 = 128 / 35 * detM2 := rungR2
  have hR := R82_pos
  linarith

/-- **`L(f, 7) > 0`**, from the theorem and `det M₂ > 0`. -/
theorem Lf7_pos : 0 < Lf7 := by
  rw [c6]
  exact mul_pos (by positivity) detM2_pos

/-- **Conjecture 6 with its convergence explicit**: the four integrands of `det M₂` are integrable on `(0, ∞)`, the
Dirichlet series of `L(f, 7)` converges absolutely, both sides are positive, and
`L(f, 7) = (128 π² / 6075) det M₂`. -/
theorem c6_full :
    IntegrableOn (fun t : ℝ => besselK0 t ^ 8 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselK0 t ^ 8 * (t ^ 3 * (1 - 2 * t ^ 2))) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 * (t ^ 3 * (1 - 2 * t ^ 2))) (Set.Ioi 0)
      ∧ Summable (fun n : ℕ => |c66 n / (n : ℝ) ^ 7|)
      ∧ 0 < detM2 ∧ 0 < Lf7
      ∧ Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  ⟨integrableOn_m11, integrableOn_m12, integrableOn_m21, integrableOn_m22, summable_abs_Lf7, detM2_pos,
    Lf7_pos, c6⟩

end Tower.C6
