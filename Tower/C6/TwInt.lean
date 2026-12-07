import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselR
import Tower.C6.TwMellin

/-!
# Integrability and positivity of the moments of an admissible function

For `g` in the class `TwAdm 0` (`TwMellin.lean`): **`twAdm_integrableOn_mul_pow`**, `t ↦ g(t) tᵏ` is integrable on
`(0, ∞)` for every `k : ℕ`; **`twAdm_integral_mul_pow_pos`**, the integral is positive when `g > 0` on `(0, ∞)`.
Used to state the Bessel-moment identities with their convergence explicit.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselK0)

theorem twAdm_integrableOn_mul_pow {g : ℝ → ℝ} (hg : TwAdm 0 g) (k : ℕ) :
    IntegrableOn (fun t : ℝ => g t * t ^ k) (Set.Ioi 0) := by
  have hs : (0 : ℝ) < ((k : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have h := hg.mellinConvergent hs
  have hc : IntegrableOn (fun t : ℝ => ((g t * t ^ k : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    have e : (k : ℂ) + 1 - 1 = (k : ℂ) := by ring
    show (t : ℂ) ^ ((k : ℂ) + 1 - 1) • ((g t : ℝ) : ℂ) = ((g t * t ^ k : ℝ) : ℂ)
    rw [e, Complex.cpow_natCast, smul_eq_mul]
    push_cast
    ring
  refine IntegrableOn.congr_fun hc.re (fun t _ => ?_) measurableSet_Ioi
  show (((g t * t ^ k : ℝ) : ℂ)).re = g t * t ^ k
  exact Complex.ofReal_re _

theorem twAdm_integral_mul_pow_pos {g : ℝ → ℝ} (hg : TwAdm 0 g) (hpos : ∀ t : ℝ, 0 < t → 0 < g t)
    (k : ℕ) : 0 < ∫ t in Set.Ioi (0 : ℝ), g t * t ^ k := by
  have hp : ∀ t : ℝ, 0 < t → 0 < g t * t ^ k := fun t ht => mul_pos (hpos t ht) (pow_pos ht k)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun t : ℝ => g t * t ^ k :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hp t ht).le)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ => g t * t ^ k) :=
    fun t ht => Function.mem_support.mpr (hp t ht).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (twAdm_integrableOn_mul_pow hg k),
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

end Tower.C6
