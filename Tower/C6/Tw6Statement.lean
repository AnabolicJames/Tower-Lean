import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselR
import Tower.C6.TwMellin
import Tower.C6.Tw6Det
import Tower.C6.TwInt
import Tower.RV6.Statement

/-!
# The six-Bessel determinant: the statement with its convergence made explicit

`bm6_det : detN6 = 27/(4π²) L(f, 5)` (`Tw6Det.lean`) is an identity between Lean integrals and a Lean series, and Lean
gives a divergent integral or series the value `0`.  Here:

* the four moments in `detN6` have integrable integrands and are positive (`integrableOn_ikm06_1` … `ikm24_3_pos`);
* **`detN6_pos`**, and **`bm6_det_full`**: all of this together with the absolute convergence of the series of
  `L(f, 5)`, its positivity and the identity.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselK0)

theorem pos_K6 (t : ℝ) (ht : 0 < t) : 0 < besselK0 t ^ 6 := pow_pos (Tower.RV6.besselK0_pos ht) 6

theorem pos_I2K4 (t : ℝ) (ht : 0 < t) : 0 < besselI0 t ^ 2 * besselK0 t ^ 4 :=
  mul_pos (pow_pos (Tower.RV6.besselI0_pos t) 2) (pow_pos (Tower.RV6.besselK0_pos ht) 4)

theorem integrableOn_ikm06_1 :
    IntegrableOn (fun t : ℝ => besselK0 t ^ 6 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow t6Adm_fB 1
theorem integrableOn_ikm06_3 :
    IntegrableOn (fun t : ℝ => besselK0 t ^ 6 * t ^ 3) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_pow t6Adm_fB 3
theorem integrableOn_ikm24_1 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 * t) (Set.Ioi 0) := by
  simpa using twAdm_integrableOn_mul_pow t6Adm_fA 1
theorem integrableOn_ikm24_3 :
    IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 * t ^ 3) (Set.Ioi 0) :=
  twAdm_integrableOn_mul_pow t6Adm_fA 3

theorem ikm06_1_pos : 0 < ikm06_1 := by
  simpa [ikm06_1] using twAdm_integral_mul_pow_pos t6Adm_fB pos_K6 1
theorem ikm06_3_pos : 0 < ikm06_3 := twAdm_integral_mul_pow_pos t6Adm_fB pos_K6 3
theorem ikm24_1_pos : 0 < ikm24_1 := by
  simpa [ikm24_1] using twAdm_integral_mul_pow_pos t6Adm_fA pos_I2K4 1
theorem ikm24_3_pos : 0 < ikm24_3 := twAdm_integral_mul_pow_pos t6Adm_fA pos_I2K4 3

/-- `detN6 > 0`, from `bm6_det` and `L(f, 5) > 0`. -/
theorem detN6_pos : 0 < detN6 := by
  rw [bm6_det]
  exact mul_pos (by positivity) Tower.RV6.Lf5_pos

/-- **The six-Bessel determinant formula with its convergence explicit.** -/
theorem bm6_det_full :
    IntegrableOn (fun t : ℝ => besselK0 t ^ 6 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselK0 t ^ 6 * t ^ 3) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 * t) (Set.Ioi 0)
      ∧ IntegrableOn (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 * t ^ 3) (Set.Ioi 0)
      ∧ Summable (fun n : ℕ => |(Tower.RV6.aCoeff n : ℝ) / (n : ℝ) ^ 5|)
      ∧ 0 < detN6 ∧ 0 < Tower.RV6.Lf5
      ∧ detN6 = 27 / (4 * π ^ 2) * Tower.RV6.Lf5 :=
  ⟨integrableOn_ikm06_1, integrableOn_ikm06_3, integrableOn_ikm24_1, integrableOn_ikm24_3,
    Tower.RV6.summable_abs_Lf5, detN6_pos, Tower.RV6.Lf5_pos, bm6_det⟩

end Tower.C6
