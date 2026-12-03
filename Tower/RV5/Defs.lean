import Mathlib
import Tower.RV6.Defs

/-!
# The five-step Mahler measure: objects

`μ₅ = m(1 + x₁ + x₂ + x₃ + x₄)`, the random-walk side, and the regularised Bessel moment
`R₅,₁ = FP ∫ I₀ K₀⁴ dt/t`, in its convergent form `(7/5) ∫₀^∞ I₀ I₁ K₀⁵ dt`.

The Bessel functions are those of `Tower/RV6/Defs.lean`.  All integrals are Bochner integrals.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselI0 besselI1 besselJ0 besselK0)

/-- `μ₅ = m(1 + x₁ + ⋯ + x₄)`: the average of `log |1 + e(t₁) + ⋯ + e(t₄)|` over the torus
`[0, 1]⁴`, `e(t) = exp(2πit)`. -/
noncomputable def mu5 : ℝ :=
  ∫ t in Set.Icc (0 : Fin 4 → ℝ) 1,
    Real.log ‖(1 : ℂ) + ∑ j, Complex.exp (2 * π * Complex.I * (t j))‖

/-- The regularised Bessel moment `R₅,₁ = FP ∫ I₀ K₀⁴ dt/t`, in its convergent form
`(7/5) ∫₀^∞ I₀ I₁ K₀⁵ dt`. -/
noncomputable def R51 : ℝ :=
  7 / 5 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5

/-- The random-walk side: `log 2 + ∫₀^∞ (e^{-t} - J₀(t)⁵) dt/t`. -/
noncomputable def walkSide : ℝ :=
  Real.log 2 + ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - besselJ0 t ^ 5) / t

end Tower.RV5
