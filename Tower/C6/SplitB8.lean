import Mathlib
import Tower.C6.Ladder
import Tower.C6.BoundD7
import Tower.RV6.ModAxis

/-!
# Rung B8 split into Lemma QQ and the Gram rung

`RungB8 : R₈,₂ = (216π⁵/7) Λ(f, 7)` is the conjunction of two statements about one modular number

`Q₀₀ = (π/4) FP ∫₀^∞ P(iy) A₀(y)² dy`,  `A₀(y) = ∫_y^∞ g₄(it) dt`,

where `P = -E₂(τ) + 2E₂(2τ) - 3E₂(3τ) + 6E₂(6τ)` (`Pax`) and `g₄` are the forms of part 1, and FP drops
the pure powers of `U = 1/(6y)` at the cusp `0`:

* **Lemma QQ** (`RungQQ`): `R₈,₂ = (π⁶/64) Q₀₀ + 9ζ(7)/112` (Zhou's parametrisation, Mellin–Parseval,
  one contour shift; the Bessel side);
* **the Gram rung** (`RungGram`): `Q₀₀ = (13824/(7π)) Λ(f, 7) - (36/7) ζ(7)/π⁶` (the line family of
  iterated Eisenstein integrals; the modular side).

Near `y → 0`, `P(iy) = 2/(3y²) + O(e^{-π/(3y)})` and `A₀(y) = 8U³ + C₀ + O(e^{-π/(3y)})` with
`C₀ = 4ζ(3)/π³`, so `P A₀² = ct(y) + O(y⁻⁸ e^{-π/(3y)})` with the counterterm
`ct(y) = 2/(2187 y⁸) + 4C₀/(81 y⁵) + 2C₀²/(3 y²) = (2/(3y²))(8U³ + C₀)²`, and
`∫_ε^∞ ct = 4(64U⁷/7 + 4C₀U⁴ + C₀²U)` at `U = 1/(6ε)` is a polynomial in `U` without constant term.  So the
finite part is the convergent integral `Q00` below, as `D01` is in part 1.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (g4 Pax)

/-- `ζ(3)`, from Mathlib's Riemann zeta function. -/
noncomputable def zeta3 : ℝ := (riemannZeta 3).re

/-- `C₀ = 4ζ(3)/π³`: `A₀(y) = 8U³ + C₀ + O(e^{-2πU})` at the cusp `0`, `U = 1/(6y)`. -/
noncomputable def C0 : ℝ := 4 * zeta3 / π ^ 3

/-- `A₀(y) = ∫_y^∞ g₄(it) dt`. -/
noncomputable def A0 (y : ℝ) : ℝ := ∫ t in Set.Ioi y, g4 t

/-- The counterterm `ct(y) = (2/(3y²))(8U³ + C₀)²`, `U = 1/(6y)`. -/
noncomputable def ctQ (y : ℝ) : ℝ :=
  2 / (2187 * y ^ 8) + 4 * C0 / (81 * y ^ 5) + 2 * C0 ^ 2 / (3 * y ^ 2)

/-- `Q₀₀ = (π/4) FP ∫₀^∞ P(iy) A₀(y)² dy`, as the convergent integral of `P A₀² - ct`. -/
noncomputable def Q00 : ℝ := π / 4 * ∫ y in Set.Ioi (0 : ℝ), (Pax y * A0 y ^ 2 - ctQ y)

/-- **Lemma QQ**: `R₈,₂ = (π⁶/64) Q₀₀ + 9ζ(7)/112`. -/
def RungQQ : Prop := R82 = π ^ 6 / 64 * Q00 + 9 * zeta7 / 112

/-- **The Gram rung**: `Q₀₀ = (13824/(7π)) Λ(f, 7) - (36/7) ζ(7)/π⁶`. -/
def RungGram : Prop := Q00 = 13824 / (7 * π) * Lambda7 - 36 / 7 * zeta7 / π ^ 6

/-- Lemma QQ and the Gram rung give rung B8. -/
theorem rungB8_of_QQ_Gram (hQ : RungQQ) (hG : RungGram) : RungB8 := by
  unfold RungQQ at hQ
  unfold RungGram at hG
  unfold RungB8
  have h1 : π ^ 6 / 64 * (13824 / (7 * π)) = 216 * π ^ 5 / 7 := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  have h2 : π ^ 6 / 64 * (36 / 7 / π ^ 6) = 9 / 112 := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  rw [hQ, hG]
  calc π ^ 6 / 64 * (13824 / (7 * π) * Lambda7 - 36 / 7 * zeta7 / π ^ 6) + 9 * zeta7 / 112
      = π ^ 6 / 64 * (13824 / (7 * π)) * Lambda7 - π ^ 6 / 64 * (36 / 7 / π ^ 6) * zeta7
        + 9 * zeta7 / 112 := by ring
    _ = 216 * π ^ 5 / 7 * Lambda7 := by
        rw [h1, h2]
        ring

/-- Conjecture 6 from `RungR2`, Lemma QQ and the Gram rung. -/
theorem c6_of_R2_QQ_Gram (h2 : RungR2) (hQ : RungQQ) (hG : RungGram) :
    Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_B8 h2 (rungB8_of_QQ_Gram hQ hG)

end Tower.C6
