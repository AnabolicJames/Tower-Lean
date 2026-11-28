import Mathlib
import Tower.C6.Defs

/-!
# Broadhurst's Conjecture 6: the top of the ladder

`c6_of_rungs` derives Conjecture 6,

`L(f, 7) = (128 π² / 6075) · det M₂`,

from three named propositions, the *rungs*.  **A rung is a hypothesis.**  Nothing in this file
proves a rung; what is proved is that the rungs imply the theorem.  Each rung equates quantities
defined in `Tower/C6/Defs.lean` as convergent integrals or series, and each was checked
numerically from those definitions before being stated here (mpmath at 35 digits, against the
record's independent values: residuals ≤ 2·10⁻³⁴).

| rung | statement | where in the proof |
|---|---|---|
| `RungR2` | `R₈,₂ = (128/35) det M₂` | Fresán–Sabbah–Yu's complete quadratic relations at `k = 8` |
| `RungB8` | `R₈,₂ = (216 π⁵/7) Λ(f, 7)` | Lemma QQ and the Gram identity `Q₀₀ = (13824/(7π)) Λ(f,7) - (36/7) ζ(7)/π⁶` |
| `RungD7` | `Λ(f, 7) = (45/(8π⁷)) L(f, 7)` | Mellin transform of the cusp form, `Γ(7) (2π)⁻⁷ = 45/(8π⁷)` |
-/

namespace Tower.C6

open Real

/-- The quadratic relation of Fresán–Sabbah–Yu at `k = 8`, entry of the regularised moment. -/
def RungR2 : Prop := R82 = 128 / 35 * detM2

/-- The Bessel form of Conjecture 6. -/
def RungB8 : Prop := R82 = 216 * π ^ 5 / 7 * Lambda7

/-- The Mellin transform of the cusp form is its completed `L`-value:
`Λ(f, 7) = Γ(7) (2π)⁻⁷ L(f, 7)`. -/
def RungD7 : Prop := Lambda7 = 45 / (8 * π ^ 7) * Lf7

/-- `R₈,₂ = (1215/(7π²)) L(f, 7)`. -/
theorem rungBessel_of (hB : RungB8) (hD : RungD7) : R82 = 1215 / (7 * π ^ 2) * Lf7 := by
  unfold RungB8 at hB
  unfold RungD7 at hD
  rw [hB, hD]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  first
    | (field_simp; ring)
    | field_simp

/-- **Broadhurst's Conjecture 6, conditional on the rungs.**
`L(f, 7) = (128 π² / 6075) det M₂`. -/
theorem c6_of_rungs (h2 : RungR2) (hB : RungB8) (hD : RungD7) :
    Lf7 = 128 * π ^ 2 / 6075 * detM2 := by
  have h := rungBessel_of hB hD
  unfold RungR2 at h2
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e : 1215 / (7 * π ^ 2) * Lf7 = 128 / 35 * detM2 := h.symm.trans h2
  calc Lf7 = 7 * π ^ 2 / 1215 * (1215 / (7 * π ^ 2) * Lf7) := by
          first
            | (field_simp; ring)
            | field_simp
    _ = 7 * π ^ 2 / 1215 * (128 / 35 * detM2) := by rw [e]
    _ = 128 * π ^ 2 / 6075 * detM2 := by ring

end Tower.C6
