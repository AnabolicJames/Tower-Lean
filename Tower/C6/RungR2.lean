import Mathlib
import Tower.C6.Defs
import Tower.C6.Ladder
import Tower.C6.QAsm
import Tower.C6.TwMax
import Tower.C6.TwPole

/-!
# `RungR2` is proved: `R₈,₂ = (128/35) det M₂`

`RungR2` was the last hypothesis of the Bessel side of Conjecture 6 that the repository only cited
(Fresán–Sabbah–Yu's quadratic relations at `k = 8`, specialised with Deligne's determinant and the
Tate twist).  This file proves it from the definitions, by the Casoratian route:

* `TwCas8.lean`: the Mellin recurrence of eight Bessel factors is anti-self-adjoint, so the Casoratian `C(s)` of
  two solutions changes by a multiple of the recurrences under `s ↦ s + 2` (algebra);
* `TwMax.lean`: under the hypotheses `TwHyp` on two functions `A`, `B` (recurrence, analyticity and boundedness on
  strips, a pole of the stated form at `0`), periodicity and the maximum modulus principle give
  `tw_R2_abstract : Ar 0 = (128/35) (B 2 (A 4 - 2 A 6) - (B 4 - 2 B 6) A 2)`;
* `TwBessel.lean`, `TwMellin.lean`, `TwLadder.lean`, `TwPole.lean`: the Mellin transforms `twA`, `twB` of `I₀² K₀⁶`,
  `K₀⁸` satisfy `TwHyp` with regular parts `twAr`, `twBr` and `κ = a₀ = log 2 + eulerW`
  (**`twHyp_bessel`**), and `twAr 0 = R₈,₂`.

The values `twA 2, twA 4 - 2 twA 6, twB 2, twB 4 - 2 twB 6` are the entries `m₂₁, m₂₂, m₁₁, m₁₂` of
`Tower/C6/Defs.lean`, so `tw_R2_abstract twHyp_bessel` is **`rungR2 : RungR2`**.  With `c6_of_R2_Gram`
(`QAsm.lean`):

**`c6_of_Gram : RungGram → L(f, 7) = (128π²/6075) det M₂`**.  Conjecture 6 in Lean now rests on the Gram rung
`Q₀₀ = (13824/(7π)) Λ(f,7) - (36/7) ζ(7)/π⁶` only.

Nothing here uses the cited theory: no period matrices, no Deligne determinant, no Tate twist.  The proof is
real and complex analysis of Mathlib plus the repository's Bessel library.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0)

/-- **The Mellin transforms of `I₀² K₀⁶` and `K₀⁸` satisfy the hypotheses of `TwMax.lean`.** -/
theorem twHyp_bessel : TwHyp twA twB twAr twBr (twKap : ℂ) where
  diffA := twAdm_fA.differentiableOn
  diffB := twAdm_fB.differentiableOn
  bddA := twAdm_fA.bdd_strip
  bddB := twAdm_fB.bdd_strip
  recA := fun _ hs => twRec_twA hs
  recB := fun _ hs => twRec_twB hs
  diffAr := twAdm_regA.differentiableOn
  diffBr := twAdm_regB.differentiableOn
  poleA := fun _ hs => twA_pole hs
  poleB := fun _ hs => twB_pole hs

/-- `A(2) = m₂₁`. -/
theorem twA_two : twA 2 = ((m21 : ℝ) : ℂ) := twM_two _

/-- `A(4) - 2 A(6) = m₂₂`. -/
theorem twA_four_sub_six : twA 4 - 2 * twA 6 = ((m22 : ℝ) : ℂ) := twM_four_sub_six twAdm_fA

/-- `B(2) = m₁₁`. -/
theorem twB_two : twB 2 = ((m11 : ℝ) : ℂ) := twM_two _

/-- `B(4) - 2 B(6) = m₁₂`. -/
theorem twB_four_sub_six : twB 4 - 2 * twB 6 = ((m12 : ℝ) : ℂ) := twM_four_sub_six twAdm_fB

/-- **`RungR2`: `R₈,₂ = (128/35) det M₂`.**  The quadratic relation of Fresán–Sabbah–Yu at `k = 8`, entry of the
regularised moment, proved from the definitions. -/
theorem rungR2 : RungR2 := by
  have h := tw_R2_abstract twHyp_bessel
  rw [twAr_zero, twA_two, twA_four_sub_six, twB_two, twB_four_sub_six] at h
  have h2 : ((R82 : ℝ) : ℂ) = ((128 / 35 * (m11 * m22 - m12 * m21) : ℝ) : ℂ) := by
    push_cast
    exact h
  unfold RungR2 detM2
  exact Complex.ofReal_injective h2

/-- **Conjecture 6 from the Gram rung alone**: `L(f, 7) = (128π²/6075) det M₂`. -/
theorem c6_of_Gram (hG : RungGram) : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_Gram rungR2 hG

end Tower.C6
