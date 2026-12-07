import Mathlib
import Tower.C6.Close
import Tower.C6.RungR2

/-!
# Broadhurst's Conjecture 6

`L(f, 7) = (128 π² / 6075) det M₂` (D. Broadhurst, *Feynman integrals, L-series and Kloosterman moments*,
arXiv:1604.03057, (160)–(161)), with no hypotheses.  The statement is that of `Tower/C6/Defs.lean`.

The proof has two halves, joined by Lemma QQ (`c6_of_R2_Gram`, `Tower/C6/QAsm.lean`):

* **`rungR2`** (`Tower/C6/RungR2.lean`): the quadratic relation `R₈,₂ = (128/35) det M₂` of the regularised moment,
  by the Casoratian route;
* **`rungGram`** (`Tower/C6/Close.lean`): the Gram rung `Q₀₀ = (13824/(7π)) Λ(f, 7) - (36/7) ζ(7)/π⁶`, from Lemma N,
  Theorem B′ on the line family, the two anchors at `t → 1/3` and the value of the product part at `t = 1/6`.
-/

namespace Tower.C6

open Real

/-- **Broadhurst's Conjecture 6**: `L(f, 7) = (128 π² / 6075) det M₂`, for the weight-six newform `f` of level six
(Broadhurst's (135)) and the determinant `det M₂` of the two-by-two matrix of moments of eight Bessel functions
(Broadhurst's (160)). -/
theorem c6 : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_Gram rungR2 rungGram

end Tower.C6
