import Mathlib
import Tower.RV6.Defs
import Tower.RV6.Ladder
import Tower.RV5.Defs

/-!
# Five steps: the declarations of `Tower/RV6/Ladder.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

/-- The random-walk representation of `μ₅`. -/
def RungA1 : Prop := mu5 = walkSide

/-- Rotation of the contour: the random-walk side is `(30/π⁴) R₅,₁`. -/
def RungA2 : Prop := walkSide = 30 / π ^ 4 * R51

/-- `μ₅ = (30/π⁴) R₅,₁`. -/
def RungA : Prop := mu5 = 30 / π ^ 4 * R51

theorem rungA_of (h1 : RungA1) (h2 : RungA2) : RungA := by
  unfold RungA1 at h1
  unfold RungA2 at h2
  unfold RungA
  exact h1.trans h2

end Tower.RV5
