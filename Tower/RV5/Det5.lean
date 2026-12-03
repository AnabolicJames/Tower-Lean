import Mathlib
import Tower.RV6.Defs
import Tower.RV5.Defs
import Tower.RV5.Tw5Quad

/-!
# Five Bessel factors: the conjecture of Rodriguez Villegas as a statement about moments

`Tw5Quad.lean` proves `mu5_eq_quad`: `μ₅ = (1/(4π⁴)) Q₅`, with the symmetric form

`Q₅ = 104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3))`.

This file is arithmetic on top of it.

* **`rv5_iff_quad`** (no hypotheses): for every real `L`,
  `μ₅ = 6 (√15/(2π))⁵ L  ↔  Q₅ = (675 √15/(4π)) L`.
  With `L = L(f, 4)`, `f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`, the left side is the conjecture of Rodriguez Villegas for
  `m(1 + x₁ + x₂ + x₃ + x₄)`.  The L-value is not defined in this file: the statement is for an arbitrary real number.

* The determinant of Zhou (arXiv:1711.01829, Theorem 1.3, (1.9)) and of Broadhurst (arXiv:1604.03057, (101)) is
  `detN5 = IKM(0,5;1) IKM(2,3;3) - IKM(0,5;3) IKM(2,3;1)`, with the row `I₀²K₀³` in place of `I₀K₀⁴`.  Two statements
  about that row enter here as hypotheses; both are theorems of later files, which import this one:
  - `Quad23`: `104 IKM(2,3;1) IKM(1,4;1) = 225 (IKM(2,3;3) IKM(1,4;1) + IKM(2,3;1) IKM(1,4;3))`
    (the Casoratian relation of the pair `I₀²K₀³`, `I₀K₀⁴`): `quad23` in `Tw5Quad23.lean`.
  - `SumRule5`: `IKM(1,4;1) = (2π/√15) IKM(2,3;1)`: `sumRule5` in `Tw5Quad2.lean`, from `quad23` and the relations
    of the two diagonal pairs (`quad11`, `quad22`).  On paper the two moments are known in closed form
    (Bailey–Borwein–Broadhurst–Glasser, J. Phys. A 41 (2008), for `IKM(2,3;1)`; Zhou, arXiv:1706.08308, §3, for
    `IKM(1,4;1)`); the closed forms are not used and not proved here.
  The results with no hypotheses are `r51_eq_det`, `mu5_eq_det`, `rv5_iff_det` in `Tw5Quad2.lean`.
  Under them, and `IKM(2,3;1) ≠ 0`:
  **`r51_eq_det_of`**: `R₅,₁ = (√15 π/4) detN5`, **`mu5_eq_det_of`**: `μ₅ = (15√15/(2π³)) detN5` (Zhou's (1.9)), and
  **`rv5_iff_det_of`**: `μ₅ = 6 (√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L` (Broadhurst's (101) for `L = L(f, 4)`).
-/

namespace Tower.RV5

open Real MeasureTheory
open Tower.RV6 (besselI0 besselK0)

/-- The symmetric form of `r51_eq_quad`. -/
noncomputable def quad5 : ℝ :=
  104 * ikm14_1 * ikm05_1 - 225 * (ikm14_3 * ikm05_1 + ikm14_1 * ikm05_3)

theorem mu5_eq_quad5 : mu5 = 1 / (4 * π ^ 4) * quad5 := mu5_eq_quad

theorem sqrt15_pow_five : Real.sqrt 15 ^ 5 = 225 * Real.sqrt 15 := by
  have h2 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 15 ^ 5 = (Real.sqrt 15 ^ 2) ^ 2 * Real.sqrt 15 := by ring
    _ = 225 * Real.sqrt 15 := by rw [h2]; norm_num

/-- `4π⁴ · 6 (√15/(2π))⁵ = 675 √15/(4π)`. -/
theorem rv5_const : 4 * π ^ 4 * (6 * (Real.sqrt 15 / (2 * π)) ^ 5) = 675 * Real.sqrt 15 / (4 * π) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  rw [div_pow, sqrt15_pow_five]
  field_simp
  ring

/-- **The conjecture of Rodriguez Villegas for five steps, as a statement about four Bessel moments.**
For every real `L`: `μ₅ = 6 (√15/(2π))⁵ L ↔ Q₅ = (675 √15/(4π)) L`. -/
theorem rv5_iff_quad (L : ℝ) :
    mu5 = 6 * (Real.sqrt 15 / (2 * π)) ^ 5 * L ↔ quad5 = 675 * Real.sqrt 15 / (4 * π) * L := by
  have hp : (4 * π ^ 4 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 Real.pi_ne_zero)
  have hq : quad5 = 4 * π ^ 4 * mu5 := by
    rw [mu5_eq_quad5]
    field_simp
  constructor
  · intro h
    rw [hq, h, ← rv5_const]
    ring
  · intro h
    have h1 : 4 * π ^ 4 * mu5 = 4 * π ^ 4 * (6 * (Real.sqrt 15 / (2 * π)) ^ 5 * L) := by
      rw [← hq, h, ← rv5_const]
      ring
    exact mul_left_cancel₀ hp h1

/-! ## The determinant, under two hypotheses on the row `I₀² K₀³` -/

/-- `IKM(2,3;1) = ∫₀^∞ I₀² K₀³ t dt`. -/
noncomputable def ikm23_1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 3 * t

/-- `IKM(2,3;3) = ∫₀^∞ I₀² K₀³ t³ dt`. -/
noncomputable def ikm23_3 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 3 * t ^ 3

/-- The determinant of Zhou's (1.9) and Broadhurst's (101): `IKM(0,5;1) IKM(2,3;3) - IKM(0,5;3) IKM(2,3;1)`. -/
noncomputable def detN5 : ℝ := ikm05_1 * ikm23_3 - ikm05_3 * ikm23_1

/-- The Casoratian relation of the pair `I₀²K₀³`, `I₀K₀⁴` at `s = 0`.  Proved in `Tw5Quad23.lean` (`quad23`). -/
def Quad23 : Prop :=
  104 * ikm23_1 * ikm14_1 = 225 * (ikm23_3 * ikm14_1 + ikm23_1 * ikm14_3)

/-- The sum rule `∫ I₀K₀⁴ t dt = (2π/√15) ∫ I₀²K₀³ t dt`.  Proved in `Tw5Quad2.lean` (`sumRule5`). -/
def SumRule5 : Prop := ikm14_1 = 2 * π / Real.sqrt 15 * ikm23_1

/-- **Zhou's determinant for `R₅,₁`, from `Quad23` and `SumRule5`.** -/
theorem r51_eq_det_of (hS : Quad23) (hB : SumRule5) (h0 : ikm23_1 ≠ 0) :
    R51 = Real.sqrt 15 * π / 4 * detN5 := by
  have hq0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq2 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hB' : Real.sqrt 15 * ikm14_1 = 2 * π * ikm23_1 := by
    unfold SumRule5 at hB
    rw [hB]
    field_simp
  have hQ := r51_eq_quad
  unfold Quad23 at hS
  have key : Real.sqrt 15 * (ikm23_1 * R51)
      = Real.sqrt 15 * (ikm23_1 * (Real.sqrt 15 * π / 4 * detN5)) := by
    unfold detN5
    linear_combination (Real.sqrt 15 * ikm23_1 / 120) * hQ + (Real.sqrt 15 * ikm05_1 / 120) * hS
      + (15 / 8 * (ikm05_1 * ikm23_3 - ikm05_3 * ikm23_1)) * hB'
      - (ikm23_1 * π * (ikm05_1 * ikm23_3 - ikm05_3 * ikm23_1) / 4) * hq2
  exact mul_left_cancel₀ h0 (mul_left_cancel₀ hq0 key)

/-- **Zhou's (1.9), from `Quad23` and `SumRule5`**: `μ₅ = (15√15/(2π³)) detN5`. -/
theorem mu5_eq_det_of (hS : Quad23) (hB : SumRule5) (h0 : ikm23_1 ≠ 0) :
    mu5 = 15 * Real.sqrt 15 / (2 * π ^ 3) * detN5 := by
  have h1 : mu5 = 30 / π ^ 4 * R51 := rungA
  have hp : π ≠ 0 := Real.pi_ne_zero
  rw [h1, r51_eq_det_of hS hB h0]
  field_simp
  ring

/-- **The conjecture of Rodriguez Villegas for five steps and Broadhurst's determinant (101)**, from `Quad23` and
`SumRule5`: for every real `L`, `μ₅ = 6 (√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`. -/
theorem rv5_iff_det_of (hS : Quad23) (hB : SumRule5) (h0 : ikm23_1 ≠ 0) (L : ℝ) :
    mu5 = 6 * (Real.sqrt 15 / (2 * π)) ^ 5 * L ↔ detN5 = 45 / (8 * π ^ 2) * L := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have hq0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq2 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
  have hc : (15 * Real.sqrt 15 / (2 * π ^ 3) : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hq0) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp))
  have e : 6 * (Real.sqrt 15 / (2 * π)) ^ 5 = 15 * Real.sqrt 15 / (2 * π ^ 3) * (45 / (8 * π ^ 2)) := by
    rw [div_pow, sqrt15_pow_five]
    field_simp
    ring
  rw [mu5_eq_det_of hS hB h0, e]
  constructor
  · intro h
    have h1 : 15 * Real.sqrt 15 / (2 * π ^ 3) * detN5
        = 15 * Real.sqrt 15 / (2 * π ^ 3) * (45 / (8 * π ^ 2) * L) := by
      rw [h]
      ring
    exact mul_left_cancel₀ hc h1
  · intro h
    rw [h]
    ring

end Tower.RV5
