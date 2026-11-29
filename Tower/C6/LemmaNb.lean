import Mathlib
import Tower.C6.RegLin
import Tower.C6.LemmaNa

/-!
# The Gram rung, step G5 (part 5b): C1a and Lemma N

Written by `tools/gen_lemma_nb.py`.  `fL t` is the integral member of the admissible line family as a combination of 71
regularised words in the real line letters (`lE k x` for even `k`, `lO k x` for odd `k`, at `x = t, 2t, 3t, 0`), with the
coefficients `φ_w s_w` (`s_w = -1` for three even weights, `+1` for two odd ones).  At `t = 1/6` the 39 words outside the
pattern `(2, 4, 4)` contain an odd letter at `x = 1/2` and vanish (`RI3_lO_half_left`, ...), and the 32 others are the
expansion of `RI₃(P, g₄, g₄)` (`RI3_Pax_g4_g4_expand`): **`fL_one_sixth`** (C1a).  With `RI3_Pax_g4_g4`, **`lemmaN`**:
`Q₀₀ = (π/2) f_L(1/6)`.
-/

namespace Tower.C6

open Real

/-- The integral member `f_L(t)`: 71 regularised words in the real line letters. -/
noncomputable def fL (t : ℝ) : ℝ :=
  221184 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 t)
  - 221184 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 (2 * t))
  + 73728 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 (3 * t))
  + 6144 * RI3 (lE 2 t) (lE 4 0) (lE 4 0)
  - 18432 * RI3 (lE 2 t) (lE 4 0) (lE 4 t)
  + 18432 * RI3 (lE 2 t) (lE 4 0) (lE 4 (2 * t))
  - 6144 * RI3 (lE 2 t) (lE 4 0) (lE 4 (3 * t))
  - 18432 * RI3 (lE 2 t) (lE 4 t) (lE 4 0)
  + 55296 * RI3 (lE 2 t) (lE 4 t) (lE 4 t)
  - 55296 * RI3 (lE 2 t) (lE 4 t) (lE 4 (2 * t))
  + 18432 * RI3 (lE 2 t) (lE 4 t) (lE 4 (3 * t))
  + 18432 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 0)
  - 55296 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 t)
  + 55296 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 (2 * t))
  - 18432 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 (3 * t))
  - 6144 * RI3 (lE 2 t) (lE 4 (3 * t)) (lE 4 0)
  + 18432 * RI3 (lE 2 t) (lE 4 (3 * t)) (lE 4 t)
  - 18432 * RI3 (lE 2 t) (lE 4 (3 * t)) (lE 4 (2 * t))
  + 6144 * RI3 (lE 2 t) (lE 4 (3 * t)) (lE 4 (3 * t))
  + 221184 * RI3 (lE 2 t) (lO 5 t) (lO 3 (3 * t))
  - 221184 * RI3 (lE 2 t) (lO 5 (2 * t)) (lO 3 (3 * t))
  + 73728 * RI3 (lE 2 t) (lO 5 (3 * t)) (lO 3 (3 * t))
  - 110592 * RI3 (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 t)
  - 110592 * RI3 (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 (2 * t))
  + 6144 * RI3 (lE 2 (3 * t)) (lE 4 0) (lE 4 0)
  - 18432 * RI3 (lE 2 (3 * t)) (lE 4 0) (lE 4 t)
  + 18432 * RI3 (lE 2 (3 * t)) (lE 4 0) (lE 4 (2 * t))
  - 6144 * RI3 (lE 2 (3 * t)) (lE 4 0) (lE 4 (3 * t))
  - 18432 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 0)
  + 55296 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 t)
  - 55296 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 (2 * t))
  + 18432 * RI3 (lE 2 (3 * t)) (lE 4 t) (lE 4 (3 * t))
  + 18432 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 0)
  - 55296 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 t)
  + 55296 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 (2 * t))
  - 18432 * RI3 (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 (3 * t))
  - 6144 * RI3 (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 0)
  + 18432 * RI3 (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 t)
  - 18432 * RI3 (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 (2 * t))
  + 6144 * RI3 (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 (3 * t))
  - 110592 * RI3 (lE 2 (3 * t)) (lO 5 t) (lO 3 (3 * t))
  - 110592 * RI3 (lE 2 (3 * t)) (lO 5 (2 * t)) (lO 3 (3 * t))
  - 614400 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 0)
  + 516096 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 t)
  + 147456 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 (2 * t))
  - 49152 * RI3 (lO 3 t) (lO 3 (3 * t)) (lE 4 (3 * t))
  - 589824 * RI3 (lO 3 t) (lE 4 0) (lO 3 (3 * t))
  + 516096 * RI3 (lO 3 t) (lE 4 t) (lO 3 (3 * t))
  + 147456 * RI3 (lO 3 t) (lE 4 (2 * t)) (lO 3 (3 * t))
  - 73728 * RI3 (lO 3 t) (lE 4 (3 * t)) (lO 3 (3 * t))
  - 24576 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 0)
  + 73728 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 t)
  - 73728 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))
  + 24576 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 (3 * t))
  + 73728 * RI3 (lO 3 (2 * t)) (lE 4 0) (lO 3 (3 * t))
  + 73728 * RI3 (lO 3 (2 * t)) (lE 4 t) (lO 3 (3 * t))
  - 73728 * RI3 (lO 3 (2 * t)) (lE 4 (2 * t)) (lO 3 (3 * t))
  - 73728 * RI3 (lO 3 (2 * t)) (lE 4 (3 * t)) (lO 3 (3 * t))
  + 221184 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 t)
  - 221184 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 (2 * t))
  + 73728 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 (3 * t))
  - 110592 * RI3 (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 t)
  - 110592 * RI3 (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 (2 * t))
  - 626688 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 0)
  + 552960 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 t)
  + 110592 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 (2 * t))
  - 36864 * RI3 (lO 3 (3 * t)) (lO 3 t) (lE 4 (3 * t))
  + 147456 * RI3 (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 t)
  + 184320 * RI3 (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))
  - 110592 * RI3 (lO 5 t) (lE 2 (3 * t)) (lO 3 (3 * t))
  - 110592 * RI3 (lO 5 (2 * t)) (lE 2 (3 * t)) (lO 3 (3 * t))

/-- `RI₃(P, g₄, g₄)` in the letters: `P = 24 (lE₂(1/6) + lE₂(1/2))`,
`g₄ = -48 lE₄(1/6) + 48 lE₄(1/3) - 16 lE₄(1/2) + 16 lE₄(0)`. -/
theorem RI3_Pax_g4_g4_expand : RI3 RV6.Pax RV6.g4 RV6.g4 =
    55296 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 6)) (lE 4 (1 / 6))
    - 55296 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 6)) (lE 4 (1 / 3))
    + 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 6)) (lE 4 (1 / 2))
    - 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 6)) (lE 4 0)
    - 55296 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 3)) (lE 4 (1 / 6))
    + 55296 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 3)) (lE 4 (1 / 3))
    - 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 3)) (lE 4 (1 / 2))
    + 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 3)) (lE 4 0)
    + 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 2)) (lE 4 (1 / 6))
    - 18432 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 2)) (lE 4 (1 / 3))
    + 6144 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 2)) (lE 4 (1 / 2))
    - 6144 * RI3 (lE 2 (1 / 6)) (lE 4 (1 / 2)) (lE 4 0)
    - 18432 * RI3 (lE 2 (1 / 6)) (lE 4 0) (lE 4 (1 / 6))
    + 18432 * RI3 (lE 2 (1 / 6)) (lE 4 0) (lE 4 (1 / 3))
    - 6144 * RI3 (lE 2 (1 / 6)) (lE 4 0) (lE 4 (1 / 2))
    + 6144 * RI3 (lE 2 (1 / 6)) (lE 4 0) (lE 4 0)
    + 55296 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 6)) (lE 4 (1 / 6))
    - 55296 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 6)) (lE 4 (1 / 3))
    + 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 6)) (lE 4 (1 / 2))
    - 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 6)) (lE 4 0)
    - 55296 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 3)) (lE 4 (1 / 6))
    + 55296 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 3)) (lE 4 (1 / 3))
    - 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 3)) (lE 4 (1 / 2))
    + 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 3)) (lE 4 0)
    + 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 2)) (lE 4 (1 / 6))
    - 18432 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 2)) (lE 4 (1 / 3))
    + 6144 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 2)) (lE 4 (1 / 2))
    - 6144 * RI3 (lE 2 (1 / 2)) (lE 4 (1 / 2)) (lE 4 0)
    - 18432 * RI3 (lE 2 (1 / 2)) (lE 4 0) (lE 4 (1 / 6))
    + 18432 * RI3 (lE 2 (1 / 2)) (lE 4 0) (lE 4 (1 / 3))
    - 6144 * RI3 (lE 2 (1 / 2)) (lE 4 0) (lE 4 (1 / 2))
    + 6144 * RI3 (lE 2 (1 / 2)) (lE 4 0) (lE 4 0) := by
  have hp1 : IsLetter (lE 2 (1 / 6)) := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 6) (by norm_num) (by norm_num)
  have hp2 : IsLetter (lE 2 (1 / 2)) := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 2) (by norm_num) (by norm_num)
  have he4 : Even 4 := ⟨2, rfl⟩
  have hq1 : IsLetter (lE 4 (1 / 6)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 6) (by norm_num) (by norm_num)
  have hq2 : IsLetter (lE 4 (1 / 3)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 3) (by norm_num) (by norm_num)
  have hq3 : IsLetter (lE 4 (1 / 2)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 2) (by norm_num) (by norm_num)
  have hq4 : IsLetter (lE 4 0) := isLetter_lE_four_zero
  have hG := (((hq1.const_mul (-48)).add (hq2.const_mul 48)).add (hq3.const_mul (-16))).add (hq4.const_mul 16)
  have e : RI3 RV6.Pax RV6.g4 RV6.g4 = RI3 (fun y => 24 * lE 2 (1 / 6) y + 24 * lE 2 (1 / 2) y)
      (fun y => -48 * lE 4 (1 / 6) y + 48 * lE 4 (1 / 3) y + -16 * lE 4 (1 / 2) y + 16 * lE 4 0 y)
      (fun y => -48 * lE 4 (1 / 6) y + 48 * lE 4 (1 / 3) y + -16 * lE 4 (1 / 2) y + 16 * lE 4 0 y) :=
    RI3_congr (fun y hy => by rw [Pax_eq_lE hy]; ring) (fun y hy => by rw [g4_eq_lE hy]; ring)
      (fun y hy => by rw [g4_eq_lE hy]; ring)
  rw [e, RI3_lin2_left hp1 hp2 hG hG,
    RI3_lin4_mid hp1 hq1 hq2 hq3 hq4 hG,
    RI3_lin4_mid hp2 hq1 hq2 hq3 hq4 hG,
    RI3_lin4_right hp1 hq1 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp1 hq2 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp1 hq3 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp1 hq4 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp2 hq1 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp2 hq2 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp2 hq3 hq1 hq2 hq3 hq4,
    RI3_lin4_right hp2 hq4 hq1 hq2 hq3 hq4]
  ring

/-- **C1a**: `f_L(1/6) = RI₃(P, g₄, g₄)`. -/
theorem fL_one_sixth : fL (1 / 6) = RI3 RV6.Pax RV6.g4 RV6.g4 := by
  rw [RI3_Pax_g4_g4_expand]
  unfold fL
  rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num, show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]
  simp only [RI3_lO_half_left, RI3_lO_half_mid, RI3_lO_half_right]
  ring

/-- **Lemma N**: `Q₀₀ = (π/2) f_L(1/6)`. -/
theorem lemmaN : Q00 = π / 2 * fL (1 / 6) := by
  rw [fL_one_sixth, RI3_Pax_g4_g4]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  first
    | ring1
    | (field_simp; ring1)
    | (field_simp; done)

end Tower.C6
