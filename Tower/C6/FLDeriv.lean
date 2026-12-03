import Mathlib
import Tower.C6.LemmaNb
import Tower.C6.LetterIBP

/-!
# The Gram rung, step 8 (part 2): the derivative of `f_L`

Written by `tools/gen_fl_deriv.py`.  For `0 < t < 1/3` the 71 words of `fL` are differentiable at `t`
(`word_hasDerivAt`: Leibniz rule, heat equation, integration by parts), and **`hasDerivAt_fL`**: `fL` has derivative
`fLd t`, a combination of two-letter words whose letters are line letters and products of a line letter with a primitive
(`lO 1 x - cone x`, `-lE 2 x`, `lO 3 x`, `-lE 4 x`).  `fLd` is the sum over the words of `dW c₁ c₂ c₃ b₃ u₁ u₂ u₃ L₁ L₂ L₃`,
the expression of `word_hasDerivAt`; a letter at the argument `0` is a constant slot (`c = 0`, `u = 0`).
-/

namespace Tower.C6

open Real

/-- The derivative of a word with three slots (the expression of `word_hasDerivAt`):
`c₁ RI₂(u₁ L₂, L₃) + c₂ (RI₂(L₁, u₂ L₃) - RI₂(L₁ u₂, L₃)) + c₃ (b₃ RI₂(L₁, L₂) - RI₂(L₁, L₂ u₃))`. -/
noncomputable def dW (c1 c2 c3 b3 : ℝ) (u1 u2 u3 L1 L2 L3 : ℝ → ℝ) : ℝ :=
  c1 * RI2 (fun y => u1 y * L2 y) L3
    + c2 * (RI2 L1 (fun y => u2 y * L3 y) - RI2 (fun y => L1 y * u2 y) L3)
    + c3 * (b3 * RI2 L1 L2 - RI2 L1 (fun y => L2 y * u3 y))

theorem word_hasDerivAt' {t c1 c2 c3 b1 b2 b3 : ℝ} {F1 F2 F3 : ℝ → ℝ → ℝ} {u1 u2 u3 : ℝ → ℝ}
    (h1 : Slot t F1 c1 u1 b1) (h2 : Slot t F2 c2 u2 b2) (h3 : Slot t F3 c3 u3 b3) :
    HasDerivAt (fun s => RI3 (F1 s) (F2 s) (F3 s)) (dW c1 c2 c3 b3 u1 u2 u3 (F1 t) (F2 t) (F3 t)) t :=
  word_hasDerivAt h1 h2 h3

/-- The derivative of `f_L`: for each word, the two-letter words of `word_hasDerivAt`. -/
noncomputable def fLd (t : ℝ) : ℝ :=
  221184 * dW 1 3 1 (1 / 120) (fun y => lO 1 t y - cone t) (fun y => -lE 2 (3 * t) y) (fun y => -lE 4 t y) (lE 2 t) (lO 3 (3 * t)) (lO 5 t)
  - 221184 * dW 1 3 2 (1 / 120) (fun y => lO 1 t y - cone t) (fun y => -lE 2 (3 * t) y) (fun y => -lE 4 (2 * t) y) (lE 2 t) (lO 3 (3 * t)) (lO 5 (2 * t))
  + 73728 * dW 1 3 3 (1 / 120) (fun y => lO 1 t y - cone t) (fun y => -lE 2 (3 * t) y) (fun y => -lE 4 (3 * t) y) (lE 2 t) (lO 3 (3 * t)) (lO 5 (3 * t))
  + 6144 * dW 1 0 0 0 (fun y => lO 1 t y - cone t) (fun _ => 0) (fun _ => 0) (lE 2 t) (lE 4 0) (lE 4 0)
  - 18432 * dW 1 0 1 0 (fun y => lO 1 t y - cone t) (fun _ => 0) (lO 3 t) (lE 2 t) (lE 4 0) (lE 4 t)
  + 18432 * dW 1 0 2 0 (fun y => lO 1 t y - cone t) (fun _ => 0) (lO 3 (2 * t)) (lE 2 t) (lE 4 0) (lE 4 (2 * t))
  - 6144 * dW 1 0 3 0 (fun y => lO 1 t y - cone t) (fun _ => 0) (lO 3 (3 * t)) (lE 2 t) (lE 4 0) (lE 4 (3 * t))
  - 18432 * dW 1 1 0 0 (fun y => lO 1 t y - cone t) (lO 3 t) (fun _ => 0) (lE 2 t) (lE 4 t) (lE 4 0)
  + 55296 * dW 1 1 1 0 (fun y => lO 1 t y - cone t) (lO 3 t) (lO 3 t) (lE 2 t) (lE 4 t) (lE 4 t)
  - 55296 * dW 1 1 2 0 (fun y => lO 1 t y - cone t) (lO 3 t) (lO 3 (2 * t)) (lE 2 t) (lE 4 t) (lE 4 (2 * t))
  + 18432 * dW 1 1 3 0 (fun y => lO 1 t y - cone t) (lO 3 t) (lO 3 (3 * t)) (lE 2 t) (lE 4 t) (lE 4 (3 * t))
  + 18432 * dW 1 2 0 0 (fun y => lO 1 t y - cone t) (lO 3 (2 * t)) (fun _ => 0) (lE 2 t) (lE 4 (2 * t)) (lE 4 0)
  - 55296 * dW 1 2 1 0 (fun y => lO 1 t y - cone t) (lO 3 (2 * t)) (lO 3 t) (lE 2 t) (lE 4 (2 * t)) (lE 4 t)
  + 55296 * dW 1 2 2 0 (fun y => lO 1 t y - cone t) (lO 3 (2 * t)) (lO 3 (2 * t)) (lE 2 t) (lE 4 (2 * t)) (lE 4 (2 * t))
  - 18432 * dW 1 2 3 0 (fun y => lO 1 t y - cone t) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 2 t) (lE 4 (2 * t)) (lE 4 (3 * t))
  - 6144 * dW 1 3 0 0 (fun y => lO 1 t y - cone t) (lO 3 (3 * t)) (fun _ => 0) (lE 2 t) (lE 4 (3 * t)) (lE 4 0)
  + 18432 * dW 1 3 1 0 (fun y => lO 1 t y - cone t) (lO 3 (3 * t)) (lO 3 t) (lE 2 t) (lE 4 (3 * t)) (lE 4 t)
  - 18432 * dW 1 3 2 0 (fun y => lO 1 t y - cone t) (lO 3 (3 * t)) (lO 3 (2 * t)) (lE 2 t) (lE 4 (3 * t)) (lE 4 (2 * t))
  + 6144 * dW 1 3 3 0 (fun y => lO 1 t y - cone t) (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 2 t) (lE 4 (3 * t)) (lE 4 (3 * t))
  + 221184 * dW 1 1 3 (-(1 / 12)) (fun y => lO 1 t y - cone t) (fun y => -lE 4 t y) (fun y => -lE 2 (3 * t) y) (lE 2 t) (lO 5 t) (lO 3 (3 * t))
  - 221184 * dW 1 2 3 (-(1 / 12)) (fun y => lO 1 t y - cone t) (fun y => -lE 4 (2 * t) y) (fun y => -lE 2 (3 * t) y) (lE 2 t) (lO 5 (2 * t)) (lO 3 (3 * t))
  + 73728 * dW 1 3 3 (-(1 / 12)) (fun y => lO 1 t y - cone t) (fun y => -lE 4 (3 * t) y) (fun y => -lE 2 (3 * t) y) (lE 2 t) (lO 5 (3 * t)) (lO 3 (3 * t))
  - 110592 * dW 3 3 1 (1 / 120) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 2 (3 * t) y) (fun y => -lE 4 t y) (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 t)
  - 110592 * dW 3 3 2 (1 / 120) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 2 (3 * t) y) (fun y => -lE 4 (2 * t) y) (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 (2 * t))
  + 6144 * dW 3 0 0 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun _ => 0) (fun _ => 0) (lE 2 (3 * t)) (lE 4 0) (lE 4 0)
  - 18432 * dW 3 0 1 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun _ => 0) (lO 3 t) (lE 2 (3 * t)) (lE 4 0) (lE 4 t)
  + 18432 * dW 3 0 2 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun _ => 0) (lO 3 (2 * t)) (lE 2 (3 * t)) (lE 4 0) (lE 4 (2 * t))
  - 6144 * dW 3 0 3 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun _ => 0) (lO 3 (3 * t)) (lE 2 (3 * t)) (lE 4 0) (lE 4 (3 * t))
  - 18432 * dW 3 1 0 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 t) (fun _ => 0) (lE 2 (3 * t)) (lE 4 t) (lE 4 0)
  + 55296 * dW 3 1 1 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 t) (lO 3 t) (lE 2 (3 * t)) (lE 4 t) (lE 4 t)
  - 55296 * dW 3 1 2 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 t) (lO 3 (2 * t)) (lE 2 (3 * t)) (lE 4 t) (lE 4 (2 * t))
  + 18432 * dW 3 1 3 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 t) (lO 3 (3 * t)) (lE 2 (3 * t)) (lE 4 t) (lE 4 (3 * t))
  + 18432 * dW 3 2 0 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (2 * t)) (fun _ => 0) (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 0)
  - 55296 * dW 3 2 1 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (2 * t)) (lO 3 t) (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 t)
  + 55296 * dW 3 2 2 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (2 * t)) (lO 3 (2 * t)) (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 (2 * t))
  - 18432 * dW 3 2 3 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 2 (3 * t)) (lE 4 (2 * t)) (lE 4 (3 * t))
  - 6144 * dW 3 3 0 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (3 * t)) (fun _ => 0) (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 0)
  + 18432 * dW 3 3 1 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (3 * t)) (lO 3 t) (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 t)
  - 18432 * dW 3 3 2 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (3 * t)) (lO 3 (2 * t)) (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 (2 * t))
  + 6144 * dW 3 3 3 0 (fun y => lO 1 (3 * t) y - cone (3 * t)) (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 2 (3 * t)) (lE 4 (3 * t)) (lE 4 (3 * t))
  - 110592 * dW 3 1 3 (-(1 / 12)) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 4 t y) (fun y => -lE 2 (3 * t) y) (lE 2 (3 * t)) (lO 5 t) (lO 3 (3 * t))
  - 110592 * dW 3 2 3 (-(1 / 12)) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 4 (2 * t) y) (fun y => -lE 2 (3 * t) y) (lE 2 (3 * t)) (lO 5 (2 * t)) (lO 3 (3 * t))
  - 614400 * dW 1 3 0 0 (fun y => -lE 2 t y) (fun y => -lE 2 (3 * t) y) (fun _ => 0) (lO 3 t) (lO 3 (3 * t)) (lE 4 0)
  + 516096 * dW 1 3 1 0 (fun y => -lE 2 t y) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lO 3 t) (lO 3 (3 * t)) (lE 4 t)
  + 147456 * dW 1 3 2 0 (fun y => -lE 2 t y) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lO 3 t) (lO 3 (3 * t)) (lE 4 (2 * t))
  - 49152 * dW 1 3 3 0 (fun y => -lE 2 t y) (fun y => -lE 2 (3 * t) y) (lO 3 (3 * t)) (lO 3 t) (lO 3 (3 * t)) (lE 4 (3 * t))
  - 589824 * dW 1 0 3 (-(1 / 12)) (fun y => -lE 2 t y) (fun _ => 0) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lE 4 0) (lO 3 (3 * t))
  + 516096 * dW 1 1 3 (-(1 / 12)) (fun y => -lE 2 t y) (lO 3 t) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lE 4 t) (lO 3 (3 * t))
  + 147456 * dW 1 2 3 (-(1 / 12)) (fun y => -lE 2 t y) (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lE 4 (2 * t)) (lO 3 (3 * t))
  - 73728 * dW 1 3 3 (-(1 / 12)) (fun y => -lE 2 t y) (lO 3 (3 * t)) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lE 4 (3 * t)) (lO 3 (3 * t))
  - 24576 * dW 2 3 0 0 (fun y => -lE 2 (2 * t) y) (fun y => -lE 2 (3 * t) y) (fun _ => 0) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 0)
  + 73728 * dW 2 3 1 0 (fun y => -lE 2 (2 * t) y) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 t)
  - 73728 * dW 2 3 2 0 (fun y => -lE 2 (2 * t) y) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))
  + 24576 * dW 2 3 3 0 (fun y => -lE 2 (2 * t) y) (fun y => -lE 2 (3 * t) y) (lO 3 (3 * t)) (lO 3 (2 * t)) (lO 3 (3 * t)) (lE 4 (3 * t))
  + 73728 * dW 2 0 3 (-(1 / 12)) (fun y => -lE 2 (2 * t) y) (fun _ => 0) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lE 4 0) (lO 3 (3 * t))
  + 73728 * dW 2 1 3 (-(1 / 12)) (fun y => -lE 2 (2 * t) y) (lO 3 t) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lE 4 t) (lO 3 (3 * t))
  - 73728 * dW 2 2 3 (-(1 / 12)) (fun y => -lE 2 (2 * t) y) (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lE 4 (2 * t)) (lO 3 (3 * t))
  - 73728 * dW 2 3 3 (-(1 / 12)) (fun y => -lE 2 (2 * t) y) (lO 3 (3 * t)) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lE 4 (3 * t)) (lO 3 (3 * t))
  + 221184 * dW 3 1 1 (1 / 120) (fun y => -lE 2 (3 * t) y) (fun y => lO 1 t y - cone t) (fun y => -lE 4 t y) (lO 3 (3 * t)) (lE 2 t) (lO 5 t)
  - 221184 * dW 3 1 2 (1 / 120) (fun y => -lE 2 (3 * t) y) (fun y => lO 1 t y - cone t) (fun y => -lE 4 (2 * t) y) (lO 3 (3 * t)) (lE 2 t) (lO 5 (2 * t))
  + 73728 * dW 3 1 3 (1 / 120) (fun y => -lE 2 (3 * t) y) (fun y => lO 1 t y - cone t) (fun y => -lE 4 (3 * t) y) (lO 3 (3 * t)) (lE 2 t) (lO 5 (3 * t))
  - 110592 * dW 3 3 1 (1 / 120) (fun y => -lE 2 (3 * t) y) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 4 t y) (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 t)
  - 110592 * dW 3 3 2 (1 / 120) (fun y => -lE 2 (3 * t) y) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 4 (2 * t) y) (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 (2 * t))
  - 626688 * dW 3 1 0 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 t y) (fun _ => 0) (lO 3 (3 * t)) (lO 3 t) (lE 4 0)
  + 552960 * dW 3 1 1 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 t y) (lO 3 t) (lO 3 (3 * t)) (lO 3 t) (lE 4 t)
  + 110592 * dW 3 1 2 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 t y) (lO 3 (2 * t)) (lO 3 (3 * t)) (lO 3 t) (lE 4 (2 * t))
  - 36864 * dW 3 1 3 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 t y) (lO 3 (3 * t)) (lO 3 (3 * t)) (lO 3 t) (lE 4 (3 * t))
  + 147456 * dW 3 3 1 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 (3 * t) y) (lO 3 t) (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 t)
  + 184320 * dW 3 3 2 0 (fun y => -lE 2 (3 * t) y) (fun y => -lE 2 (3 * t) y) (lO 3 (2 * t)) (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))
  - 110592 * dW 1 3 3 (-(1 / 12)) (fun y => -lE 4 t y) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 2 (3 * t) y) (lO 5 t) (lE 2 (3 * t)) (lO 3 (3 * t))
  - 110592 * dW 2 3 3 (-(1 / 12)) (fun y => -lE 4 (2 * t) y) (fun y => lO 1 (3 * t) y - cone (3 * t)) (fun y => -lE 2 (3 * t) y) (lO 5 (2 * t)) (lE 2 (3 * t)) (lO 3 (3 * t))

/-- **`f_L` is differentiable on `(0, 1/3)`, with derivative `fLd`.** -/
set_option maxRecDepth 4000 in
theorem hasDerivAt_fL {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (fLd t) t := by
  have s2a : Slot t (fun s => lE 2 s) 1 (fun y => lO 1 t y - cone t) (-cone t) := by
    simpa only [one_mul] using slot_lE_two (t := t) 1 (by linarith) (by linarith)
  have s2c : Slot t (fun s => lE 2 (3 * s)) 3 (fun y => lO 1 (3 * t) y - cone (3 * t)) (-cone (3 * t)) := slot_lE_two 3 (by linarith) (by linarith)
  have s3a : Slot t (fun s => lO 3 s) 1 (fun y => -lE 2 t y) (-(1 / 12)) := by
    simpa only [one_mul] using slot_lO_three (t := t) 1 (by linarith) (by linarith)
  have s3b : Slot t (fun s => lO 3 (2 * s)) 2 (fun y => -lE 2 (2 * t) y) (-(1 / 12)) := slot_lO_three 2 (by linarith) (by linarith)
  have s3c : Slot t (fun s => lO 3 (3 * s)) 3 (fun y => -lE 2 (3 * t) y) (-(1 / 12)) := slot_lO_three 3 (by linarith) (by linarith)
  have s40 : Slot t (fun _ => lE 4 0) 0 (fun _ => 0) 0 := slot_const isLetter_lE_four_zero t
  have s4a : Slot t (fun s => lE 4 s) 1 (lO 3 t) 0 := by
    simpa only [one_mul] using slot_lE_four (t := t) 1 (by linarith) (by linarith)
  have s4b : Slot t (fun s => lE 4 (2 * s)) 2 (lO 3 (2 * t)) 0 := slot_lE_four 2 (by linarith) (by linarith)
  have s4c : Slot t (fun s => lE 4 (3 * s)) 3 (lO 3 (3 * t)) 0 := slot_lE_four 3 (by linarith) (by linarith)
  have s5a : Slot t (fun s => lO 5 s) 1 (fun y => -lE 4 t y) (1 / 120) := by
    simpa only [one_mul] using slot_lO_five (t := t) 1 (by linarith) (by linarith)
  have s5b : Slot t (fun s => lO 5 (2 * s)) 2 (fun y => -lE 4 (2 * t) y) (1 / 120) := slot_lO_five 2 (by linarith) (by linarith)
  have s5c : Slot t (fun s => lO 5 (3 * s)) 3 (fun y => -lE 4 (3 * t) y) (1 / 120) := slot_lO_five 3 (by linarith) (by linarith)
  have w1 := word_hasDerivAt' s2a s3c s5a
  have w2 := word_hasDerivAt' s2a s3c s5b
  have w3 := word_hasDerivAt' s2a s3c s5c
  have w4 := word_hasDerivAt' s2a s40 s40
  have w5 := word_hasDerivAt' s2a s40 s4a
  have w6 := word_hasDerivAt' s2a s40 s4b
  have w7 := word_hasDerivAt' s2a s40 s4c
  have w8 := word_hasDerivAt' s2a s4a s40
  have w9 := word_hasDerivAt' s2a s4a s4a
  have w10 := word_hasDerivAt' s2a s4a s4b
  have w11 := word_hasDerivAt' s2a s4a s4c
  have w12 := word_hasDerivAt' s2a s4b s40
  have w13 := word_hasDerivAt' s2a s4b s4a
  have w14 := word_hasDerivAt' s2a s4b s4b
  have w15 := word_hasDerivAt' s2a s4b s4c
  have w16 := word_hasDerivAt' s2a s4c s40
  have w17 := word_hasDerivAt' s2a s4c s4a
  have w18 := word_hasDerivAt' s2a s4c s4b
  have w19 := word_hasDerivAt' s2a s4c s4c
  have w20 := word_hasDerivAt' s2a s5a s3c
  have w21 := word_hasDerivAt' s2a s5b s3c
  have w22 := word_hasDerivAt' s2a s5c s3c
  have w23 := word_hasDerivAt' s2c s3c s5a
  have w24 := word_hasDerivAt' s2c s3c s5b
  have w25 := word_hasDerivAt' s2c s40 s40
  have w26 := word_hasDerivAt' s2c s40 s4a
  have w27 := word_hasDerivAt' s2c s40 s4b
  have w28 := word_hasDerivAt' s2c s40 s4c
  have w29 := word_hasDerivAt' s2c s4a s40
  have w30 := word_hasDerivAt' s2c s4a s4a
  have w31 := word_hasDerivAt' s2c s4a s4b
  have w32 := word_hasDerivAt' s2c s4a s4c
  have w33 := word_hasDerivAt' s2c s4b s40
  have w34 := word_hasDerivAt' s2c s4b s4a
  have w35 := word_hasDerivAt' s2c s4b s4b
  have w36 := word_hasDerivAt' s2c s4b s4c
  have w37 := word_hasDerivAt' s2c s4c s40
  have w38 := word_hasDerivAt' s2c s4c s4a
  have w39 := word_hasDerivAt' s2c s4c s4b
  have w40 := word_hasDerivAt' s2c s4c s4c
  have w41 := word_hasDerivAt' s2c s5a s3c
  have w42 := word_hasDerivAt' s2c s5b s3c
  have w43 := word_hasDerivAt' s3a s3c s40
  have w44 := word_hasDerivAt' s3a s3c s4a
  have w45 := word_hasDerivAt' s3a s3c s4b
  have w46 := word_hasDerivAt' s3a s3c s4c
  have w47 := word_hasDerivAt' s3a s40 s3c
  have w48 := word_hasDerivAt' s3a s4a s3c
  have w49 := word_hasDerivAt' s3a s4b s3c
  have w50 := word_hasDerivAt' s3a s4c s3c
  have w51 := word_hasDerivAt' s3b s3c s40
  have w52 := word_hasDerivAt' s3b s3c s4a
  have w53 := word_hasDerivAt' s3b s3c s4b
  have w54 := word_hasDerivAt' s3b s3c s4c
  have w55 := word_hasDerivAt' s3b s40 s3c
  have w56 := word_hasDerivAt' s3b s4a s3c
  have w57 := word_hasDerivAt' s3b s4b s3c
  have w58 := word_hasDerivAt' s3b s4c s3c
  have w59 := word_hasDerivAt' s3c s2a s5a
  have w60 := word_hasDerivAt' s3c s2a s5b
  have w61 := word_hasDerivAt' s3c s2a s5c
  have w62 := word_hasDerivAt' s3c s2c s5a
  have w63 := word_hasDerivAt' s3c s2c s5b
  have w64 := word_hasDerivAt' s3c s3a s40
  have w65 := word_hasDerivAt' s3c s3a s4a
  have w66 := word_hasDerivAt' s3c s3a s4b
  have w67 := word_hasDerivAt' s3c s3a s4c
  have w68 := word_hasDerivAt' s3c s3c s4a
  have w69 := word_hasDerivAt' s3c s3c s4b
  have w70 := word_hasDerivAt' s5a s2c s3c
  have w71 := word_hasDerivAt' s5b s2c s3c
  show HasDerivAt (fun s => fL s) (fLd t) t
  unfold fL fLd
  refine HasDerivAt.fun_sub ?_ (w71.const_mul 110592)
  refine HasDerivAt.fun_sub ?_ (w70.const_mul 110592)
  refine HasDerivAt.fun_add ?_ (w69.const_mul 184320)
  refine HasDerivAt.fun_add ?_ (w68.const_mul 147456)
  refine HasDerivAt.fun_sub ?_ (w67.const_mul 36864)
  refine HasDerivAt.fun_add ?_ (w66.const_mul 110592)
  refine HasDerivAt.fun_add ?_ (w65.const_mul 552960)
  refine HasDerivAt.fun_sub ?_ (w64.const_mul 626688)
  refine HasDerivAt.fun_sub ?_ (w63.const_mul 110592)
  refine HasDerivAt.fun_sub ?_ (w62.const_mul 110592)
  refine HasDerivAt.fun_add ?_ (w61.const_mul 73728)
  refine HasDerivAt.fun_sub ?_ (w60.const_mul 221184)
  refine HasDerivAt.fun_add ?_ (w59.const_mul 221184)
  refine HasDerivAt.fun_sub ?_ (w58.const_mul 73728)
  refine HasDerivAt.fun_sub ?_ (w57.const_mul 73728)
  refine HasDerivAt.fun_add ?_ (w56.const_mul 73728)
  refine HasDerivAt.fun_add ?_ (w55.const_mul 73728)
  refine HasDerivAt.fun_add ?_ (w54.const_mul 24576)
  refine HasDerivAt.fun_sub ?_ (w53.const_mul 73728)
  refine HasDerivAt.fun_add ?_ (w52.const_mul 73728)
  refine HasDerivAt.fun_sub ?_ (w51.const_mul 24576)
  refine HasDerivAt.fun_sub ?_ (w50.const_mul 73728)
  refine HasDerivAt.fun_add ?_ (w49.const_mul 147456)
  refine HasDerivAt.fun_add ?_ (w48.const_mul 516096)
  refine HasDerivAt.fun_sub ?_ (w47.const_mul 589824)
  refine HasDerivAt.fun_sub ?_ (w46.const_mul 49152)
  refine HasDerivAt.fun_add ?_ (w45.const_mul 147456)
  refine HasDerivAt.fun_add ?_ (w44.const_mul 516096)
  refine HasDerivAt.fun_sub ?_ (w43.const_mul 614400)
  refine HasDerivAt.fun_sub ?_ (w42.const_mul 110592)
  refine HasDerivAt.fun_sub ?_ (w41.const_mul 110592)
  refine HasDerivAt.fun_add ?_ (w40.const_mul 6144)
  refine HasDerivAt.fun_sub ?_ (w39.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w38.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w37.const_mul 6144)
  refine HasDerivAt.fun_sub ?_ (w36.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w35.const_mul 55296)
  refine HasDerivAt.fun_sub ?_ (w34.const_mul 55296)
  refine HasDerivAt.fun_add ?_ (w33.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w32.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w31.const_mul 55296)
  refine HasDerivAt.fun_add ?_ (w30.const_mul 55296)
  refine HasDerivAt.fun_sub ?_ (w29.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w28.const_mul 6144)
  refine HasDerivAt.fun_add ?_ (w27.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w26.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w25.const_mul 6144)
  refine HasDerivAt.fun_sub ?_ (w24.const_mul 110592)
  refine HasDerivAt.fun_sub ?_ (w23.const_mul 110592)
  refine HasDerivAt.fun_add ?_ (w22.const_mul 73728)
  refine HasDerivAt.fun_sub ?_ (w21.const_mul 221184)
  refine HasDerivAt.fun_add ?_ (w20.const_mul 221184)
  refine HasDerivAt.fun_add ?_ (w19.const_mul 6144)
  refine HasDerivAt.fun_sub ?_ (w18.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w17.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w16.const_mul 6144)
  refine HasDerivAt.fun_sub ?_ (w15.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w14.const_mul 55296)
  refine HasDerivAt.fun_sub ?_ (w13.const_mul 55296)
  refine HasDerivAt.fun_add ?_ (w12.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w11.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w10.const_mul 55296)
  refine HasDerivAt.fun_add ?_ (w9.const_mul 55296)
  refine HasDerivAt.fun_sub ?_ (w8.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w7.const_mul 6144)
  refine HasDerivAt.fun_add ?_ (w6.const_mul 18432)
  refine HasDerivAt.fun_sub ?_ (w5.const_mul 18432)
  refine HasDerivAt.fun_add ?_ (w4.const_mul 6144)
  refine HasDerivAt.fun_add ?_ (w3.const_mul 73728)
  refine HasDerivAt.fun_sub ?_ (w2.const_mul 221184)
  exact w1.const_mul 221184

end Tower.C6
