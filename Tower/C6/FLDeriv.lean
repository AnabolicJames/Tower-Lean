import Mathlib
import Tower.C6.LemmaNb
import Tower.C6.LetterIBP

/-!
# The Gram rung, step 8 (part 2): the derivative of `f_L`

Written by `tools/gen_fl_deriv.py`.  For `0 < t < 1/3` the 71 words of `fL` are differentiable at `t`
(`word_hasDerivAt`: Leibniz rule, heat equation, integration by parts), and **`hasDerivAt_fL`**: `fL` has derivative
`fLd t`, a combination of two-letter words whose letters are line letters and products of a line letter with a primitive
(`lO 1 x - cone x`, `-lE 2 x`, `lO 3 x`, `-lE 4 x`).  `fLd` is kept in the shape produced by `word_hasDerivAt`, word by
word: `c₁ RI₂(u₁ F₂, F₃) + c₂ (RI₂(F₁, u₂ F₃) - RI₂(F₁ u₂, F₃)) + c₃ (b₃ RI₂(F₁, F₂) - RI₂(F₁, F₂ u₃))`; a letter at the
argument `0` is a constant slot (`c = 0`, `u = 0`).
-/

namespace Tower.C6

open Real

/-- The derivative of `f_L`: for each word, the two-letter words of `word_hasDerivAt`. -/
noncomputable def fLd (t : ℝ) : ℝ :=
  221184 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 t) + 3 * (RI2 (lE 2 t) (fun y => -lE 2 (3 * t) y * lO 5 t y) - RI2 (fun y => lE 2 t y * -lE 2 (3 * t) y) (lO 5 t)) + 1 * ((1 / 120) * RI2 (lE 2 t) (lO 3 (3 * t)) - RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * -lE 4 t y)))
  - 221184 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 (2 * t)) + 3 * (RI2 (lE 2 t) (fun y => -lE 2 (3 * t) y * lO 5 (2 * t) y) - RI2 (fun y => lE 2 t y * -lE 2 (3 * t) y) (lO 5 (2 * t))) + 2 * ((1 / 120) * RI2 (lE 2 t) (lO 3 (3 * t)) - RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * -lE 4 (2 * t) y)))
  + 73728 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 3 (3 * t) y) (lO 5 (3 * t)) + 3 * (RI2 (lE 2 t) (fun y => -lE 2 (3 * t) y * lO 5 (3 * t) y) - RI2 (fun y => lE 2 t y * -lE 2 (3 * t) y) (lO 5 (3 * t))) + 3 * ((1 / 120) * RI2 (lE 2 t) (lO 3 (3 * t)) - RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * -lE 4 (3 * t) y)))
  + 6144 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 0) + 0 * (RI2 (lE 2 t) (fun y => 0 * lE 4 0 y) - RI2 (fun y => lE 2 t y * 0) (lE 4 0)) + 0 * (0 * RI2 (lE 2 t) (lE 4 0) - RI2 (lE 2 t) (fun y => lE 4 0 y * 0)))
  - 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 t) + 0 * (RI2 (lE 2 t) (fun y => 0 * lE 4 t y) - RI2 (fun y => lE 2 t y * 0) (lE 4 t)) + 1 * (0 * RI2 (lE 2 t) (lE 4 0) - RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 t y)))
  + 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 (2 * t)) + 0 * (RI2 (lE 2 t) (fun y => 0 * lE 4 (2 * t) y) - RI2 (fun y => lE 2 t y * 0) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 t) (lE 4 0) - RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 (2 * t) y)))
  - 6144 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 0 y) (lE 4 (3 * t)) + 0 * (RI2 (lE 2 t) (fun y => 0 * lE 4 (3 * t) y) - RI2 (fun y => lE 2 t y * 0) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 t) (lE 4 0) - RI2 (lE 2 t) (fun y => lE 4 0 y * lO 3 (3 * t) y)))
  - 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 0) + 1 * (RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 0 y) - RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 t) (lE 4 t) - RI2 (lE 2 t) (fun y => lE 4 t y * 0)))
  + 55296 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 t) + 1 * (RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 t y) - RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 t) (lE 4 t) - RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 t y)))
  - 55296 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 (2 * t)) + 1 * (RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 t) (lE 4 t) - RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 (2 * t) y)))
  + 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 t y) (lE 4 (3 * t)) + 1 * (RI2 (lE 2 t) (fun y => lO 3 t y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 t y * lO 3 t y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 t) (lE 4 t) - RI2 (lE 2 t) (fun y => lE 4 t y * lO 3 (3 * t) y)))
  + 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 0) + 2 * (RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 0 y) - RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 t) (lE 4 (2 * t)) - RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * 0)))
  - 55296 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 t) + 2 * (RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 t y) - RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 t) (lE 4 (2 * t)) - RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 t y)))
  + 55296 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 (2 * t)) + 2 * (RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 t) (lE 4 (2 * t)) - RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y)))
  - 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (2 * t) y) (lE 4 (3 * t)) + 2 * (RI2 (lE 2 t) (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 t y * lO 3 (2 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 t) (lE 4 (2 * t)) - RI2 (lE 2 t) (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y)))
  - 6144 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 0) + 3 * (RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 0 y) - RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 t) (lE 4 (3 * t)) - RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * 0)))
  + 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 t) + 3 * (RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 t y) - RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 t) (lE 4 (3 * t)) - RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 t y)))
  - 18432 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 (2 * t)) + 3 * (RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 t) (lE 4 (3 * t)) - RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y)))
  + 6144 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lE 4 (3 * t) y) (lE 4 (3 * t)) + 3 * (RI2 (lE 2 t) (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 t y * lO 3 (3 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 t) (lE 4 (3 * t)) - RI2 (lE 2 t) (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y)))
  + 221184 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 5 t y) (lO 3 (3 * t)) + 1 * (RI2 (lE 2 t) (fun y => -lE 4 t y * lO 3 (3 * t) y) - RI2 (fun y => lE 2 t y * -lE 4 t y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lE 2 t) (lO 5 t) - RI2 (lE 2 t) (fun y => lO 5 t y * -lE 2 (3 * t) y)))
  - 221184 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y) (lO 3 (3 * t)) + 2 * (RI2 (lE 2 t) (fun y => -lE 4 (2 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lE 2 t y * -lE 4 (2 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lE 2 t) (lO 5 (2 * t)) - RI2 (lE 2 t) (fun y => lO 5 (2 * t) y * -lE 2 (3 * t) y)))
  + 73728 * (1 * RI2 (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y) (lO 3 (3 * t)) + 3 * (RI2 (lE 2 t) (fun y => -lE 4 (3 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lE 2 t y * -lE 4 (3 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lE 2 t) (lO 5 (3 * t)) - RI2 (lE 2 t) (fun y => lO 5 (3 * t) y * -lE 2 (3 * t) y)))
  - 110592 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) (lO 5 t) + 3 * (RI2 (lE 2 (3 * t)) (fun y => -lE 2 (3 * t) y * lO 5 t y) - RI2 (fun y => lE 2 (3 * t) y * -lE 2 (3 * t) y) (lO 5 t)) + 1 * ((1 / 120) * RI2 (lE 2 (3 * t)) (lO 3 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * -lE 4 t y)))
  - 110592 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) (lO 5 (2 * t)) + 3 * (RI2 (lE 2 (3 * t)) (fun y => -lE 2 (3 * t) y * lO 5 (2 * t) y) - RI2 (fun y => lE 2 (3 * t) y * -lE 2 (3 * t) y) (lO 5 (2 * t))) + 2 * ((1 / 120) * RI2 (lE 2 (3 * t)) (lO 3 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * -lE 4 (2 * t) y)))
  + 6144 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 0) + 0 * (RI2 (lE 2 (3 * t)) (fun y => 0 * lE 4 0 y) - RI2 (fun y => lE 2 (3 * t) y * 0) (lE 4 0)) + 0 * (0 * RI2 (lE 2 (3 * t)) (lE 4 0) - RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * 0)))
  - 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 t) + 0 * (RI2 (lE 2 (3 * t)) (fun y => 0 * lE 4 t y) - RI2 (fun y => lE 2 (3 * t) y * 0) (lE 4 t)) + 1 * (0 * RI2 (lE 2 (3 * t)) (lE 4 0) - RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 t y)))
  + 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 (2 * t)) + 0 * (RI2 (lE 2 (3 * t)) (fun y => 0 * lE 4 (2 * t) y) - RI2 (fun y => lE 2 (3 * t) y * 0) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 (3 * t)) (lE 4 0) - RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 (2 * t) y)))
  - 6144 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 0 y) (lE 4 (3 * t)) + 0 * (RI2 (lE 2 (3 * t)) (fun y => 0 * lE 4 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * 0) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 (3 * t)) (lE 4 0) - RI2 (lE 2 (3 * t)) (fun y => lE 4 0 y * lO 3 (3 * t) y)))
  - 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 0) + 1 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 0 y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 (3 * t)) (lE 4 t) - RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * 0)))
  + 55296 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 t) + 1 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 t y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 (3 * t)) (lE 4 t) - RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 t y)))
  - 55296 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 (2 * t)) + 1 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 (3 * t)) (lE 4 t) - RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 (2 * t) y)))
  + 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 t y) (lE 4 (3 * t)) + 1 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 t y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 t y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 (3 * t)) (lE 4 t) - RI2 (lE 2 (3 * t)) (fun y => lE 4 t y * lO 3 (3 * t) y)))
  + 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 0) + 2 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 0 y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (2 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * 0)))
  - 55296 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 t) + 2 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 t y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (2 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 t y)))
  + 55296 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 (2 * t)) + 2 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (2 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 (2 * t) y)))
  - 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (2 * t) y) (lE 4 (3 * t)) + 2 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (2 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (2 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (2 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (2 * t) y * lO 3 (3 * t) y)))
  - 6144 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 0) + 3 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 0 y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * 0)))
  + 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 t) + 3 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 t y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 t y)))
  - 18432 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 (2 * t)) + 3 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 (2 * t) y)))
  + 6144 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lE 4 (3 * t) y) (lE 4 (3 * t)) + 3 * (RI2 (lE 2 (3 * t)) (fun y => lO 3 (3 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lE 2 (3 * t)) (lE 4 (3 * t)) - RI2 (lE 2 (3 * t)) (fun y => lE 4 (3 * t) y * lO 3 (3 * t) y)))
  - 110592 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) (lO 3 (3 * t)) + 1 * (RI2 (lE 2 (3 * t)) (fun y => -lE 4 t y * lO 3 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * -lE 4 t y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lE 2 (3 * t)) (lO 5 t) - RI2 (lE 2 (3 * t)) (fun y => lO 5 t y * -lE 2 (3 * t) y)))
  - 110592 * (3 * RI2 (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) (lO 3 (3 * t)) + 2 * (RI2 (lE 2 (3 * t)) (fun y => -lE 4 (2 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lE 2 (3 * t) y * -lE 4 (2 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lE 2 (3 * t)) (lO 5 (2 * t)) - RI2 (lE 2 (3 * t)) (fun y => lO 5 (2 * t) y * -lE 2 (3 * t) y)))
  - 614400 * (1 * RI2 (fun y => -lE 2 t y * lO 3 (3 * t) y) (lE 4 0) + 3 * (RI2 (lO 3 t) (fun y => -lE 2 (3 * t) y * lE 4 0 y) - RI2 (fun y => lO 3 t y * -lE 2 (3 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lO 3 t) (lO 3 (3 * t)) - RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * 0)))
  + 516096 * (1 * RI2 (fun y => -lE 2 t y * lO 3 (3 * t) y) (lE 4 t) + 3 * (RI2 (lO 3 t) (fun y => -lE 2 (3 * t) y * lE 4 t y) - RI2 (fun y => lO 3 t y * -lE 2 (3 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lO 3 t) (lO 3 (3 * t)) - RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 t y)))
  + 147456 * (1 * RI2 (fun y => -lE 2 t y * lO 3 (3 * t) y) (lE 4 (2 * t)) + 3 * (RI2 (lO 3 t) (fun y => -lE 2 (3 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lO 3 t y * -lE 2 (3 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lO 3 t) (lO 3 (3 * t)) - RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y)))
  - 49152 * (1 * RI2 (fun y => -lE 2 t y * lO 3 (3 * t) y) (lE 4 (3 * t)) + 3 * (RI2 (lO 3 t) (fun y => -lE 2 (3 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lO 3 t y * -lE 2 (3 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lO 3 t) (lO 3 (3 * t)) - RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)))
  - 589824 * (1 * RI2 (fun y => -lE 2 t y * lE 4 0 y) (lO 3 (3 * t)) + 0 * (RI2 (lO 3 t) (fun y => 0 * lO 3 (3 * t) y) - RI2 (fun y => lO 3 t y * 0) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 t) (lE 4 0) - RI2 (lO 3 t) (fun y => lE 4 0 y * -lE 2 (3 * t) y)))
  + 516096 * (1 * RI2 (fun y => -lE 2 t y * lE 4 t y) (lO 3 (3 * t)) + 1 * (RI2 (lO 3 t) (fun y => lO 3 t y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 t y * lO 3 t y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 t) (lE 4 t) - RI2 (lO 3 t) (fun y => lE 4 t y * -lE 2 (3 * t) y)))
  + 147456 * (1 * RI2 (fun y => -lE 2 t y * lE 4 (2 * t) y) (lO 3 (3 * t)) + 2 * (RI2 (lO 3 t) (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 t y * lO 3 (2 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 t) (lE 4 (2 * t)) - RI2 (lO 3 t) (fun y => lE 4 (2 * t) y * -lE 2 (3 * t) y)))
  - 73728 * (1 * RI2 (fun y => -lE 2 t y * lE 4 (3 * t) y) (lO 3 (3 * t)) + 3 * (RI2 (lO 3 t) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 t y * lO 3 (3 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 t) (lE 4 (3 * t)) - RI2 (lO 3 t) (fun y => lE 4 (3 * t) y * -lE 2 (3 * t) y)))
  - 24576 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lO 3 (3 * t) y) (lE 4 0) + 3 * (RI2 (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y * lE 4 0 y) - RI2 (fun y => lO 3 (2 * t) y * -lE 2 (3 * t) y) (lE 4 0)) + 0 * (0 * RI2 (lO 3 (2 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * 0)))
  + 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lO 3 (3 * t) y) (lE 4 t) + 3 * (RI2 (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y * lE 4 t y) - RI2 (fun y => lO 3 (2 * t) y * -lE 2 (3 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lO 3 (2 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 t y)))
  - 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lO 3 (3 * t) y) (lE 4 (2 * t)) + 3 * (RI2 (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lO 3 (2 * t) y * -lE 2 (3 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lO 3 (2 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y)))
  + 24576 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lO 3 (3 * t) y) (lE 4 (3 * t)) + 3 * (RI2 (lO 3 (2 * t)) (fun y => -lE 2 (3 * t) y * lE 4 (3 * t) y) - RI2 (fun y => lO 3 (2 * t) y * -lE 2 (3 * t) y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lO 3 (2 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y)))
  + 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lE 4 0 y) (lO 3 (3 * t)) + 0 * (RI2 (lO 3 (2 * t)) (fun y => 0 * lO 3 (3 * t) y) - RI2 (fun y => lO 3 (2 * t) y * 0) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 (2 * t)) (lE 4 0) - RI2 (lO 3 (2 * t)) (fun y => lE 4 0 y * -lE 2 (3 * t) y)))
  + 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lE 4 t y) (lO 3 (3 * t)) + 1 * (RI2 (lO 3 (2 * t)) (fun y => lO 3 t y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 (2 * t) y * lO 3 t y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 (2 * t)) (lE 4 t) - RI2 (lO 3 (2 * t)) (fun y => lE 4 t y * -lE 2 (3 * t) y)))
  - 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lE 4 (2 * t) y) (lO 3 (3 * t)) + 2 * (RI2 (lO 3 (2 * t)) (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 (2 * t) y * lO 3 (2 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 (2 * t)) (lE 4 (2 * t)) - RI2 (lO 3 (2 * t)) (fun y => lE 4 (2 * t) y * -lE 2 (3 * t) y)))
  - 73728 * (2 * RI2 (fun y => -lE 2 (2 * t) y * lE 4 (3 * t) y) (lO 3 (3 * t)) + 3 * (RI2 (lO 3 (2 * t)) (fun y => lO 3 (3 * t) y * lO 3 (3 * t) y) - RI2 (fun y => lO 3 (2 * t) y * lO 3 (3 * t) y) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 3 (2 * t)) (lE 4 (3 * t)) - RI2 (lO 3 (2 * t)) (fun y => lE 4 (3 * t) y * -lE 2 (3 * t) y)))
  + 221184 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lE 2 t y) (lO 5 t) + 1 * (RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 t y) - RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 t)) + 1 * ((1 / 120) * RI2 (lO 3 (3 * t)) (lE 2 t) - RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * -lE 4 t y)))
  - 221184 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lE 2 t y) (lO 5 (2 * t)) + 1 * (RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 (2 * t) y) - RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 (2 * t))) + 2 * ((1 / 120) * RI2 (lO 3 (3 * t)) (lE 2 t) - RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * -lE 4 (2 * t) y)))
  + 73728 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lE 2 t y) (lO 5 (3 * t)) + 1 * (RI2 (lO 3 (3 * t)) (fun y => (lO 1 t y - cone t) * lO 5 (3 * t) y) - RI2 (fun y => lO 3 (3 * t) y * (lO 1 t y - cone t)) (lO 5 (3 * t))) + 3 * ((1 / 120) * RI2 (lO 3 (3 * t)) (lE 2 t) - RI2 (lO 3 (3 * t)) (fun y => lE 2 t y * -lE 4 (3 * t) y)))
  - 110592 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lE 2 (3 * t) y) (lO 5 t) + 3 * (RI2 (lO 3 (3 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 t y) - RI2 (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 5 t)) + 1 * ((1 / 120) * RI2 (lO 3 (3 * t)) (lE 2 (3 * t)) - RI2 (lO 3 (3 * t)) (fun y => lE 2 (3 * t) y * -lE 4 t y)))
  - 110592 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lE 2 (3 * t) y) (lO 5 (2 * t)) + 3 * (RI2 (lO 3 (3 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 5 (2 * t) y) - RI2 (fun y => lO 3 (3 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 5 (2 * t))) + 2 * ((1 / 120) * RI2 (lO 3 (3 * t)) (lE 2 (3 * t)) - RI2 (lO 3 (3 * t)) (fun y => lE 2 (3 * t) y * -lE 4 (2 * t) y)))
  - 626688 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 t y) (lE 4 0) + 1 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 t y * lE 4 0 y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 t y) (lE 4 0)) + 0 * (0 * RI2 (lO 3 (3 * t)) (lO 3 t) - RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * 0)))
  + 552960 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 t y) (lE 4 t) + 1 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 t y * lE 4 t y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 t y) (lE 4 t)) + 1 * (0 * RI2 (lO 3 (3 * t)) (lO 3 t) - RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 t y)))
  + 110592 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 t y) (lE 4 (2 * t)) + 1 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 t y * lE 4 (2 * t) y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 t y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lO 3 (3 * t)) (lO 3 t) - RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 (2 * t) y)))
  - 36864 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 t y) (lE 4 (3 * t)) + 1 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 t y * lE 4 (3 * t) y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 t y) (lE 4 (3 * t))) + 3 * (0 * RI2 (lO 3 (3 * t)) (lO 3 t) - RI2 (lO 3 (3 * t)) (fun y => lO 3 t y * lO 3 (3 * t) y)))
  + 147456 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 t) + 3 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 (3 * t) y * lE 4 t y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 (3 * t) y) (lE 4 t)) + 1 * (0 * RI2 (lO 3 (3 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (3 * t)) (fun y => lO 3 (3 * t) y * lO 3 t y)))
  + 184320 * (3 * RI2 (fun y => -lE 2 (3 * t) y * lO 3 (3 * t) y) (lE 4 (2 * t)) + 3 * (RI2 (lO 3 (3 * t)) (fun y => -lE 2 (3 * t) y * lE 4 (2 * t) y) - RI2 (fun y => lO 3 (3 * t) y * -lE 2 (3 * t) y) (lE 4 (2 * t))) + 2 * (0 * RI2 (lO 3 (3 * t)) (lO 3 (3 * t)) - RI2 (lO 3 (3 * t)) (fun y => lO 3 (3 * t) y * lO 3 (2 * t) y)))
  - 110592 * (1 * RI2 (fun y => -lE 4 t y * lE 2 (3 * t) y) (lO 3 (3 * t)) + 3 * (RI2 (lO 5 t) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) - RI2 (fun y => lO 5 t y * (lO 1 (3 * t) y - cone (3 * t))) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 5 t) (lE 2 (3 * t)) - RI2 (lO 5 t) (fun y => lE 2 (3 * t) y * -lE 2 (3 * t) y)))
  - 110592 * (2 * RI2 (fun y => -lE 4 (2 * t) y * lE 2 (3 * t) y) (lO 3 (3 * t)) + 3 * (RI2 (lO 5 (2 * t)) (fun y => (lO 1 (3 * t) y - cone (3 * t)) * lO 3 (3 * t) y) - RI2 (fun y => lO 5 (2 * t) y * (lO 1 (3 * t) y - cone (3 * t))) (lO 3 (3 * t))) + 3 * ((-(1 / 12)) * RI2 (lO 5 (2 * t)) (lE 2 (3 * t)) - RI2 (lO 5 (2 * t)) (fun y => lE 2 (3 * t) y * -lE 2 (3 * t) y)))

/-- **`f_L` is differentiable on `(0, 1/3)`, with derivative `fLd`.** -/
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
  have w1 := word_hasDerivAt s2a s3c s5a
  have w2 := word_hasDerivAt s2a s3c s5b
  have w3 := word_hasDerivAt s2a s3c s5c
  have w4 := word_hasDerivAt s2a s40 s40
  have w5 := word_hasDerivAt s2a s40 s4a
  have w6 := word_hasDerivAt s2a s40 s4b
  have w7 := word_hasDerivAt s2a s40 s4c
  have w8 := word_hasDerivAt s2a s4a s40
  have w9 := word_hasDerivAt s2a s4a s4a
  have w10 := word_hasDerivAt s2a s4a s4b
  have w11 := word_hasDerivAt s2a s4a s4c
  have w12 := word_hasDerivAt s2a s4b s40
  have w13 := word_hasDerivAt s2a s4b s4a
  have w14 := word_hasDerivAt s2a s4b s4b
  have w15 := word_hasDerivAt s2a s4b s4c
  have w16 := word_hasDerivAt s2a s4c s40
  have w17 := word_hasDerivAt s2a s4c s4a
  have w18 := word_hasDerivAt s2a s4c s4b
  have w19 := word_hasDerivAt s2a s4c s4c
  have w20 := word_hasDerivAt s2a s5a s3c
  have w21 := word_hasDerivAt s2a s5b s3c
  have w22 := word_hasDerivAt s2a s5c s3c
  have w23 := word_hasDerivAt s2c s3c s5a
  have w24 := word_hasDerivAt s2c s3c s5b
  have w25 := word_hasDerivAt s2c s40 s40
  have w26 := word_hasDerivAt s2c s40 s4a
  have w27 := word_hasDerivAt s2c s40 s4b
  have w28 := word_hasDerivAt s2c s40 s4c
  have w29 := word_hasDerivAt s2c s4a s40
  have w30 := word_hasDerivAt s2c s4a s4a
  have w31 := word_hasDerivAt s2c s4a s4b
  have w32 := word_hasDerivAt s2c s4a s4c
  have w33 := word_hasDerivAt s2c s4b s40
  have w34 := word_hasDerivAt s2c s4b s4a
  have w35 := word_hasDerivAt s2c s4b s4b
  have w36 := word_hasDerivAt s2c s4b s4c
  have w37 := word_hasDerivAt s2c s4c s40
  have w38 := word_hasDerivAt s2c s4c s4a
  have w39 := word_hasDerivAt s2c s4c s4b
  have w40 := word_hasDerivAt s2c s4c s4c
  have w41 := word_hasDerivAt s2c s5a s3c
  have w42 := word_hasDerivAt s2c s5b s3c
  have w43 := word_hasDerivAt s3a s3c s40
  have w44 := word_hasDerivAt s3a s3c s4a
  have w45 := word_hasDerivAt s3a s3c s4b
  have w46 := word_hasDerivAt s3a s3c s4c
  have w47 := word_hasDerivAt s3a s40 s3c
  have w48 := word_hasDerivAt s3a s4a s3c
  have w49 := word_hasDerivAt s3a s4b s3c
  have w50 := word_hasDerivAt s3a s4c s3c
  have w51 := word_hasDerivAt s3b s3c s40
  have w52 := word_hasDerivAt s3b s3c s4a
  have w53 := word_hasDerivAt s3b s3c s4b
  have w54 := word_hasDerivAt s3b s3c s4c
  have w55 := word_hasDerivAt s3b s40 s3c
  have w56 := word_hasDerivAt s3b s4a s3c
  have w57 := word_hasDerivAt s3b s4b s3c
  have w58 := word_hasDerivAt s3b s4c s3c
  have w59 := word_hasDerivAt s3c s2a s5a
  have w60 := word_hasDerivAt s3c s2a s5b
  have w61 := word_hasDerivAt s3c s2a s5c
  have w62 := word_hasDerivAt s3c s2c s5a
  have w63 := word_hasDerivAt s3c s2c s5b
  have w64 := word_hasDerivAt s3c s3a s40
  have w65 := word_hasDerivAt s3c s3a s4a
  have w66 := word_hasDerivAt s3c s3a s4b
  have w67 := word_hasDerivAt s3c s3a s4c
  have w68 := word_hasDerivAt s3c s3c s4a
  have w69 := word_hasDerivAt s3c s3c s4b
  have w70 := word_hasDerivAt s5a s2c s3c
  have w71 := word_hasDerivAt s5b s2c s3c
  show HasDerivAt (fun s => fL s) (fLd t) t
  unfold fL fLd
  exact (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((w1.const_mul 221184).fun_sub (w2.const_mul 221184)).fun_add (w3.const_mul 73728)).fun_add (w4.const_mul 6144)).fun_sub (w5.const_mul 18432)).fun_add (w6.const_mul 18432)).fun_sub (w7.const_mul 6144)).fun_sub (w8.const_mul 18432)).fun_add (w9.const_mul 55296)).fun_sub (w10.const_mul 55296)).fun_add (w11.const_mul 18432)).fun_add (w12.const_mul 18432)).fun_sub (w13.const_mul 55296)).fun_add (w14.const_mul 55296)).fun_sub (w15.const_mul 18432)).fun_sub (w16.const_mul 6144)).fun_add (w17.const_mul 18432)).fun_sub (w18.const_mul 18432)).fun_add (w19.const_mul 6144)).fun_add (w20.const_mul 221184)).fun_sub (w21.const_mul 221184)).fun_add (w22.const_mul 73728)).fun_sub (w23.const_mul 110592)).fun_sub (w24.const_mul 110592)).fun_add (w25.const_mul 6144)).fun_sub (w26.const_mul 18432)).fun_add (w27.const_mul 18432)).fun_sub (w28.const_mul 6144)).fun_sub (w29.const_mul 18432)).fun_add (w30.const_mul 55296)).fun_sub (w31.const_mul 55296)).fun_add (w32.const_mul 18432)).fun_add (w33.const_mul 18432)).fun_sub (w34.const_mul 55296)).fun_add (w35.const_mul 55296)).fun_sub (w36.const_mul 18432)).fun_sub (w37.const_mul 6144)).fun_add (w38.const_mul 18432)).fun_sub (w39.const_mul 18432)).fun_add (w40.const_mul 6144)).fun_sub (w41.const_mul 110592)).fun_sub (w42.const_mul 110592)).fun_sub (w43.const_mul 614400)).fun_add (w44.const_mul 516096)).fun_add (w45.const_mul 147456)).fun_sub (w46.const_mul 49152)).fun_sub (w47.const_mul 589824)).fun_add (w48.const_mul 516096)).fun_add (w49.const_mul 147456)).fun_sub (w50.const_mul 73728)).fun_sub (w51.const_mul 24576)).fun_add (w52.const_mul 73728)).fun_sub (w53.const_mul 73728)).fun_add (w54.const_mul 24576)).fun_add (w55.const_mul 73728)).fun_add (w56.const_mul 73728)).fun_sub (w57.const_mul 73728)).fun_sub (w58.const_mul 73728)).fun_add (w59.const_mul 221184)).fun_sub (w60.const_mul 221184)).fun_add (w61.const_mul 73728)).fun_sub (w62.const_mul 110592)).fun_sub (w63.const_mul 110592)).fun_sub (w64.const_mul 626688)).fun_add (w65.const_mul 552960)).fun_add (w66.const_mul 110592)).fun_sub (w67.const_mul 36864)).fun_add (w68.const_mul 147456)).fun_add (w69.const_mul 184320)).fun_sub (w70.const_mul 110592)).fun_sub (w71.const_mul 110592))

end Tower.C6
