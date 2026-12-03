import Mathlib
import Tower.C6.DFayInt

/-!
# The Gram rung, step 13 (part 4): the antiderivative `Ψ̃_H` of the product part of `f_L'`

Written by `tools/gen_product.py`.  By Lemma R′ (waves C6-L72 to L74) each word `e RI2(L_k(a t), L_l(b t))` of `fL2` has the product
part `e (ε_k/π) c_L (1/2) Π̃(K, b t; L, a t)` (`K = k - 1`, `L = l - 1`; `Π̃₀` at the level-1 letters), so the product part of `fL2 t` is
`Wprod t / (2π)`.  The matching (exact linear algebra over the product symbols, recomputed by the generator) is
**`product_match`**: `2 Wprod = PsiSD - 4 γ₅ I₃ - 4 γ₇ I₅`, where `PsiSD` collects the derivative columns (Lemma D′: `d/dt PsiS = 2π PsiSD`,
`hasDerivAt_PsiS`) and `I_j` the Fay columns `dFAY_{0,j}(-t, -2t)` (`intfay_j`, read at `(t, 2t)`).  Hence **`product_part`**:
`Wprod t / (2π) = Ψ̃_H'(t) - (γ₅/π) I₃(t) - (γ₇/π) I₅(t)` with `Ψ̃_H = PsiS / (8π²)` (`hasDerivAt_PsiH`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- Lemma D′ with clean numerals. -/
theorem hD_PiT {A B A' B' n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : 2 ≤ n) (hA' : A' = A + 1) (hB' : B' = B + 1)
    {sA sB : ℝ} (hsA : sK A = sA) (hsB : sK B = sB) {a b t0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha0 : 0 < a * t0) (ha1 : a * t0 < 1) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT A B (a * t) (b * t) n)
      (2 * π * (a * sA * PiT A' B (a * t0) (b * t0) n + b * sB * PiT A B' (a * t0) (b * t0) n)) t0 := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hA' hB' hsA hsB
  exact hasDerivAt_PiT i j m ha hb ha0 ha1 hb0 hb1

/-- Lemma D′ at level 1 with clean numerals. -/
theorem hD_PiT0 {A B B' n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + 2 ≤ n) (hB' : B' = B + 1) {sB : ℝ}
    (hsB : sK B = sB) {b t0 : ℝ} (hb : 0 < b) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT0 A B (b * t) n) (2 * π * (b * sB * PiT0 A B' (b * t0) n)) t0 := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  subst hB' hsB
  exact hasDerivAt_PiT0 i j n (by omega) hb hb0 hb1

/-- The words' product combination: the product part of `fL2 t` is `Wprod t / (2π)`. -/
noncomputable def Wprod (t : ℝ) : ℝ :=
  ((-13824 : ℝ) / 5) * PiT 1 2 (3 * t) (3 * t) 2
  + ((13824 : ℝ) / 5) * PiT 2 1 (3 * t) (3 * t) 2
  + (55296 : ℝ) * PiT 1 4 t t 4
  + (-55296 : ℝ) * PiT 1 4 (2 * t) t 4
  + (18432 : ℝ) * PiT 1 4 (3 * t) t 4
  + (-27648 : ℝ) * PiT 1 4 t (3 * t) 4
  + (-27648 : ℝ) * PiT 1 4 (2 * t) (3 * t) 4
  + (147456 : ℝ) * PiT0 2 3 t 4
  + (-129024 : ℝ) * PiT 2 3 t t 4
  + (-36864 : ℝ) * PiT 2 3 (2 * t) t 4
  + (18432 : ℝ) * PiT 2 3 (3 * t) t 4
  + (-18432 : ℝ) * PiT0 2 3 (2 * t) 4
  + (-18432 : ℝ) * PiT 2 3 t (2 * t) 4
  + (18432 : ℝ) * PiT 2 3 (2 * t) (2 * t) 4
  + (18432 : ℝ) * PiT 2 3 (3 * t) (2 * t) 4
  + (27648 : ℝ) * PiT 4 1 (3 * t) t 4
  + (27648 : ℝ) * PiT 4 1 (3 * t) (2 * t) 4
  + (-6144 : ℝ) * PiT0 2 5 t 6
  + (6144 : ℝ) * PiT 2 5 (3 * t) t 6
  + (-24576 : ℝ) * PiT0 2 5 (2 * t) 6
  + (24576 : ℝ) * PiT 2 5 (3 * t) (2 * t) 6
  + (-15360 : ℝ) * PiT0 2 5 (3 * t) 6
  + (-129024 : ℝ) * PiT 2 5 t (3 * t) 6
  + (-92160 : ℝ) * PiT 2 5 (2 * t) (3 * t) 6
  + ((21504 : ℝ) / 5) * PiT 2 5 (3 * t) (3 * t) 6
  + (-147456 : ℝ) * PiT0 4 3 t 6
  + (-55296 : ℝ) * PiT 4 3 t t 6
  + (55296 : ℝ) * PiT 4 3 (2 * t) t 6
  + (-129024 : ℝ) * PiT 4 3 (3 * t) t 6
  + (-184320 : ℝ) * PiT0 4 3 (2 * t) 6
  + (55296 : ℝ) * PiT 4 3 t (2 * t) 6
  + (-55296 : ℝ) * PiT 4 3 (2 * t) (2 * t) 6
  + (-92160 : ℝ) * PiT 4 3 (3 * t) (2 * t) 6
  + (6144 : ℝ) * PiT0 4 3 (3 * t) 6
  + (-18432 : ℝ) * PiT 4 3 t (3 * t) 6
  + (18432 : ℝ) * PiT 4 3 (2 * t) (3 * t) 6
  + (-6144 : ℝ) * PiT 4 3 (3 * t) (3 * t) 6

/-- `Σ_q d_q Π̃(A, a t; B, b t)` over the derivative columns of the matching. -/
noncomputable def PsiS (t : ℝ) : ℝ :=
  (110592 : ℝ) * PiT 1 3 (1 * t) (1 * t) 4
  + (-331776 : ℝ) * PiT 1 3 (1 * t) (2 * t) 4
  + (221184 : ℝ) * PiT 1 3 (1 * t) (3 * t) 4
  + (-110592 : ℝ) * PiT 1 3 (2 * t) (1 * t) 4
  + (221184 : ℝ) * PiT 1 3 (2 * t) (3 * t) 4
  + (36864 : ℝ) * PiT 1 3 (3 * t) (1 * t) 4
  + (331776 : ℝ) * PiT 1 3 (3 * t) (2 * t) 4
  + (-294912 : ℝ) * PiT0 2 2 (1 * t) 4
  + (18432 : ℝ) * PiT0 2 2 (2 * t) 4
  + (184320 : ℝ) * PiT 2 2 (1 * t) (1 * t) 4
  + (-147456 : ℝ) * PiT 2 2 (1 * t) (2 * t) 4
  + (73728 : ℝ) * PiT 2 2 (1 * t) (3 * t) 4
  + (-9216 : ℝ) * PiT 2 2 (2 * t) (2 * t) 4
  + (-516096 : ℝ) * PiT 2 2 (2 * t) (3 * t) 4
  + (221184 : ℝ) * PiT 1 5 (1 * t) (2 * t) 6
  + (-147456 : ℝ) * PiT 1 5 (1 * t) (3 * t) 6
  + (-147456 : ℝ) * PiT 1 5 (2 * t) (3 * t) 6
  + (-221184 : ℝ) * PiT 1 5 (3 * t) (2 * t) 6
  + (12288 : ℝ) * PiT0 2 4 (1 * t) 6
  + (24576 : ℝ) * PiT0 2 4 (2 * t) 6
  + (10240 : ℝ) * PiT0 2 4 (3 * t) 6
  + (294912 : ℝ) * PiT0 4 2 (1 * t) 6
  + (110592 : ℝ) * PiT 2 4 (1 * t) (2 * t) 6
  + (36864 : ℝ) * PiT 2 4 (1 * t) (3 * t) 6
  + (184320 : ℝ) * PiT0 4 2 (2 * t) 6
  + (700416 : ℝ) * PiT 2 4 (2 * t) (3 * t) 6
  + (-4096 : ℝ) * PiT0 4 2 (3 * t) 6
  + (-12288 : ℝ) * PiT 2 4 (3 * t) (1 * t) 6
  + (749568 : ℝ) * PiT 2 4 (3 * t) (2 * t) 6
  + ((-14336 : ℝ) / 5) * PiT 2 4 (3 * t) (3 * t) 6
  + (-55296 : ℝ) * PiT 3 3 (1 * t) (1 * t) 6
  + (110592 : ℝ) * PiT 3 3 (1 * t) (2 * t) 6
  + (-73728 : ℝ) * PiT 3 3 (1 * t) (3 * t) 6
  + (-27648 : ℝ) * PiT 3 3 (2 * t) (2 * t) 6
  + (-1069056 : ℝ) * PiT 3 3 (2 * t) (3 * t) 6
  + ((-17408 : ℝ) / 5) * PiT 3 3 (3 * t) (3 * t) 6

/-- `d/dt PsiS = 2π PsiSD`. -/
noncomputable def PsiSD (t : ℝ) : ℝ :=
  (110592 : ℝ) * PiT 2 3 (1 * t) (1 * t) 4
  + (110592 : ℝ) * PiT 1 4 (1 * t) (1 * t) 4
  + (-331776 : ℝ) * PiT 2 3 (1 * t) (2 * t) 4
  + (-663552 : ℝ) * PiT 1 4 (1 * t) (2 * t) 4
  + (221184 : ℝ) * PiT 2 3 (1 * t) (3 * t) 4
  + (663552 : ℝ) * PiT 1 4 (1 * t) (3 * t) 4
  + (-221184 : ℝ) * PiT 2 3 (2 * t) (1 * t) 4
  + (-110592 : ℝ) * PiT 1 4 (2 * t) (1 * t) 4
  + (442368 : ℝ) * PiT 2 3 (2 * t) (3 * t) 4
  + (663552 : ℝ) * PiT 1 4 (2 * t) (3 * t) 4
  + (110592 : ℝ) * PiT 2 3 (3 * t) (1 * t) 4
  + (36864 : ℝ) * PiT 1 4 (3 * t) (1 * t) 4
  + (995328 : ℝ) * PiT 2 3 (3 * t) (2 * t) 4
  + (663552 : ℝ) * PiT 1 4 (3 * t) (2 * t) 4
  + (294912 : ℝ) * PiT0 2 3 (1 * t) 4
  + (-36864 : ℝ) * PiT0 2 3 (2 * t) 4
  + (-184320 : ℝ) * PiT 3 2 (1 * t) (1 * t) 4
  + (-184320 : ℝ) * PiT 2 3 (1 * t) (1 * t) 4
  + (147456 : ℝ) * PiT 3 2 (1 * t) (2 * t) 4
  + (294912 : ℝ) * PiT 2 3 (1 * t) (2 * t) 4
  + (-73728 : ℝ) * PiT 3 2 (1 * t) (3 * t) 4
  + (-221184 : ℝ) * PiT 2 3 (1 * t) (3 * t) 4
  + (18432 : ℝ) * PiT 3 2 (2 * t) (2 * t) 4
  + (18432 : ℝ) * PiT 2 3 (2 * t) (2 * t) 4
  + (1032192 : ℝ) * PiT 3 2 (2 * t) (3 * t) 4
  + (1548288 : ℝ) * PiT 2 3 (2 * t) (3 * t) 4
  + (221184 : ℝ) * PiT 2 5 (1 * t) (2 * t) 6
  + (442368 : ℝ) * PiT 1 6 (1 * t) (2 * t) 6
  + (-147456 : ℝ) * PiT 2 5 (1 * t) (3 * t) 6
  + (-442368 : ℝ) * PiT 1 6 (1 * t) (3 * t) 6
  + (-294912 : ℝ) * PiT 2 5 (2 * t) (3 * t) 6
  + (-442368 : ℝ) * PiT 1 6 (2 * t) (3 * t) 6
  + (-663552 : ℝ) * PiT 2 5 (3 * t) (2 * t) 6
  + (-442368 : ℝ) * PiT 1 6 (3 * t) (2 * t) 6
  + (-12288 : ℝ) * PiT0 2 5 (1 * t) 6
  + (-49152 : ℝ) * PiT0 2 5 (2 * t) 6
  + (-30720 : ℝ) * PiT0 2 5 (3 * t) 6
  + (-294912 : ℝ) * PiT0 4 3 (1 * t) 6
  + (-110592 : ℝ) * PiT 3 4 (1 * t) (2 * t) 6
  + (-221184 : ℝ) * PiT 2 5 (1 * t) (2 * t) 6
  + (-36864 : ℝ) * PiT 3 4 (1 * t) (3 * t) 6
  + (-110592 : ℝ) * PiT 2 5 (1 * t) (3 * t) 6
  + (-368640 : ℝ) * PiT0 4 3 (2 * t) 6
  + (-1400832 : ℝ) * PiT 3 4 (2 * t) (3 * t) 6
  + (-2101248 : ℝ) * PiT 2 5 (2 * t) (3 * t) 6
  + (12288 : ℝ) * PiT0 4 3 (3 * t) 6
  + (36864 : ℝ) * PiT 3 4 (3 * t) (1 * t) 6
  + (12288 : ℝ) * PiT 2 5 (3 * t) (1 * t) 6
  + (-2248704 : ℝ) * PiT 3 4 (3 * t) (2 * t) 6
  + (-1499136 : ℝ) * PiT 2 5 (3 * t) (2 * t) 6
  + ((43008 : ℝ) / 5) * PiT 3 4 (3 * t) (3 * t) 6
  + ((43008 : ℝ) / 5) * PiT 2 5 (3 * t) (3 * t) 6
  + (-55296 : ℝ) * PiT 4 3 (1 * t) (1 * t) 6
  + (-55296 : ℝ) * PiT 3 4 (1 * t) (1 * t) 6
  + (110592 : ℝ) * PiT 4 3 (1 * t) (2 * t) 6
  + (221184 : ℝ) * PiT 3 4 (1 * t) (2 * t) 6
  + (-73728 : ℝ) * PiT 4 3 (1 * t) (3 * t) 6
  + (-221184 : ℝ) * PiT 3 4 (1 * t) (3 * t) 6
  + (-55296 : ℝ) * PiT 4 3 (2 * t) (2 * t) 6
  + (-55296 : ℝ) * PiT 3 4 (2 * t) (2 * t) 6
  + (-2138112 : ℝ) * PiT 4 3 (2 * t) (3 * t) 6
  + (-3207168 : ℝ) * PiT 3 4 (2 * t) (3 * t) 6
  + ((-52224 : ℝ) / 5) * PiT 4 3 (3 * t) (3 * t) 6
  + ((-52224 : ℝ) / 5) * PiT 3 4 (3 * t) (3 * t) 6

/-- **The antiderivative of the product part**: `Ψ̃_H = PsiS / (8π²)`. -/
noncomputable def PsiH (t : ℝ) : ℝ := PsiS t / (8 * π ^ 2)

/-- The Fay column `I_3(t) = ∫ Z^4 · 2 (qs_{3,1}(3t) + qs_{3,1}(2t)) dZ`. -/
noncomputable def Ifay3 (t : ℝ) : ℝ :=
  ∫ Z in Ioi (0 : ℝ), Z ^ 4 * (2 * (qs 3 1 (3 * t) Z + qs 3 1 (2 * t) Z))

/-- The Fay column `I_5(t) = ∫ Z^6 · 2 (qs_{5,1}(3t) + qs_{5,1}(2t)) dZ`. -/
noncomputable def Ifay5 (t : ℝ) : ℝ :=
  ∫ Z in Ioi (0 : ℝ), Z ^ 6 * (2 * (qs 5 1 (3 * t) Z + qs 5 1 (2 * t) Z))

set_option maxHeartbeats 1600000 in
/-- `d/dt PsiS = 2π PsiSD` on `(0, 1/3)` (Lemma D′, `hD_PiT`, `hD_PiT0`). -/
theorem hasDerivAt_PsiS {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt PsiS (2 * π * PsiSD t) t := by
  have w1 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 1) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w2 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 1) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w3 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 1) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w4 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 2) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w5 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 2) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w6 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 3) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w7 := hD_PiT (A := 1) (B := 3) (A' := 2) (B' := 4) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_three (a := 3) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w8 := hD_PiT0 (A := 2) (B := 2) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_two (b := 1) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w9 := hD_PiT0 (A := 2) (B := 2) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_two (b := 2) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w10 := hD_PiT (A := 2) (B := 2) (A' := 3) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_two (a := 1) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w11 := hD_PiT (A := 2) (B := 2) (A' := 3) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_two (a := 1) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w12 := hD_PiT (A := 2) (B := 2) (A' := 3) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_two (a := 1) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w13 := hD_PiT (A := 2) (B := 2) (A' := 3) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_two (a := 2) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w14 := hD_PiT (A := 2) (B := 2) (A' := 3) (B' := 3) (n := 4) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_two (a := 2) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w15 := hD_PiT (A := 1) (B := 5) (A' := 2) (B' := 6) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_five (a := 1) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w16 := hD_PiT (A := 1) (B := 5) (A' := 2) (B' := 6) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_five (a := 1) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w17 := hD_PiT (A := 1) (B := 5) (A' := 2) (B' := 6) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_five (a := 2) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w18 := hD_PiT (A := 1) (B := 5) (A' := 2) (B' := 6) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_one sK_five (a := 3) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w19 := hD_PiT0 (A := 2) (B := 4) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_four (b := 1) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w20 := hD_PiT0 (A := 2) (B := 4) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_four (b := 2) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w21 := hD_PiT0 (A := 2) (B := 4) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_four (b := 3) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w22 := hD_PiT0 (A := 4) (B := 2) (B' := 3) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_two (b := 1) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w23 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 1) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w24 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 1) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w25 := hD_PiT0 (A := 4) (B := 2) (B' := 3) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_two (b := 2) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w26 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 2) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w27 := hD_PiT0 (A := 4) (B := 2) (B' := 3) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl sK_two (b := 3) (t0 := t) (by norm_num) (by linarith) (by linarith)
  have w28 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 3) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w29 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 3) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w30 := hD_PiT (A := 2) (B := 4) (A' := 3) (B' := 5) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_two sK_four (a := 3) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w31 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 1) (b := 1) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w32 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 1) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w33 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 1) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w34 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 2) (b := 2) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w35 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 2) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w36 := hD_PiT (A := 3) (B := 3) (A' := 4) (B' := 4) (n := 6) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl sK_three sK_three (a := 3) (b := 3) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have h : HasDerivAt PsiS
      ((110592 : ℝ) * (2 * π * (1 * 1 * PiT 2 3 (1 * t) (1 * t) 4 + 1 * 1 * PiT 1 4 (1 * t) (1 * t) 4)) + (-331776 : ℝ) * (2 * π * (1 * 1 * PiT 2 3 (1 * t) (2 * t) 4 + 2 * 1 * PiT 1 4 (1 * t) (2 * t) 4)) + (221184 : ℝ) * (2 * π * (1 * 1 * PiT 2 3 (1 * t) (3 * t) 4 + 3 * 1 * PiT 1 4 (1 * t) (3 * t) 4)) + (-110592 : ℝ) * (2 * π * (2 * 1 * PiT 2 3 (2 * t) (1 * t) 4 + 1 * 1 * PiT 1 4 (2 * t) (1 * t) 4)) + (221184 : ℝ) * (2 * π * (2 * 1 * PiT 2 3 (2 * t) (3 * t) 4 + 3 * 1 * PiT 1 4 (2 * t) (3 * t) 4)) + (36864 : ℝ) * (2 * π * (3 * 1 * PiT 2 3 (3 * t) (1 * t) 4 + 1 * 1 * PiT 1 4 (3 * t) (1 * t) 4)) + (331776 : ℝ) * (2 * π * (3 * 1 * PiT 2 3 (3 * t) (2 * t) 4 + 2 * 1 * PiT 1 4 (3 * t) (2 * t) 4)) + (-294912 : ℝ) * (2 * π * (1 * (-1) * PiT0 2 3 (1 * t) 4)) + (18432 : ℝ) * (2 * π * (2 * (-1) * PiT0 2 3 (2 * t) 4)) + (184320 : ℝ) * (2 * π * (1 * (-1) * PiT 3 2 (1 * t) (1 * t) 4 + 1 * (-1) * PiT 2 3 (1 * t) (1 * t) 4)) + (-147456 : ℝ) * (2 * π * (1 * (-1) * PiT 3 2 (1 * t) (2 * t) 4 + 2 * (-1) * PiT 2 3 (1 * t) (2 * t) 4)) + (73728 : ℝ) * (2 * π * (1 * (-1) * PiT 3 2 (1 * t) (3 * t) 4 + 3 * (-1) * PiT 2 3 (1 * t) (3 * t) 4)) + (-9216 : ℝ) * (2 * π * (2 * (-1) * PiT 3 2 (2 * t) (2 * t) 4 + 2 * (-1) * PiT 2 3 (2 * t) (2 * t) 4)) + (-516096 : ℝ) * (2 * π * (2 * (-1) * PiT 3 2 (2 * t) (3 * t) 4 + 3 * (-1) * PiT 2 3 (2 * t) (3 * t) 4)) + (221184 : ℝ) * (2 * π * (1 * 1 * PiT 2 5 (1 * t) (2 * t) 6 + 2 * 1 * PiT 1 6 (1 * t) (2 * t) 6)) + (-147456 : ℝ) * (2 * π * (1 * 1 * PiT 2 5 (1 * t) (3 * t) 6 + 3 * 1 * PiT 1 6 (1 * t) (3 * t) 6)) + (-147456 : ℝ) * (2 * π * (2 * 1 * PiT 2 5 (2 * t) (3 * t) 6 + 3 * 1 * PiT 1 6 (2 * t) (3 * t) 6)) + (-221184 : ℝ) * (2 * π * (3 * 1 * PiT 2 5 (3 * t) (2 * t) 6 + 2 * 1 * PiT 1 6 (3 * t) (2 * t) 6)) + (12288 : ℝ) * (2 * π * (1 * (-1) * PiT0 2 5 (1 * t) 6)) + (24576 : ℝ) * (2 * π * (2 * (-1) * PiT0 2 5 (2 * t) 6)) + (10240 : ℝ) * (2 * π * (3 * (-1) * PiT0 2 5 (3 * t) 6)) + (294912 : ℝ) * (2 * π * (1 * (-1) * PiT0 4 3 (1 * t) 6)) + (110592 : ℝ) * (2 * π * (1 * (-1) * PiT 3 4 (1 * t) (2 * t) 6 + 2 * (-1) * PiT 2 5 (1 * t) (2 * t) 6)) + (36864 : ℝ) * (2 * π * (1 * (-1) * PiT 3 4 (1 * t) (3 * t) 6 + 3 * (-1) * PiT 2 5 (1 * t) (3 * t) 6)) + (184320 : ℝ) * (2 * π * (2 * (-1) * PiT0 4 3 (2 * t) 6)) + (700416 : ℝ) * (2 * π * (2 * (-1) * PiT 3 4 (2 * t) (3 * t) 6 + 3 * (-1) * PiT 2 5 (2 * t) (3 * t) 6)) + (-4096 : ℝ) * (2 * π * (3 * (-1) * PiT0 4 3 (3 * t) 6)) + (-12288 : ℝ) * (2 * π * (3 * (-1) * PiT 3 4 (3 * t) (1 * t) 6 + 1 * (-1) * PiT 2 5 (3 * t) (1 * t) 6)) + (749568 : ℝ) * (2 * π * (3 * (-1) * PiT 3 4 (3 * t) (2 * t) 6 + 2 * (-1) * PiT 2 5 (3 * t) (2 * t) 6)) + ((-14336 : ℝ) / 5) * (2 * π * (3 * (-1) * PiT 3 4 (3 * t) (3 * t) 6 + 3 * (-1) * PiT 2 5 (3 * t) (3 * t) 6)) + (-55296 : ℝ) * (2 * π * (1 * 1 * PiT 4 3 (1 * t) (1 * t) 6 + 1 * 1 * PiT 3 4 (1 * t) (1 * t) 6)) + (110592 : ℝ) * (2 * π * (1 * 1 * PiT 4 3 (1 * t) (2 * t) 6 + 2 * 1 * PiT 3 4 (1 * t) (2 * t) 6)) + (-73728 : ℝ) * (2 * π * (1 * 1 * PiT 4 3 (1 * t) (3 * t) 6 + 3 * 1 * PiT 3 4 (1 * t) (3 * t) 6)) + (-27648 : ℝ) * (2 * π * (2 * 1 * PiT 4 3 (2 * t) (2 * t) 6 + 2 * 1 * PiT 3 4 (2 * t) (2 * t) 6)) + (-1069056 : ℝ) * (2 * π * (2 * 1 * PiT 4 3 (2 * t) (3 * t) 6 + 3 * 1 * PiT 3 4 (2 * t) (3 * t) 6)) + ((-17408 : ℝ) / 5) * (2 * π * (3 * 1 * PiT 4 3 (3 * t) (3 * t) 6 + 3 * 1 * PiT 3 4 (3 * t) (3 * t) 6))) t := by
    unfold PsiS
    refine HasDerivAt.fun_add ?_ (w36.const_mul _)
    refine HasDerivAt.fun_add ?_ (w35.const_mul _)
    refine HasDerivAt.fun_add ?_ (w34.const_mul _)
    refine HasDerivAt.fun_add ?_ (w33.const_mul _)
    refine HasDerivAt.fun_add ?_ (w32.const_mul _)
    refine HasDerivAt.fun_add ?_ (w31.const_mul _)
    refine HasDerivAt.fun_add ?_ (w30.const_mul _)
    refine HasDerivAt.fun_add ?_ (w29.const_mul _)
    refine HasDerivAt.fun_add ?_ (w28.const_mul _)
    refine HasDerivAt.fun_add ?_ (w27.const_mul _)
    refine HasDerivAt.fun_add ?_ (w26.const_mul _)
    refine HasDerivAt.fun_add ?_ (w25.const_mul _)
    refine HasDerivAt.fun_add ?_ (w24.const_mul _)
    refine HasDerivAt.fun_add ?_ (w23.const_mul _)
    refine HasDerivAt.fun_add ?_ (w22.const_mul _)
    refine HasDerivAt.fun_add ?_ (w21.const_mul _)
    refine HasDerivAt.fun_add ?_ (w20.const_mul _)
    refine HasDerivAt.fun_add ?_ (w19.const_mul _)
    refine HasDerivAt.fun_add ?_ (w18.const_mul _)
    refine HasDerivAt.fun_add ?_ (w17.const_mul _)
    refine HasDerivAt.fun_add ?_ (w16.const_mul _)
    refine HasDerivAt.fun_add ?_ (w15.const_mul _)
    refine HasDerivAt.fun_add ?_ (w14.const_mul _)
    refine HasDerivAt.fun_add ?_ (w13.const_mul _)
    refine HasDerivAt.fun_add ?_ (w12.const_mul _)
    refine HasDerivAt.fun_add ?_ (w11.const_mul _)
    refine HasDerivAt.fun_add ?_ (w10.const_mul _)
    refine HasDerivAt.fun_add ?_ (w9.const_mul _)
    refine HasDerivAt.fun_add ?_ (w8.const_mul _)
    refine HasDerivAt.fun_add ?_ (w7.const_mul _)
    refine HasDerivAt.fun_add ?_ (w6.const_mul _)
    refine HasDerivAt.fun_add ?_ (w5.const_mul _)
    refine HasDerivAt.fun_add ?_ (w4.const_mul _)
    refine HasDerivAt.fun_add ?_ (w3.const_mul _)
    refine HasDerivAt.fun_add ?_ (w2.const_mul _)
    exact w1.const_mul _
  refine h.congr_deriv ?_
  unfold PsiSD
  ring

/-- `Ψ̃_H' = PsiSD / (4π)`. -/
theorem hasDerivAt_PsiH {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt PsiH (PsiSD t / (4 * π)) t := by
  have h := (hasDerivAt_PsiS ht0 ht1).div_const (8 * π ^ 2)
  refine h.congr_deriv ?_
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- **The matching** (exact): `2 Wprod = PsiSD - 4 γ₅ I₃ - 4 γ₇ I₅` on `(0, 1/3)`. -/
theorem product_match {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    2 * Wprod t = PsiSD t - 4 * (-165888 : ℝ) * Ifay3 t - 4 * (110592 : ℝ) * Ifay5 t := by
  have h3 := intfay_3_4 (x1 := t) (x2 := 2 * t) ht0 (by linarith) (by linarith)
  rw [show t + 2 * t = 3 * t by ring] at h3
  simp only [one_mul] at h3
  have h5 := intfay_5_6 (x1 := t) (x2 := 2 * t) ht0 (by linarith) (by linarith)
  rw [show t + 2 * t = 3 * t by ring] at h5
  simp only [one_mul] at h5
  unfold Wprod PsiSD Ifay3 Ifay5
  simp only [one_mul]
  linear_combination (663552 : ℝ) * h3
    + (-442368 : ℝ) * h5
    + ((27648 : ℝ) / 5) * PiT_comm 2 1 (3 * t) (3 * t) 2
    + (718848 : ℝ) * PiT_comm 4 1 (3 * t) t 4
    + (718848 : ℝ) * PiT_comm 4 1 (3 * t) (2 * t) 4
    + (-55296 : ℝ) * PiT_comm 4 3 t t 6
    + (110592 : ℝ) * PiT_comm 4 3 (2 * t) t 6
    + (-258048 : ℝ) * PiT_comm 4 3 (3 * t) t 6
    + (-55296 : ℝ) * PiT_comm 4 3 (2 * t) (2 * t) 6
    + (-4608000 : ℝ) * PiT_comm 4 3 (3 * t) (2 * t) 6
    + (36864 : ℝ) * PiT_comm 4 3 t (3 * t) 6
    + (2174976 : ℝ) * PiT_comm 4 3 (2 * t) (3 * t) 6
    + ((-9216 : ℝ) / 5) * PiT_comm 4 3 (3 * t) (3 * t) 6
    + (184320 : ℝ) * PiT_comm 3 2 t t 4
    + (-147456 : ℝ) * PiT_comm 3 2 t (2 * t) 4
    + (73728 : ℝ) * PiT_comm 3 2 t (3 * t) 4
    + (-18432 : ℝ) * PiT_comm 3 2 (2 * t) (2 * t) 4
    + (-1032192 : ℝ) * PiT_comm 3 2 (2 * t) (3 * t) 4
    + (1990656 : ℝ) * PiT_comm 3 2 (3 * t) (2 * t) 4
    + (-442368 : ℝ) * PiT_comm 6 1 (3 * t) (2 * t) 6
    + (-2211840 : ℝ) * PiT_comm 5 2 (3 * t) (2 * t) 6
    + (-442368 : ℝ) * PiT_comm 6 1 (3 * t) t 6

/-- **The product part of `f_L'`**: `Wprod t / (2π) = Ψ̃_H'(t) - (γ₅/π) I₃(t) - (γ₇/π) I₅(t)`. -/
theorem product_part {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    Wprod t / (2 * π) = PsiSD t / (4 * π) - (-165888 : ℝ) / π * Ifay3 t - (110592 : ℝ) / π * Ifay5 t := by
  have h := product_match ht0 ht1
  have hπ : π ≠ 0 := Real.pi_ne_zero
  rw [show Wprod t = (PsiSD t - 4 * (-165888 : ℝ) * Ifay3 t - 4 * (110592 : ℝ) * Ifay5 t) / 2 by linarith [h]]
  field_simp
  ring

end Tower.C6
