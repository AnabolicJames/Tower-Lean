import Mathlib
import Tower.C6.LetterIBP

/-!
# The Gram rung, step 9 (part 9b): finite combinations of letters in `RI₂`

`RI₂` is linear in each place over finite families of letters (`RI2_sum_left`, `RI2_sum_right`), so a pointwise linear
relation between letters gives the same relation between the two-letter words (`RI2_relation_left`,
`RI2_relation_right`).  Families are indexed by `Fin N` and given as vectors `![…]`; `isLetter_vecCons` builds the
hypothesis that every entry is a letter.  The products of a letter with a primitive are letters (`IsLetter.mul_prim`,
`IsLetter.prim_mul`), the primitives `lO 1 x - cone x`, `-lE 2 x`, `lO 3 x`, `-lE 4 x` having pure-power behaviour
(`hasPP_prim_two`, …).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Vanishing letters -/

theorem RI2_eq_zero_left {f g : ℝ → ℝ} (hf : ∀ y, 0 < y → f y = 0) : RI2 f g = 0 := by
  have h2 : ∀ t, 0 < t → f t * rp g t = 0 := fun t ht => by
    rw [hf t ht, zero_mul]
  have h1 : ∀ y, 0 < y → rp (fun y => f y * rp g y) y = 0 := fun y hy => by
    rw [rp_congr h2 hy, rp_zero]
  unfold RI2
  rw [CTzero_congr (G := fun _ => (0 : ℝ)) h1, CTzero_zero]

theorem RI2_eq_zero_right {f g : ℝ → ℝ} (hg : ∀ y, 0 < y → g y = 0) : RI2 f g = 0 := by
  have h2 : ∀ t, 0 < t → f t * rp g t = 0 := fun t ht => by
    rw [rp_congr hg ht, rp_zero, mul_zero]
  have h1 : ∀ y, 0 < y → rp (fun y => f y * rp g y) y = 0 := fun y hy => by
    rw [rp_congr h2 hy, rp_zero]
  unfold RI2
  rw [CTzero_congr (G := fun _ => (0 : ℝ)) h1, CTzero_zero]

theorem isLetter_zero : IsLetter (fun _ => (0 : ℝ)) :=
  ⟨0, 0, isPP_zero, Polynomial.coeff_zero 0, Polynomial.coeff_zero 1⟩

/-! ### Families of letters -/

theorem isLetter_vecEmpty (v : Fin 0 → ℝ → ℝ) : ∀ i, IsLetter (v i) := fun i => i.elim0

theorem isLetter_vecCons {n : ℕ} {f : ℝ → ℝ} {v : Fin n → ℝ → ℝ} (hf : IsLetter f) (hv : ∀ i, IsLetter (v i)) :
    ∀ i, IsLetter (Matrix.vecCons f v i) := by
  intro i
  induction i using Fin.cases with
  | zero =>
    rw [Matrix.cons_val_zero]
    exact hf
  | succ j =>
    rw [Matrix.cons_val_succ]
    exact hv j

/-! ### Finite combinations in one place -/

theorem RI2_sum_left_aux : ∀ (N : ℕ) (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ i, IsLetter (P i)) → IsLetter g →
    IsLetter (fun y => ∑ i, a i * P i y) ∧ RI2 (fun y => ∑ i, a i * P i y) g = ∑ i, a i * RI2 (P i) g := by
  intro N
  induction N with
  | zero =>
    intro a P g _ _
    have hz : ∀ y : ℝ, 0 < y → (∑ i : Fin 0, a i * P i y) = 0 := fun y _ => Fin.sum_univ_zero _
    refine ⟨isLetter_zero.congr (fun y hy => (hz y hy).symm), ?_⟩
    rw [RI2_eq_zero_left hz, Fin.sum_univ_zero]
  | succ N ih =>
    intro a P g hP hg
    have hrec := ih (fun i => a i.succ) (fun i => P i.succ) g (fun i => hP i.succ) hg
    have hl : IsLetter (fun y => ∑ i : Fin N, a i.succ * P i.succ y) := hrec.1
    have he : RI2 (fun y => ∑ i : Fin N, a i.succ * P i.succ y) g = ∑ i : Fin N, a i.succ * RI2 (P i.succ) g :=
      hrec.2
    have h0 : IsLetter (fun y => a 0 * P 0 y) := (hP 0).const_mul (a 0)
    have hs : ∀ y : ℝ, 0 < y →
        (∑ i : Fin (N + 1), a i * P i y) = a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y :=
      fun y _ => Fin.sum_univ_succ (fun i => a i * P i y)
    refine ⟨(h0.add hl).congr (fun y hy => (hs y hy).symm), ?_⟩
    have e1 : RI2 (fun y => ∑ i : Fin (N + 1), a i * P i y) g
        = RI2 (fun y => a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y) g :=
      RI2_congr hs (fun _ _ => rfl)
    have e2 : RI2 (fun y => a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y) g
        = RI2 (fun y => a 0 * P 0 y) g + RI2 (fun y => ∑ i : Fin N, a i.succ * P i.succ y) g :=
      RI2_add_left h0 hl hg
    have e3 : RI2 (fun y => a 0 * P 0 y) g = a 0 * RI2 (P 0) g := RI2_const_mul_left (hP 0) hg (a 0)
    have e4 : ∑ i : Fin (N + 1), a i * RI2 (P i) g
        = a 0 * RI2 (P 0) g + ∑ i : Fin N, a i.succ * RI2 (P i.succ) g :=
      Fin.sum_univ_succ (fun i => a i * RI2 (P i) g)
    rw [e1, e2, e3, e4, he]

theorem RI2_sum_right_aux : ∀ (N : ℕ) (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ i, IsLetter (P i)) → IsLetter g →
    IsLetter (fun y => ∑ i, a i * P i y) ∧ RI2 g (fun y => ∑ i, a i * P i y) = ∑ i, a i * RI2 g (P i) := by
  intro N
  induction N with
  | zero =>
    intro a P g _ _
    have hz : ∀ y : ℝ, 0 < y → (∑ i : Fin 0, a i * P i y) = 0 := fun y _ => Fin.sum_univ_zero _
    refine ⟨isLetter_zero.congr (fun y hy => (hz y hy).symm), ?_⟩
    rw [RI2_eq_zero_right hz, Fin.sum_univ_zero]
  | succ N ih =>
    intro a P g hP hg
    have hrec := ih (fun i => a i.succ) (fun i => P i.succ) g (fun i => hP i.succ) hg
    have hl : IsLetter (fun y => ∑ i : Fin N, a i.succ * P i.succ y) := hrec.1
    have he : RI2 g (fun y => ∑ i : Fin N, a i.succ * P i.succ y) = ∑ i : Fin N, a i.succ * RI2 g (P i.succ) :=
      hrec.2
    have h0 : IsLetter (fun y => a 0 * P 0 y) := (hP 0).const_mul (a 0)
    have hs : ∀ y : ℝ, 0 < y →
        (∑ i : Fin (N + 1), a i * P i y) = a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y :=
      fun y _ => Fin.sum_univ_succ (fun i => a i * P i y)
    refine ⟨(h0.add hl).congr (fun y hy => (hs y hy).symm), ?_⟩
    have e1 : RI2 g (fun y => ∑ i : Fin (N + 1), a i * P i y)
        = RI2 g (fun y => a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y) :=
      RI2_congr (fun _ _ => rfl) hs
    have e2 : RI2 g (fun y => a 0 * P 0 y + ∑ i : Fin N, a i.succ * P i.succ y)
        = RI2 g (fun y => a 0 * P 0 y) + RI2 g (fun y => ∑ i : Fin N, a i.succ * P i.succ y) :=
      RI2_add_right hg h0 hl
    have e3 : RI2 g (fun y => a 0 * P 0 y) = a 0 * RI2 g (P 0) := RI2_const_mul_right hg (hP 0) (a 0)
    have e4 : ∑ i : Fin (N + 1), a i * RI2 g (P i)
        = a 0 * RI2 g (P 0) + ∑ i : Fin N, a i.succ * RI2 g (P i.succ) :=
      Fin.sum_univ_succ (fun i => a i * RI2 g (P i))
    rw [e1, e2, e3, e4, he]

/-- `RI₂` is linear in the first place over a finite family of letters. -/
theorem RI2_sum_left {N : ℕ} (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) {g : ℝ → ℝ} (hP : ∀ i, IsLetter (P i))
    (hg : IsLetter g) : RI2 (fun y => ∑ i, a i * P i y) g = ∑ i, a i * RI2 (P i) g :=
  (RI2_sum_left_aux N a P g hP hg).2

/-- `RI₂` is linear in the second place over a finite family of letters. -/
theorem RI2_sum_right {N : ℕ} (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) {g : ℝ → ℝ} (hP : ∀ i, IsLetter (P i))
    (hg : IsLetter g) : RI2 g (fun y => ∑ i, a i * P i y) = ∑ i, a i * RI2 g (P i) :=
  (RI2_sum_right_aux N a P g hP hg).2

/-- A pointwise linear relation between letters gives the relation between the words `RI₂(·, g)`. -/
theorem RI2_relation_left {N M : ℕ} (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) (b : Fin M → ℝ) (S : Fin M → ℝ → ℝ)
    {g : ℝ → ℝ} (hP : ∀ i, IsLetter (P i)) (hS : ∀ j, IsLetter (S j)) (hg : IsLetter g)
    (h : ∀ y, 0 < y → ∑ i, a i * P i y = ∑ j, b j * S j y) :
    ∑ i, a i * RI2 (P i) g = ∑ j, b j * RI2 (S j) g := by
  have e1 := RI2_sum_left a P hP hg
  have e2 := RI2_sum_left b S hS hg
  have e3 : RI2 (fun y => ∑ i, a i * P i y) g = RI2 (fun y => ∑ j, b j * S j y) g :=
    RI2_congr h (fun _ _ => rfl)
  rw [← e1, ← e2, e3]

/-- A pointwise linear relation between letters gives the relation between the words `RI₂(g, ·)`. -/
theorem RI2_relation_right {N M : ℕ} (a : Fin N → ℝ) (P : Fin N → ℝ → ℝ) (b : Fin M → ℝ) (S : Fin M → ℝ → ℝ)
    {g : ℝ → ℝ} (hP : ∀ i, IsLetter (P i)) (hS : ∀ j, IsLetter (S j)) (hg : IsLetter g)
    (h : ∀ y, 0 < y → ∑ i, a i * P i y = ∑ j, b j * S j y) :
    ∑ i, a i * RI2 g (P i) = ∑ j, b j * RI2 g (S j) := by
  have e1 := RI2_sum_right a P hP hg
  have e2 := RI2_sum_right b S hS hg
  have e3 : RI2 g (fun y => ∑ i, a i * P i y) = RI2 g (fun y => ∑ j, b j * S j y) :=
    RI2_congr (fun _ _ => rfl) h
  rw [← e1, ← e2, e3]

/-! ### Products of letters and primitives -/

theorem IsLetter.mul_prim {L u : ℝ → ℝ} (hL : IsLetter L) (hu : HasPP u) : IsLetter (fun y => L y * u y) :=
  hL.mul hu

theorem IsLetter.prim_mul {L u : ℝ → ℝ} (hL : IsLetter L) (hu : HasPP u) : IsLetter (fun y => u y * L y) :=
  (hL.mul hu).congr (fun y _ => mul_comm (L y) (u y))

theorem hasPP_prim_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasPP (fun y => lO 1 x y - cone x) :=
  ⟨_, _, isPP_lO_one hx0 hx1⟩

theorem hasPP_prim_four {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasPP (lO 3 x) :=
  (isLetter_lO (k := 3) le_rfl ⟨1, rfl⟩ hx0 hx1).hasPP

theorem hasPP_prim_three {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasPP (fun y => -lE 2 x y) := by
  have h : IsLetter (fun y => -1 * lE 2 x y) := (isLetter_lE (k := 2) le_rfl even_two hx0 hx1).const_mul (-1)
  have h' : IsLetter (fun y => -lE 2 x y) := h.congr (fun y _ => neg_one_mul (lE 2 x y))
  exact h'.hasPP

theorem hasPP_prim_five {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasPP (fun y => -lE 4 x y) := by
  have h : IsLetter (fun y => -1 * lE 4 x y) :=
    (isLetter_lE (k := 4) (by norm_num) ⟨2, rfl⟩ hx0 hx1).const_mul (-1)
  have h' : IsLetter (fun y => -lE 4 x y) := h.congr (fun y _ => neg_one_mul (lE 4 x y))
  exact h'.hasPP

end Tower.C6
