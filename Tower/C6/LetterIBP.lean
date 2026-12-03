import Mathlib
import Tower.C6.WeightOneCot

/-!
# The Gram rung, step 8 (part 1): the derivative of a word as two-letter words

Leibniz rule + heat equation + integration by parts.  The derivative letter of `lE k (c t)` is `c ∂_y u` with
`u = lO (k-1) (c t)` (for `k = 2`: `u = lO 1 (c t) - cone (c t)`), and that of `lO k (c t)` is `c ∂_y u` with
`u = -lE (k-1) (c t)` (`isPrim_lE_two`, `isPrim_lE`, `isPrim_lO`).  A `Slot` records a curve of letters together with such a
primitive; for three slots, `word_hasDerivAt`:

`d/dt RI₃(F₁, F₂, F₃) = c₁ RI₂(u₁ F₂, F₃) + c₂ (RI₂(F₁, u₂ F₃) - RI₂(F₁ u₂, F₃)) + c₃ (b₃ RI₂(F₁, F₂) - RI₂(F₁, F₂ u₃))`,

`b₃` the constant of `u₃` at `∞`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `u` is a primitive in `y` of `du`, with pure-power behaviour, no constant at `0`, and constant `b` at `∞`. -/
def IsPrim (u du : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ A B : Polynomial ℝ, IsPP u A B ∧ A.coeff 0 = 0 ∧ B.coeff 0 = b ∧
    (∀ y, 0 < y → HasDerivAt u (du y) y) ∧ ContinuousOn du (Ioi 0)

theorem IsPrim.RI3_left {u du g h : ℝ → ℝ} {b : ℝ} (hu : IsPrim u du b) (hg : IsLetter g) (hh : IsLetter h) :
    RI3 du g h = RI2 (fun y => u y * g y) h := by
  obtain ⟨A, B, hp, hA, -, hd, hdc⟩ := hu
  rw [RI3_ibp_left hg hh hp hd hdc, hA, zero_mul, sub_zero]

theorem IsPrim.RI3_mid {u du f h : ℝ → ℝ} {b : ℝ} (hu : IsPrim u du b) (hf : IsLetter f) (hh : IsLetter h) :
    RI3 f du h = RI2 f (fun y => u y * h y) - RI2 (fun y => f y * u y) h := by
  obtain ⟨A, B, hp, -, -, hd, hdc⟩ := hu
  exact RI3_ibp_mid hf hh hp hd hdc

theorem IsPrim.RI3_right {u du f g : ℝ → ℝ} {b : ℝ} (hu : IsPrim u du b) (hf : IsLetter f) (hg : IsLetter g) :
    RI3 f g du = b * RI2 f g - RI2 f (fun y => g y * u y) := by
  obtain ⟨A, B, hp, -, hB, hd, hdc⟩ := hu
  rw [RI3_ibp_right hf hg hp hd hdc, hB]

theorem isPrim_zero : IsPrim (fun _ => (0 : ℝ)) (fun _ => 0) 0 :=
  ⟨0, 0, isPP_zero, Polynomial.coeff_zero 0, Polynomial.coeff_zero 0, fun _ _ => hasDerivAt_const _ _,
    continuousOn_const⟩

/-- Weight two: `-2 dS 1 x = ∂_y (lO 1 x - cone x)`. -/
theorem isPrim_lE_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPrim (fun y => lO 1 x y - cone x) (fun y => -2 * dS 1 x y) (-cone x) := by
  refine ⟨_, _, isPP_lO_one hx0 hx1, ?_, ?_, fun y hy => ?_, continuousOn_const.mul (continuousOn_dS 1 x)⟩
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  · rw [Polynomial.coeff_C_zero]
  · exact (hasDerivAt_lO_one x hy).sub_const (cone x)

/-- Even weight `k ≥ 4`: `-2 dS (k-1) x = ∂_y lO (k-1) x`. -/
theorem isPrim_lE {k : ℕ} (hk : 4 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPrim (lO (k - 1) x) (fun y => -2 * dS (k - 1) x y) 0 := by
  have ho : Odd (k - 1) := by
    obtain ⟨j, hj⟩ := he
    exact ⟨j - 1, by omega⟩
  have hk2 : k - 2 + 1 = k - 1 := by omega
  refine ⟨_, _, isPP_lO (by omega : 3 ≤ k - 1) ho hx0 hx1, ?_, ?_, fun y hy => ?_,
    continuousOn_const.mul (continuousOn_dS (k - 1) x)⟩
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  · rw [Polynomial.coeff_C_zero]
  · have h := (hasDerivAt_ls_y (k - 2) x hy).const_mul (-2)
    rw [hk2] at h
    exact h

/-- Odd weight `k ≥ 3`: `-2 dC (k-1) x = ∂_y (-lE (k-1) x)`. -/
theorem isPrim_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPrim (fun y => -lE (k - 1) x y) (fun y => -2 * dC (k - 1) x y)
      (-((bernoulli (k - 1) : ℝ) / ((k - 1 : ℕ) : ℝ))) := by
  have he : Even (k - 1) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, by omega⟩
  have hk2 : k - 2 + 1 = k - 1 := by omega
  have hpp := (isPP_lE (by omega : 2 ≤ k - 1) he hx0 hx1).const_mul (-1)
  refine ⟨_, _, hpp.congr (fun y _ => by ring), ?_, ?_, fun y hy => ?_,
    continuousOn_const.mul (continuousOn_dC (k - 1) x)⟩
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), mul_zero]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_zero]
    ring
  · have h := ((hasDerivAt_lc_y (k - 2) x hy).const_mul 2).const_sub
      ((bernoulli (k - 1) : ℝ) / ((k - 1 : ℕ) : ℝ))
    rw [hk2] at h
    refine h.fun_neg.congr_deriv ?_
    ring

theorem isLetter_dlE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsLetter (fun y => -2 * dS (k - 1) x y) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  obtain ⟨E, h⟩ := lb_dlE hk he hm (min_le_left _ _) (min_le_right _ _)
  exact h.isLetter

theorem isLetter_dlO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsLetter (fun y => -2 * dC (k - 1) x y) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  obtain ⟨E, h⟩ := lb_dlO hk ho hm (min_le_left _ _) (min_le_right _ _)
  exact h.isLetter

/-- A slot of a word: a curve of letters `F` whose derivative letter is `c ∂_y u`; `b` is the constant of `u` at `∞`. -/
def Slot (t : ℝ) (F : ℝ → ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ dF du : ℝ → ℝ, LDx t F dF ∧ (∀ y, 0 < y → dF y = c * du y) ∧ IsLetter du ∧ IsPrim u du b

theorem Slot.isLetter {t c b : ℝ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} (h : Slot t F c u b) : IsLetter (F t) := by
  obtain ⟨dF, du, ⟨κ, N, δ, E, -, -, hF, -, -⟩, -, -, -⟩ := h
  exact hF.isLetter

/-- **The derivative of a word**: Leibniz rule, heat equation and integration by parts. -/
theorem word_hasDerivAt {t c1 c2 c3 b1 b2 b3 : ℝ} {F1 F2 F3 : ℝ → ℝ → ℝ} {u1 u2 u3 : ℝ → ℝ}
    (h1 : Slot t F1 c1 u1 b1) (h2 : Slot t F2 c2 u2 b2) (h3 : Slot t F3 c3 u3 b3) :
    HasDerivAt (fun s => RI3 (F1 s) (F2 s) (F3 s))
      (c1 * RI2 (fun y => u1 y * F2 t y) (F3 t)
        + c2 * (RI2 (F1 t) (fun y => u2 y * F3 t y) - RI2 (fun y => F1 t y * u2 y) (F3 t))
        + c3 * (b3 * RI2 (F1 t) (F2 t) - RI2 (F1 t) (fun y => F2 t y * u3 y))) t := by
  have hL1 := h1.isLetter
  have hL2 := h2.isLetter
  have hL3 := h3.isLetter
  obtain ⟨dF1, du1, hld1, he1, hdl1, hp1⟩ := h1
  obtain ⟨dF2, du2, hld2, he2, hdl2, hp2⟩ := h2
  obtain ⟨dF3, du3, hld3, he3, hdl3, hp3⟩ := h3
  have h := RI3_hasDerivAt' hld1 hld2 hld3
  refine h.congr_deriv ?_
  have e1 : RI3 dF1 (F2 t) (F3 t) = c1 * RI2 (fun y => u1 y * F2 t y) (F3 t) := by
    rw [RI3_congr (f := dF1) (g := F2 t) (h := F3 t) (f' := fun y => c1 * du1 y) (g' := F2 t) (h' := F3 t)
      he1 (fun _ _ => rfl) (fun _ _ => rfl), RI3_const_mul_left hdl1 hL2 hL3, hp1.RI3_left hL2 hL3]
  have e2 : RI3 (F1 t) dF2 (F3 t)
      = c2 * (RI2 (F1 t) (fun y => u2 y * F3 t y) - RI2 (fun y => F1 t y * u2 y) (F3 t)) := by
    rw [RI3_congr (f := F1 t) (g := dF2) (h := F3 t) (f' := F1 t) (g' := fun y => c2 * du2 y) (h' := F3 t)
      (fun _ _ => rfl) he2 (fun _ _ => rfl), RI3_const_mul_mid hL1 hdl2 hL3, hp2.RI3_mid hL1 hL3]
  have e3 : RI3 (F1 t) (F2 t) dF3
      = c3 * (b3 * RI2 (F1 t) (F2 t) - RI2 (F1 t) (fun y => F2 t y * u3 y)) := by
    rw [RI3_congr (f := F1 t) (g := F2 t) (h := dF3) (f' := F1 t) (g' := F2 t) (h' := fun y => c3 * du3 y)
      (fun _ _ => rfl) (fun _ _ => rfl) he3, RI3_const_mul_right hL1 hL2 hdl3, hp3.RI3_right hL1 hL2]
  rw [e1, e2, e3]

/-! ### The slots of `fL` -/

theorem slot_const {f : ℝ → ℝ} (hf : IsLetter f) (t : ℝ) : Slot t (fun _ => f) 0 (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ => 0, ldx_const hf t, fun y _ => (zero_mul _).symm,
    ⟨0, 0, isPP_zero, Polynomial.coeff_zero 0, Polynomial.coeff_zero 1⟩, isPrim_zero⟩

theorem slot_lE_two (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lE 2 (c * s)) c (fun y => lO 1 (c * t) y - cone (c * t)) (-cone (c * t)) :=
  ⟨fun y => c * (-2 * dS 1 (c * t) y), fun y => -2 * dS 1 (c * t) y, ldx_lE (k := 2) le_rfl even_two c h0 h1,
    fun y _ => rfl, isLetter_dlE (k := 2) le_rfl even_two h0 h1, isPrim_lE_two h0 h1⟩

theorem slot_lE {k : ℕ} (hk : 4 ≤ k) (he : Even k) (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lE k (c * s)) c (lO (k - 1) (c * t)) 0 :=
  ⟨fun y => c * (-2 * dS (k - 1) (c * t) y), fun y => -2 * dS (k - 1) (c * t) y, ldx_lE (by omega) he c h0 h1,
    fun y _ => rfl, isLetter_dlE (by omega) he h0 h1, isPrim_lE hk he h0 h1⟩

theorem slot_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lO k (c * s)) c (fun y => -lE (k - 1) (c * t) y)
      (-((bernoulli (k - 1) : ℝ) / ((k - 1 : ℕ) : ℝ))) :=
  ⟨fun y => c * (-2 * dC (k - 1) (c * t) y), fun y => -2 * dC (k - 1) (c * t) y, ldx_lO hk ho c h0 h1,
    fun y _ => rfl, isLetter_dlO hk ho h0 h1, isPrim_lO hk ho h0 h1⟩

theorem slot_lE_four (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lE 4 (c * s)) c (lO 3 (c * t)) 0 :=
  slot_lE (k := 4) le_rfl ⟨2, rfl⟩ c h0 h1

theorem slot_lO_three (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lO 3 (c * s)) c (fun y => -lE 2 (c * t) y) (-(1 / 12)) := by
  have h := slot_lO (k := 3) le_rfl ⟨1, rfl⟩ c h0 h1
  rw [show (3 - 1 : ℕ) = 2 from rfl, bernoulli_two_div] at h
  exact h

theorem slot_lO_five (c : ℝ) {t : ℝ} (h0 : 0 < c * t) (h1 : c * t < 1) :
    Slot t (fun s => lO 5 (c * s)) c (fun y => -lE 4 (c * t) y) (1 / 120) := by
  have h := slot_lO (k := 5) (by norm_num) ⟨2, rfl⟩ c h0 h1
  rw [show (5 - 1 : ℕ) = 4 from rfl, bernoulli_four_div] at h
  have e : -((-1 : ℝ) / 120) = 1 / 120 := by norm_num
  rw [e] at h
  exact h

end Tower.C6
