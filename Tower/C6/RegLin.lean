import Mathlib
import Tower.C6.GLetterPP

/-!
# The Gram rung, step G5 (part 5a): vanishing letters and combinations of letters in `RI₃`

A function that vanishes on `(0, ∞)` kills a regularised word in any position (`RI3_eq_zero_left`, `RI3_eq_zero_mid`,
`RI3_eq_zero_right`; nothing is assumed about the other two letters).  The odd line letters vanish at `x = 1/2`
(`lO_half`, from `sin(π(m + 1)) = 0`), so `RI₃` of a word with such a letter is `0` (`RI3_lO_half_left`, …).  Two- and
four-term combinations of letters in one slot (`RI3_lin2_left`, `RI3_lin4_mid`, `RI3_lin4_right`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Vanishing letters -/

theorem CTtop_zero : CTtop (fun _ => (0 : ℝ)) = 0 :=
  CTtop_eq (HasCTtop.of_tendsto tendsto_const_nhds)

theorem CTzero_zero : CTzero (fun _ => (0 : ℝ)) = 0 := by
  unfold CTzero
  exact CTtop_zero

theorem rp_zero (y : ℝ) : rp (fun _ => (0 : ℝ)) y = 0 := by
  unfold rp
  simp only [intervalIntegral.integral_zero, sub_zero]
  exact CTtop_zero

theorem RI3_eq_zero_left {f g h : ℝ → ℝ} (hf : ∀ y, 0 < y → f y = 0) : RI3 f g h = 0 := by
  have h2 : ∀ t, 0 < t → f t * rp (fun z => g z * rp h z) t = 0 := fun t ht => by
    rw [hf t ht, zero_mul]
  have h1 : ∀ y, 0 < y → rp (fun y => f y * rp (fun z => g z * rp h z) y) y = 0 := fun y hy => by
    rw [rp_congr h2 hy, rp_zero]
  unfold RI3
  rw [CTzero_congr (G := fun _ => (0 : ℝ)) h1, CTzero_zero]

theorem RI3_eq_zero_mid {f g h : ℝ → ℝ} (hg : ∀ y, 0 < y → g y = 0) : RI3 f g h = 0 := by
  have h3 : ∀ s, 0 < s → g s * rp h s = 0 := fun s hs => by
    rw [hg s hs, zero_mul]
  have h2 : ∀ t, 0 < t → f t * rp (fun z => g z * rp h z) t = 0 := fun t ht => by
    rw [rp_congr h3 ht, rp_zero, mul_zero]
  have h1 : ∀ y, 0 < y → rp (fun y => f y * rp (fun z => g z * rp h z) y) y = 0 := fun y hy => by
    rw [rp_congr h2 hy, rp_zero]
  unfold RI3
  rw [CTzero_congr (G := fun _ => (0 : ℝ)) h1, CTzero_zero]

theorem RI3_eq_zero_right {f g h : ℝ → ℝ} (hh : ∀ y, 0 < y → h y = 0) : RI3 f g h = 0 := by
  have h3 : ∀ s, 0 < s → g s * rp h s = 0 := fun s hs => by
    rw [rp_congr hh hs, rp_zero, mul_zero]
  have h2 : ∀ t, 0 < t → f t * rp (fun z => g z * rp h z) t = 0 := fun t ht => by
    rw [rp_congr h3 ht, rp_zero, mul_zero]
  have h1 : ∀ y, 0 < y → rp (fun y => f y * rp (fun z => g z * rp h z) y) y = 0 := fun y hy => by
    rw [rp_congr h2 hy, rp_zero]
  unfold RI3
  rw [CTzero_congr (G := fun _ => (0 : ℝ)) h1, CTzero_zero]

/-- **`ls_k(1/2, y) = 0`**: every term carries `sin(π(m + 1)) = 0`. -/
theorem ls_half (k : ℕ) (y : ℝ) : ls k (1 / 2) y = 0 := by
  unfold ls
  have h : ∀ p : ℕ × ℕ,
      ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * (1 / 2)) * ew y p = 0 := by
    intro p
    have hs : Real.sin (2 * π * ((p.1 : ℝ) + 1) * (1 / 2)) = 0 := by
      rw [show 2 * π * ((p.1 : ℝ) + 1) * (1 / 2) = ((p.1 + 1 : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi (p.1 + 1)
    rw [hs, mul_zero, zero_mul]
  simp only [h, tsum_zero]

theorem lO_half (k : ℕ) (y : ℝ) : lO k (1 / 2) y = 0 := by
  unfold lO
  rw [ls_half, mul_zero]

theorem RI3_lO_half_left (k : ℕ) (g h : ℝ → ℝ) : RI3 (lO k (1 / 2)) g h = 0 :=
  RI3_eq_zero_left (fun y _ => lO_half k y)

theorem RI3_lO_half_mid (k : ℕ) (f h : ℝ → ℝ) : RI3 f (lO k (1 / 2)) h = 0 :=
  RI3_eq_zero_mid (fun y _ => lO_half k y)

theorem RI3_lO_half_right (k : ℕ) (f g : ℝ → ℝ) : RI3 f g (lO k (1 / 2)) = 0 :=
  RI3_eq_zero_right (fun y _ => lO_half k y)

/-! ### Combinations of letters -/

theorem RI3_lin2_left {f1 f2 g h : ℝ → ℝ} (h1 : IsLetter f1) (h2 : IsLetter f2) (hg : IsLetter g)
    (hh : IsLetter h) (a1 a2 : ℝ) :
    RI3 (fun y => a1 * f1 y + a2 * f2 y) g h = a1 * RI3 f1 g h + a2 * RI3 f2 g h := by
  rw [RI3_add_left (h1.const_mul a1) (h2.const_mul a2) hg hh, RI3_const_mul_left h1 hg hh a1,
    RI3_const_mul_left h2 hg hh a2]

theorem RI3_lin4_mid {f u1 u2 u3 u4 h : ℝ → ℝ} (hf : IsLetter f) (h1 : IsLetter u1) (h2 : IsLetter u2)
    (h3 : IsLetter u3) (h4 : IsLetter u4) (hh : IsLetter h) (a1 a2 a3 a4 : ℝ) :
    RI3 f (fun y => a1 * u1 y + a2 * u2 y + a3 * u3 y + a4 * u4 y) h
      = a1 * RI3 f u1 h + a2 * RI3 f u2 h + a3 * RI3 f u3 h + a4 * RI3 f u4 h := by
  have s2 := (h1.const_mul a1).add (h2.const_mul a2)
  have s3 := s2.add (h3.const_mul a3)
  rw [RI3_add_mid hf s3 (h4.const_mul a4) hh, RI3_add_mid hf s2 (h3.const_mul a3) hh,
    RI3_add_mid hf (h1.const_mul a1) (h2.const_mul a2) hh, RI3_const_mul_mid hf h1 hh a1,
    RI3_const_mul_mid hf h2 hh a2, RI3_const_mul_mid hf h3 hh a3, RI3_const_mul_mid hf h4 hh a4]

theorem RI3_lin4_right {f g u1 u2 u3 u4 : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (h1 : IsLetter u1)
    (h2 : IsLetter u2) (h3 : IsLetter u3) (h4 : IsLetter u4) (a1 a2 a3 a4 : ℝ) :
    RI3 f g (fun y => a1 * u1 y + a2 * u2 y + a3 * u3 y + a4 * u4 y)
      = a1 * RI3 f g u1 + a2 * RI3 f g u2 + a3 * RI3 f g u3 + a4 * RI3 f g u4 := by
  have s2 := (h1.const_mul a1).add (h2.const_mul a2)
  have s3 := s2.add (h3.const_mul a3)
  rw [RI3_add_right hf hg s3 (h4.const_mul a4), RI3_add_right hf hg s2 (h3.const_mul a3),
    RI3_add_right hf hg (h1.const_mul a1) (h2.const_mul a2), RI3_const_mul_right hf hg h1 a1,
    RI3_const_mul_right hf hg h2 a2, RI3_const_mul_right hf hg h3 a3, RI3_const_mul_right hf hg h4 a4]

end Tower.C6
