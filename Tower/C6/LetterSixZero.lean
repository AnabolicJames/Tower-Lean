import Mathlib
import Tower.C6.LamLetters

/-!
# The Gram rung, step 9 (part 9a): the letter `lE 6 0`

`lE 6 0 y = E₆(iy)/252`.  With `E6ax y = 1 - 504 Σ σ₅(n) e^{-2πny}`: `E6ax_axis` (Mathlib's `E₆` at `iy`, from the
`q`-expansion), `E6ax_eq_lc` (`E6ax y = 1 - 504 lc 6 0 y`), `E6ax_inv` (`E₆(i/y) = -y⁶ E₆(iy)`, modularity under `S`), and
**`isPP_lE_six_zero`**, **`isLetter_lE_six_zero`**: `lE 6 0` is a letter, with expansion `-(1/252) y⁻⁶` at `0` and `1/252`
at `∞`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `E₆(iy) = 1 - 504 ∑ σ₅(n) e^{-2πny}`. -/
noncomputable def E6ax (y : ℝ) : ℝ :=
  1 - 504 * ∑' n : ℕ, RV6.sig 5 (n + 1) * Real.exp (-(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))

/-- Mathlib's `E₆` at `z = iy` is `E6ax y`. -/
theorem E6ax_axis (z : UpperHalfPlane) {y : ℝ} (hz : (z : ℂ) = Complex.I * y) :
    ModularForm.E₆ z = ((E6ax y : ℝ) : ℂ) := by
  have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) (by decide) z
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  rw [RV6.cexp_axis z hz, hb] at h
  erw [RV6.tsum_pnat_sigma_axis 5 (Real.exp (-(2 * Real.pi * y)))] at h
  simp only [RV6.exp_pow_axis] at h
  refine h.trans ?_
  unfold E6ax
  push_cast
  ring

theorem E6ax_eq_lc {y : ℝ} (hy : 0 < y) : E6ax y = 1 - 504 * lc 6 0 y := by
  unfold E6ax
  exact congrArg (fun t => 1 - 504 * t) (tsum_sig_eq_lc 5 hy)

/-- `E₆(i/y) = -y⁶ E₆(iy)`. -/
theorem E6ax_inv {y : ℝ} (hy : 0 < y) : E6ax (1 / y) = -(y ^ 6 * E6ax y) := by
  obtain ⟨z, hz, hS⟩ := RV6.axis_point hy
  have h := RV6.slash_S ModularForm.E₆ z
  rw [E6ax_axis _ hS, E6ax_axis _ hz, hz] at h
  have hI : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [Complex.I_sq]; norm_num
  have h6 : (Complex.I * (y : ℂ)) ^ (6 : ℤ) = ((-(y ^ 6) : ℝ) : ℂ) := by
    rw [zpow_ofNat, mul_pow, hI]
    simp only [Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  rw [h6, ← Complex.ofReal_mul] at h
  rw [Complex.ofReal_injective h]
  ring

theorem lE_six_zero_eq {y : ℝ} (hy : 0 < y) : lE 6 0 y = E6ax y / 252 := by
  unfold lE
  rw [bernoulli_six_div, E6ax_eq_lc hy]
  ring

theorem isPP_lE_six_zero :
    IsPP (lE 6 0) (Polynomial.C (-1 / 252) * Polynomial.X ^ 6) (Polynomial.C (1 / 252)) := by
  have hcont : ContinuousOn (lE 6 0) (Ioi 0) := by
    show ContinuousOn (fun y => (bernoulli 6 : ℝ) / (6 : ℕ) - 2 * lc 6 0 y) (Ioi 0)
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc (by norm_num) 0))
  refine isPP_of_bounds (c := 2 * lcA 6) (d := 2 * lcA 6) (β := π) hcont
    (mul_nonneg zero_le_two (lcA_nonneg 6)) (mul_nonneg zero_le_two (lcA_nonneg 6)) Real.pi_pos le_rfl
    (fun y hy hy1 => ?_) (fun y hy => ?_)
  · have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have h1 := E6ax_inv (one_div_pos.mpr hy)
    rw [one_div_one_div, one_div] at h1
    have h2 := E6ax_eq_lc hy
    have h3 := E6ax_eq_lc (inv_pos.mpr hy)
    have key : lE 6 0 y - (-1 / 252) * y⁻¹ ^ 6 = 2 * y⁻¹ ^ 6 * lc 6 0 y⁻¹ := by
      unfold lE
      rw [bernoulli_six_div]
      linear_combination (-(1 / 252)) * h2 + (1 / 252) * h1 - (y⁻¹ ^ 6 / 252) * h3
    have h4 := abs_lc_le 6 0 hu
    have hU : 0 ≤ y⁻¹ ^ 6 := pow_nonneg (inv_pos.mpr hy).le 6
    rw [key, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hU]
    calc 2 * y⁻¹ ^ 6 * |lc 6 0 y⁻¹| ≤ 2 * y⁻¹ ^ 6 * (lcA 6 * Real.exp (-(π * y⁻¹))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * lcA 6 * (y⁻¹ ^ 6 * Real.exp (-(π * y⁻¹))) := by ring
  · have h := abs_lc_le 6 0 hy
    show |(bernoulli 6 : ℝ) / (6 : ℕ) - 2 * lc 6 0 y - 1 / 252| ≤ 2 * lcA 6 * Real.exp (-(π * y))
    rw [bernoulli_six_div, show (1 / 252 : ℝ) - 2 * lc 6 0 y - 1 / 252 = -2 * lc 6 0 y by ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num]
    linarith

/-- **`lE 6 0` is a letter.** -/
theorem isLetter_lE_six_zero : IsLetter (lE 6 0) :=
  isLetter_of_isPP_mono (by norm_num) isPP_lE_six_zero

end Tower.C6
