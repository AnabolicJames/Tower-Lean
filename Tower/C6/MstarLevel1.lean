import Mathlib
import Tower.C6.MstarOdd0

/-!
# The Gram rung, step 14 (part 6): `M*` of the level-1 letters at negative exponents

By the `S`-transformation the remainders of `lE 4 0` and `lE 6 0` at `0` are `-2 y^{-4} lc₄(0, 1/y)` and
`2 y^{-6} lc₆(0, 1/y)` (`lE_four_zero_rem`, `lE_six_zero_rem`), so `M*` at `w = -r` is a convergent Mellin transform of
`lc_l(0, ·)` (`mellin_lc_zero`, from `mellin_qc` at `x = 0`):
* **`Mstar_lE_four_zero_neg`**: `M*(lE 4 0, -r) = -2 (r+3)!/(2π)^{r+4} zr(r+1) zr(r+4)`,
* **`Mstar_lE_six_zero_neg`**: `M*(lE 6 0, -r) = 2 (r+5)!/(2π)^{r+6} zr(r+1) zr(r+6)`,
for `r ≥ 1`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem lc_eq_qc (k : ℕ) (x Z : ℝ) : lc k x Z = qc 0 (k - 1) x Z := by
  unfold lc qc
  refine tsum_congr (fun p => ?_)
  rw [pow_zero, one_mul]

theorem fC_zero (s : ℕ) : fC s 0 = zr s := by
  unfold fC zr
  refine tsum_congr (fun m => ?_)
  rw [mul_zero, Real.cos_zero]

/-- The Mellin transform of the level-1 line series. -/
theorem mellin_lc_zero (k n : ℕ) (hk : 1 ≤ k) (hkn : k + 1 ≤ n + 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * lc k 0 Z
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - (k - 1)) * zr (n + 1) := by
  have e : ∀ Z : ℝ, Z ^ n * lc k 0 Z = Z ^ n * qc 0 (k - 1) 0 Z := fun Z => by rw [lc_eq_qc]
  simp_rw [e]
  rw [mellin_qc 0 (k - 1) n (by omega) (by omega) 0, fC_zero, Nat.sub_zero]

theorem lE_four_zero_rem {y : ℝ} (hy : 0 < y) :
    lE 4 0 y - (-1 / 120) * y⁻¹ ^ 4 = -2 * y⁻¹ ^ 4 * lc 4 0 y⁻¹ := by
  have h1 := RV6.E4im_inv (one_div_pos.mpr hy)
  rw [one_div_one_div, one_div] at h1
  have h2 := E4im_eq_lc hy
  have h3 := E4im_eq_lc (inv_pos.mpr hy)
  unfold lE
  rw [bernoulli_four_div]
  linear_combination (1 / 120) * h2 - (1 / 120) * h1 - (y⁻¹ ^ 4 / 120) * h3

theorem lE_six_zero_rem {y : ℝ} (hy : 0 < y) :
    lE 6 0 y - (-1 / 252) * y⁻¹ ^ 6 = 2 * y⁻¹ ^ 6 * lc 6 0 y⁻¹ := by
  have h1 := E6ax_inv (one_div_pos.mpr hy)
  rw [one_div_one_div, one_div] at h1
  have h2 := E6ax_eq_lc hy
  have h3 := E6ax_eq_lc (inv_pos.mpr hy)
  unfold lE
  rw [bernoulli_six_div]
  linear_combination (-(1 / 252)) * h2 + (1 / 252) * h1 - (y⁻¹ ^ 6 / 252) * h3

/-- **`M*(lE 4 0, -r)`.** -/
theorem Mstar_lE_four_zero_neg {r : ℕ} (hr : 1 ≤ r) :
    Mstar (lE 4 0) (-(r : ℤ))
      = -2 * (((r + 3).factorial : ℝ) / (2 * π) ^ (r + 3 + 1) * zr (r + 1) * zr (r + 3 + 1)) := by
  rw [Mstar_sigma isPP_lE_four_zero (by omega)]
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lE 4 0 y - (-1 / 120) * y⁻¹ ^ 4) * y ^ (-(r : ℤ) - 1)
      = (y ^ 2)⁻¹ * (-2 * (y⁻¹ ^ (r + 3) * lc 4 0 y⁻¹)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [lE_four_zero_rem hy0]
    have hz : y ^ (-(r : ℤ) - 1) = y⁻¹ ^ (r + 1) := by
      rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hpow : y⁻¹ ^ 4 * y⁻¹ ^ (r + 1) = (y ^ 2)⁻¹ * y⁻¹ ^ (r + 3) := by
      rw [← inv_pow]
      ring
    linear_combination (-2 * lc 4 0 y⁻¹) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => -2 * (Z ^ (r + 3) * lc 4 0 Z)), integral_const_mul,
    mellin_lc_zero 4 (r + 3) (by norm_num) (by omega)]
  have e : r + 3 + 1 - (4 - 1) = r + 1 := by omega
  rw [e]

/-- **`M*(lE 6 0, -r)`.** -/
theorem Mstar_lE_six_zero_neg {r : ℕ} (hr : 1 ≤ r) :
    Mstar (lE 6 0) (-(r : ℤ))
      = 2 * (((r + 5).factorial : ℝ) / (2 * π) ^ (r + 5 + 1) * zr (r + 1) * zr (r + 5 + 1)) := by
  rw [Mstar_sigma isPP_lE_six_zero (by omega)]
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lE 6 0 y - (-1 / 252) * y⁻¹ ^ 6) * y ^ (-(r : ℤ) - 1)
      = (y ^ 2)⁻¹ * (2 * (y⁻¹ ^ (r + 5) * lc 6 0 y⁻¹)) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [lE_six_zero_rem hy0]
    have hz : y ^ (-(r : ℤ) - 1) = y⁻¹ ^ (r + 1) := by
      rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hpow : y⁻¹ ^ 6 * y⁻¹ ^ (r + 1) = (y ^ 2)⁻¹ * y⁻¹ ^ (r + 5) := by
      rw [← inv_pow]
      ring
    linear_combination (2 * lc 6 0 y⁻¹) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => 2 * (Z ^ (r + 5) * lc 6 0 Z)), integral_const_mul,
    mellin_lc_zero 6 (r + 5) (by norm_num) (by omega)]
  have e : r + 5 + 1 - (6 - 1) = r + 1 := by omega
  rw [e]

end Tower.C6
