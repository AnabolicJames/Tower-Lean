/-- `|J₀(e^u)⁵| ≤ E(1)² e^{-2u}` for `u > 0`: `|J₀|⁵ ≤ (J₀²)²` and `J₀(t)² ≤ E(1)/t`. -/
theorem besselJ0_pow_five_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselJ0 (Real.exp u) ^ 5| ≤ besselJE 1 ^ 2 * Real.exp (-2 * u) := by
  have ht : 1 ≤ Real.exp u := one_le_exp_of_pos hu
  have h := besselJ0_sq_le ht
  have hJ := abs_besselJ0_le_one (Real.exp_pos u).le
  have hnn : 0 ≤ besselJ0 (Real.exp u) * besselJ0 (Real.exp u) := mul_self_nonneg _
  have h2 : (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2
      ≤ (besselJE 1 / Real.exp u) ^ 2 := pow_le_pow_left₀ hnn h 2
  have hexp : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : (besselJE 1 / Real.exp u) ^ 2 = besselJE 1 ^ 2 * Real.exp (-2 * u) := by
    rw [hexp, Real.exp_neg]
    ring
  have hsq : besselJ0 (Real.exp u) * besselJ0 (Real.exp u) = |besselJ0 (Real.exp u)| ^ 2 := by
    rw [sq_abs]
    ring
  have e1 : |besselJ0 (Real.exp u) ^ 5|
      = (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * |besselJ0 (Real.exp u)| := by
    rw [abs_pow, hsq]
    ring
  rw [e1, ← e2]
  calc (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * |besselJ0 (Real.exp u)|
      ≤ (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg hnn 2)
    _ = (besselJ0 (Real.exp u) * besselJ0 (Real.exp u)) ^ 2 := mul_one _
    _ ≤ (besselJE 1 / Real.exp u) ^ 2 := h2
