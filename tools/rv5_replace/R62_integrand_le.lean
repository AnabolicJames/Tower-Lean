/-- `I₀ I₁ K₀⁵ ≤ I₀² I₁ K₀⁵` on `(0, ∞)`, because `I₀ ≥ 1`. -/
theorem R51_integrand_le_six {t : ℝ} (ht : 0 < t) :
    besselI0 t * besselI1 t * besselK0 t ^ 5 ≤ besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 5 := by
  have h1 := one_le_besselI0 t
  have hI1 := besselI1_nonneg ht.le
  have hK5 : 0 ≤ besselK0 t ^ 5 := pow_nonneg (besselK0_nonneg t) 5
  have h2 : besselI0 t ≤ besselI0 t ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hI1) hK5

/-- For `t ≥ 1`: `I₀(t) I₁(t) K₀(t)⁵ ≤ κ⁴ e^{-2t}`, `κ = e K₀(1)`. -/
theorem R51_integrand_le {t : ℝ} (ht : 1 ≤ t) :
    besselI0 t * besselI1 t * besselK0 t ^ 5
      ≤ (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-(2 * t)) :=
  le_trans (R51_integrand_le_six (lt_of_lt_of_le one_pos ht)) (R62_integrand_le ht)
