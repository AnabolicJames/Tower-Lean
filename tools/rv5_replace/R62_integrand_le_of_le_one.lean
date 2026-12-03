/-- For `0 < t ≤ 1`: `I₀(t) I₁(t) K₀(t)⁵ ≤ 9375 e² B(1)`. -/
theorem R51_integrand_le_of_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    besselI0 t * besselI1 t * besselK0 t ^ 5 ≤ Real.exp 1 ^ 2 * Bser 1 * 9375 :=
  le_trans (R51_integrand_le_six ht0) (R62_integrand_le_of_le_one ht0 ht1)
