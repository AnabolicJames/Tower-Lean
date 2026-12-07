/-- Monotonicity of the bound of `norm_gpoly_le` in both arguments. -/
theorem gpoly_bound_mono {j h a b : ℝ} (hj0 : 0 ≤ j) (hja : j ≤ a) (hh0 : 0 ≤ h) (hhb : h ≤ b) :
    3 / 8 * h ^ 5 + 15 / 8 * j * h ^ 4 + 5 / 2 * j ^ 2 * h ^ 3
      ≤ 3 / 8 * b ^ 5 + 15 / 8 * a * b ^ 4 + 5 / 2 * a ^ 2 * b ^ 3 := by
  have ha0 : 0 ≤ a := le_trans hj0 hja
  have a1 : h ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hh0 hhb 5
  have a2 : j * h ^ 4 ≤ a * b ^ 4 :=
    mul_le_mul hja (pow_le_pow_left₀ hh0 hhb 4) (pow_nonneg hh0 4) ha0
  have a3 : j ^ 2 * h ^ 3 ≤ a ^ 2 * b ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ hj0 hja 2) (pow_le_pow_left₀ hh0 hhb 3) (pow_nonneg hh0 3)
      (pow_nonneg ha0 2)
  linarith

/-- **`‖G(J₀(z), hK z)‖ ≤ sidePhi (Im z)`.** -/
theorem norm_gpoly_cJ0_hK_le (z : ℂ) : ‖gpoly (cJ0 z) (hK z)‖ ≤ sidePhi z.im := by
  have h1 := norm_gpoly_le (cJ0 z) (hK z)
  have h2 := gpoly_bound_mono (norm_nonneg (cJ0 z)) (norm_cJ0_le_besselI0 z)
    (norm_nonneg (hK z)) (norm_hK_le z)
  show ‖gpoly (cJ0 z) (hK z)‖
    ≤ 3 / 8 * (2 / π * besselK0 z.im) ^ 5
      + 15 / 8 * besselI0 z.im * (2 / π * besselK0 z.im) ^ 4
      + 5 / 2 * besselI0 z.im ^ 2 * (2 / π * besselK0 z.im) ^ 3
  exact le_trans h1 h2
