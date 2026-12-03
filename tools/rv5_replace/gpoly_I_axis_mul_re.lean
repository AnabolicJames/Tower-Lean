/-- **The real part on the imaginary axis.** -/
theorem gpoly_I_axis_mul_re (a k r c σ : ℝ) :
    (gpoly (a : ℂ) (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) * ((r : ℂ) * ((c : ℂ) + (σ : ℂ) * Complex.I))).re
      = r * (12 / π ^ 5 * σ * k ^ 5 - 30 / π ^ 4 * c * (a * k ^ 4)
          - 20 / π ^ 3 * σ * (a ^ 2 * k ^ 3)) := by
  rw [gpoly_I_axis_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]
