/-- **`Re G(J, H) = J⁵`** when `J` is real and `Re H = J`. -/
theorem gpoly_re (J : ℝ) (H : ℂ) (hH : H.re = J) : (gpoly (J : ℂ) H).re = J ^ 5 := by
  have h0 : (H.re : ℂ) + (H.im : ℂ) * Complex.I = H := Complex.re_add_im H
  rw [hH] at h0
  have key := gpoly_ofReal_add J H.im
  rw [h0] at key
  rw [key, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]
