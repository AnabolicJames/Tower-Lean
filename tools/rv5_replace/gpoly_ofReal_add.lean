/-- `G(j, j + iy) = j⁵ + i ((15/8) j⁴ y + (5/4) j² y³ + (3/8) y⁵)` for real `j`, `y`. -/
theorem gpoly_ofReal_add (j y : ℝ) :
    gpoly (j : ℂ) ((j : ℂ) + (y : ℂ) * Complex.I)
      = ((j ^ 5 : ℝ) : ℂ)
        + ((15 / 8 * j ^ 4 * y + 5 / 4 * j ^ 2 * y ^ 3 + 3 / 8 * y ^ 5 : ℝ) : ℂ)
          * Complex.I := by
  show 3 / 8 * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 5
        - 15 / 8 * (j : ℂ) * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 4
        + 5 / 2 * (j : ℂ) ^ 2 * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 3
      = ((j ^ 5 : ℝ) : ℂ)
        + ((15 / 8 * j ^ 4 * y + 5 / 4 * j ^ 2 * y ^ 3 + 3 / 8 * y ^ 5 : ℝ) : ℂ)
          * Complex.I
  push_cast
  linear_combination ((-3 / 8 : ℂ) * Complex.I * (y : ℂ) ^ 5
      + (-5 / 4 : ℂ) * Complex.I * (j : ℂ) ^ 2 * (y : ℂ) ^ 3
      + (3 / 8 : ℂ) * Complex.I ^ 3 * (y : ℂ) ^ 5) * Complex.I_sq
