/-- The damped walk integrand is dominated, uniformly in `0 ≤ δ ≤ 1`. -/
theorem walk_damped_abs_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    |(Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t|
      ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t| + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
  have e : (Real.exp (-t) - Real.exp (-δ * t) * besselJ0 t ^ 5) / t
      = (Real.exp (-t) - besselJ0 t ^ 5) / t
        + (1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t := by ring
  have hD1 := damping_term_abs_le hδ0 hδ1 ht
  rw [e]
  calc |(Real.exp (-t) - besselJ0 t ^ 5) / t + (1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t|
        + |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t| := abs_add_le _ _
    _ ≤ |(Real.exp (-t) - besselJ0 t ^ 5) / t| + (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
        linarith
