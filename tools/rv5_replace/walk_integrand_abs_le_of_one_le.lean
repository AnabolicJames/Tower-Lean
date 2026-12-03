/-- On `[1, ∞)` the integrand is bounded by `e^{-t} + 2 E(1)/(1 + t²)`. -/
theorem walk_integrand_abs_le_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    |(Real.exp (-t) - besselJ0 t ^ 5) / t|
      ≤ Real.exp (-t) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsq := besselJ0_sq_le ht
  have hsq' : besselJ0 t * besselJ0 t * t ≤ besselJE 1 := (le_div_iff₀ ht0).mp hsq
  have hA2n : 0 ≤ besselJ0 t * besselJ0 t := mul_self_nonneg _
  obtain ⟨h5l, h5u⟩ := abs_le.mp (abs_besselJ0_pow_five_le_sq ht0.le)
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hw : 0 < (1 + t ^ 2)⁻¹ := inv_pos.mpr hpos
  have htt : 1 * 1 ≤ t * t := mul_le_mul ht ht zero_le_one ht0.le
  have ht2 : 0 ≤ t ^ 2 - 1 := by
    rw [pow_two]
    linarith
  have e1 : (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have e2 : (1 + t ^ 2)⁻¹ * (t ^ 2 - 1)
      = 2 * (1 + t ^ 2)⁻¹ * t ^ 2 - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
  have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (t ^ 2 - 1) := mul_nonneg hw.le ht2
  have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ * t ^ 2 := by linarith
  have hi : Real.exp (-t) ≤ Real.exp (-t) * t :=
    le_mul_of_one_le_right (Real.exp_pos _).le ht
  have hii : besselJ0 t * besselJ0 t ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by
    calc besselJ0 t * besselJ0 t
        ≤ besselJ0 t * besselJ0 t * (2 * (1 + t ^ 2)⁻¹ * t ^ 2) :=
          le_mul_of_one_le_right hA2n h2w
      _ = besselJ0 t * besselJ0 t * t * (2 * (1 + t ^ 2)⁻¹ * t) := by ring
      _ ≤ besselJE 1 * (2 * (1 + t ^ 2)⁻¹ * t) :=
          mul_le_mul_of_nonneg_right hsq'
            (mul_nonneg (mul_nonneg zero_le_two hw.le) ht0.le)
      _ = 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
  have e : (Real.exp (-t) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹) * t
      = Real.exp (-t) * t + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
  have hexp := Real.exp_pos (-t)
  rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le, e]
  constructor
  · linarith
  · linarith
