/-- For `t ≥ 1`: `|J₀(t)⁵| t ≤ E(1)`. -/
theorem abs_besselJ0_pow_five_mul_le {t : ℝ} (ht : 1 ≤ t) :
    |besselJ0 t ^ 5| * t ≤ besselJE 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hsq := besselJ0_sq_le ht
  have hsq' : besselJ0 t * besselJ0 t * t ≤ besselJE 1 := (le_div_iff₀ ht0).mp hsq
  have h5 := abs_besselJ0_pow_five_le_sq ht0.le
  exact le_trans (mul_le_mul_of_nonneg_right h5 ht0.le) hsq'
