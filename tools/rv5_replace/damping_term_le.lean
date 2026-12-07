/-- The damping term `(1 - e^{-δt}) J₀(t)⁵ / t` is at most `(2 + 2 E(1)) / (1 + t²)` in absolute
value, for `0 ≤ δ ≤ 1`.  (With five steps the power of `J₀` is odd and the term has no sign.) -/
theorem damping_term_abs_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ℝ} (ht : 0 < t) :
    |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      ≤ (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ := by
  have hq0 : 0 ≤ |besselJ0 t ^ 5| := abs_nonneg _
  have hq1 := abs_besselJ0_pow_five_le_one ht.le
  have hE := besselJE_one_nonneg
  have hδt : 0 ≤ δ * t := mul_nonneg hδ0 ht.le
  have hd1 := exp_neg_damp_le_one hδ0 ht
  have hd2 : -δ * t + 1 ≤ Real.exp (-δ * t) := Real.add_one_le_exp (-δ * t)
  have hd0 := Real.exp_pos (-δ * t)
  have hs0 : 0 ≤ 1 - Real.exp (-δ * t) := by linarith
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hw : 0 < (1 + t ^ 2)⁻¹ := inv_pos.mpr hpos
  have e1 : (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have eabs : |(1 - Real.exp (-δ * t)) * besselJ0 t ^ 5 / t|
      = (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| / t := by
    rw [abs_div, abs_mul, abs_of_nonneg hs0, abs_of_pos ht]
  rw [eabs, div_le_iff₀ ht]
  rcases le_total t 1 with h | h
  · have hδt1 : δ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hδ1 ht.le
    have hs1 : 1 - Real.exp (-δ * t) ≤ t := by linarith
    have hsq : (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| ≤ t * 1 :=
      mul_le_mul hs1 hq1 hq0 ht.le
    have htt : t * t ≤ 1 * 1 := mul_le_mul h h ht.le zero_le_one
    have ht2 : 0 ≤ 1 - t ^ 2 := by
      rw [pow_two]
      linarith
    have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (1 - t ^ 2) := mul_nonneg hw.le ht2
    have e2 : (1 + t ^ 2)⁻¹ * (1 - t ^ 2)
        = 2 * (1 + t ^ 2)⁻¹ - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
    have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ := by linarith
    have h4 : t * 1 ≤ t * (2 * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h2w ht.le
    have h5 : 0 ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hE) hw.le) ht.le
    have e3 : (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ * t
        = t * (2 * (1 + t ^ 2)⁻¹) + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    rw [e3]
    linarith
  · have hs1 : 1 - Real.exp (-δ * t) ≤ 1 := by linarith
    have hqt := abs_besselJ0_pow_five_mul_le h
    have hsq : (1 - Real.exp (-δ * t)) * |besselJ0 t ^ 5| ≤ 1 * |besselJ0 t ^ 5| :=
      mul_le_mul_of_nonneg_right hs1 hq0
    have htt : 1 * 1 ≤ t * t := mul_le_mul h h zero_le_one ht.le
    have ht2 : 0 ≤ t ^ 2 - 1 := by
      rw [pow_two]
      linarith
    have h3 : 0 ≤ (1 + t ^ 2)⁻¹ * (t ^ 2 - 1) := mul_nonneg hw.le ht2
    have e2 : (1 + t ^ 2)⁻¹ * (t ^ 2 - 1)
        = 2 * (1 + t ^ 2)⁻¹ * t ^ 2 - (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by ring
    have h2w : 1 ≤ 2 * (1 + t ^ 2)⁻¹ * t ^ 2 := by linarith
    have hii : |besselJ0 t ^ 5| ≤ 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by
      calc |besselJ0 t ^ 5|
          ≤ |besselJ0 t ^ 5| * (2 * (1 + t ^ 2)⁻¹ * t ^ 2) := le_mul_of_one_le_right hq0 h2w
        _ = |besselJ0 t ^ 5| * t * (2 * (1 + t ^ 2)⁻¹ * t) := by ring
        _ ≤ besselJE 1 * (2 * (1 + t ^ 2)⁻¹ * t) :=
            mul_le_mul_of_nonneg_right hqt
              (mul_nonneg (mul_nonneg zero_le_two hw.le) ht.le)
        _ = 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    have h5 : 0 ≤ 2 * (1 + t ^ 2)⁻¹ * t := mul_nonneg (mul_nonneg zero_le_two hw.le) ht.le
    have e3 : (2 + 2 * besselJE 1) * (1 + t ^ 2)⁻¹ * t
        = 2 * (1 + t ^ 2)⁻¹ * t + 2 * besselJE 1 * (1 + t ^ 2)⁻¹ * t := by ring
    rw [e3]
    linarith
