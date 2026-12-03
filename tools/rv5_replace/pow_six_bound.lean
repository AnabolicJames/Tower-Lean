theorem pow_five_bound {a : ℝ} (ha : |a| ≤ 1) : 0 ≤ 1 - a ^ 5 ∧ 1 - a ^ 5 ≤ 5 * (1 - a) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  have hk : ∀ k : ℕ, a ^ k ≤ 1 := by
    intro k
    have h1 : a ^ k ≤ |a ^ k| := le_abs_self _
    have h2 : |a ^ k| = |a| ^ k := abs_pow a k
    have h3 : |a| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
    linarith
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  rw [pow_one] at h1
  have hS : 1 + a + a ^ 2 + a ^ 3 + a ^ 4 ≤ 5 := by linarith
  have hS0 : 0 ≤ 1 + a + a ^ 2 + a ^ 3 + a ^ 4 := by
    have e : 1 + a + a ^ 2 + a ^ 3 + a ^ 4 = (1 + a) * (1 + a ^ 2) + a ^ 4 := by ring
    have ha1 : 0 ≤ 1 + a := by linarith
    have ha2 : 0 ≤ 1 + a ^ 2 := by positivity
    have ha4 : 0 ≤ a ^ 4 := by positivity
    rw [e]
    exact add_nonneg (mul_nonneg ha1 ha2) ha4
  have h1a : 0 ≤ 1 - a := by linarith
  have e : 1 - a ^ 5 = (1 - a) * (1 + a + a ^ 2 + a ^ 3 + a ^ 4) := by ring
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_nonneg h1a hS0
  · rw [e, mul_comm 5 (1 - a)]
    exact mul_le_mul_of_nonneg_left hS h1a

/-- `|J₀(t)⁵| ≤ 1` for `t ≥ 0`. -/
theorem abs_besselJ0_pow_five_le_one {t : ℝ} (ht : 0 ≤ t) : |besselJ0 t ^ 5| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_besselJ0_le_one ht)

/-- `|J₀(t)⁵| ≤ J₀(t)²` for `t ≥ 0`: the odd power is handled through its absolute value. -/
theorem abs_besselJ0_pow_five_le_sq {t : ℝ} (ht : 0 ≤ t) :
    |besselJ0 t ^ 5| ≤ besselJ0 t * besselJ0 t := by
  have hJ := abs_besselJ0_le_one ht
  have h0 := abs_nonneg (besselJ0 t)
  have e : |besselJ0 t ^ 5| = |besselJ0 t| ^ 2 * |besselJ0 t| ^ 3 := by
    rw [abs_pow]
    ring
  have h3 : |besselJ0 t| ^ 3 ≤ 1 := pow_le_one₀ h0 hJ
  have h2 : |besselJ0 t| ^ 2 = besselJ0 t * besselJ0 t := by
    rw [sq_abs]
    ring
  have hsq : 0 ≤ besselJ0 t * besselJ0 t := mul_self_nonneg _
  rw [e, h2]
  calc besselJ0 t * besselJ0 t * |besselJ0 t| ^ 3
      ≤ besselJ0 t * besselJ0 t * 1 := mul_le_mul_of_nonneg_left h3 hsq
    _ = besselJ0 t * besselJ0 t := mul_one _
