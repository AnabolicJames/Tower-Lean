/-- `I₀² K₀³ (e^u) ≤ κ e^{-3u}` for `u > 0`, `κ = e K₀(1)`: `(I₀ K₀)² ≤ t⁻²` and
`K₀(t) ≤ κ e^{-t} ≤ κ / t` for `t ≥ 1`. -/
theorem besselIK23_exp_abs_le_large {u : ℝ} (hu : 0 < u) :
    |besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3|
      ≤ Real.exp 1 * besselK0 1 * Real.exp (-3 * u) := by
  have hE : 0 < Real.exp u := Real.exp_pos u
  have ht : 1 ≤ Real.exp u := one_le_exp_of_pos hu
  have hIK := besselI0_mul_besselK0_le hE
  have hnn : 0 ≤ besselI0 (Real.exp u) * besselK0 (Real.exp u) :=
    mul_nonneg (besselI0_pos _).le (besselK0_nonneg _)
  have h2 : (besselI0 (Real.exp u) * besselK0 (Real.exp u)) ^ 2 ≤ (1 / Real.exp u) ^ 2 :=
    pow_le_pow_left₀ hnn hIK 2
  have hK := besselK0_le_kappa_exp ht
  have hκ : 0 ≤ Real.exp 1 * besselK0 1 :=
    mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)
  have hle : Real.exp u ≤ Real.exp (Real.exp u) := by
    have h := Real.add_one_le_exp (Real.exp u)
    linarith
  have hinv : Real.exp (-Real.exp u) ≤ 1 / Real.exp u := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hE hle
  have hK' : besselK0 (Real.exp u) ≤ Real.exp 1 * besselK0 1 * (1 / Real.exp u) :=
    le_trans hK (mul_le_mul_of_nonneg_left hinv hκ)
  have hK0 := besselK0_nonneg (Real.exp u)
  have e1 : besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3
      = (besselI0 (Real.exp u) * besselK0 (Real.exp u)) ^ 2 * besselK0 (Real.exp u) := by ring
  have e2 : (1 / Real.exp u) ^ 2 * (Real.exp 1 * besselK0 1 * (1 / Real.exp u))
      = Real.exp 1 * besselK0 1 * Real.exp (-3 * u) := by
    rw [exp_neg_three_mul, Real.exp_neg]
    ring
  have hnn3 : 0 ≤ besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3 :=
    mul_nonneg (pow_nonneg (besselI0_pos _).le 2) (pow_nonneg hK0 3)
  have hsq0 : 0 ≤ (1 / Real.exp u) ^ 2 := by positivity
  rw [abs_of_nonneg hnn3, e1, ← e2]
  exact mul_le_mul h2 hK' hK0 hsq0
