/-- `I₀(e^u)² K₀(e^u)³ e^{σu}` is integrable on `ℝ` for `0 < σ < 3`. -/
theorem integrable_besselIK23_exp {σ : ℝ} (hσ : 0 < σ) (hσ3 : σ < 3) :
    Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3 * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ => besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
    (A := Real.exp 1 ^ 2) (B := Real.exp 1 * besselK0 1) (α := 3) (b := 3)
    (continuous_besselIK_exp 2 3).aestronglyMeasurable
    (pow_nonneg (Real.exp_pos 1).le 2)
    (fun _ hu => besselIK_exp_abs_le_small 2 3 hu)
    (fun _ hu => besselIK23_exp_abs_le_large hu) hσ hσ3
