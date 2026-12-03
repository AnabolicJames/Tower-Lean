/-- `J₀(e^u)⁵ e^{σu}` is integrable on `ℝ` for `0 < σ < 2`.  (The fifth power decays like
`t^{-5/2}`; the bound used here is `t^{-2}`, which is enough for `0 < σ < 1`.) -/
theorem integrable_besselJ0_pow_five_exp {σ : ℝ} (hσ : 0 < σ) (hσ2 : σ < 2) :
    Integrable (fun u : ℝ => besselJ0 (Real.exp u) ^ 5 * Real.exp (σ * u)) :=
  integrable_mul_exp_of_bounds
    (g := fun u : ℝ => besselJ0 (Real.exp u) ^ 5)
    (A := 1) (B := besselJE 1 ^ 2) (α := 2) (b := 0)
    continuous_besselJ0_pow_five_exp.aestronglyMeasurable
    zero_le_one
    (fun u _ => besselJ0_pow_five_exp_abs_le_small u)
    (fun _ hu => besselJ0_pow_five_exp_abs_le_large hu) hσ hσ2
