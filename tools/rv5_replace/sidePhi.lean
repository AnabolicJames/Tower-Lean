/-- `(3/8) ((2/π) K₀)⁵ + (15/8) I₀ ((2/π) K₀)⁴ + (5/2) I₀² ((2/π) K₀)³` at `v`. -/
noncomputable def sidePhi (v : ℝ) : ℝ :=
  3 / 8 * (2 / π * besselK0 v) ^ 5
    + 15 / 8 * besselI0 v * (2 / π * besselK0 v) ^ 4
    + 5 / 2 * besselI0 v ^ 2 * (2 / π * besselK0 v) ^ 3
