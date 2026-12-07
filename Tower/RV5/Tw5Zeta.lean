import Mathlib.NumberTheory.ZetaValues

/-!
# `ζ(2)` and `ζ(4)` in the form used by the lattice sums

Mathlib's `hasSum_zeta_two`, `hasSum_zeta_four` with the summation index shifted by one:
`∑_{n ≥ 0} (n + 1)⁻² = π²/6` and `∑_{n ≥ 0} (n + 1)⁻⁴ = π⁴/90`.  Used by `Tw5Lat2.lean`, `Tw5Lat4.lean` for the
values of the lattice sums at `s = 0`.
-/

namespace Tower.RV5

theorem hasSum_inv_succ_pow_two :
    HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simpa using h

theorem hasSum_inv_succ_pow_four :
    HasSum (fun n : ℕ => (((n : ℝ) + 1) ^ 4)⁻¹) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simpa using h

end Tower.RV5
