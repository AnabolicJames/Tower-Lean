import Mathlib
import Tower.C6.Defs
import Tower.C6.Ladder
import Tower.RV6.QSeries

/-!
# Rung D7, reduced to a bound on the coefficients

`rungD7_of_bounds`: if `Σ |a(n)|/n⁷` converges and the `q`-series of (135) converges on the
imaginary axis, then `Λ(f, 7) = (45/(8π⁷)) L(f, 7)`.  The proof is the termwise Mellin transform
`integral_qa` of `Tower/RV6/QSeries.lean` with `k = 6`, and `6!/(2π)⁷ = 45/(8π⁷)`.
-/

namespace Tower.C6

open Real Tower.RV6

theorem a66_zero : a66 0 = 0 := by
  unfold a66
  simp [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul']

theorem c66_zero : c66 0 = 0 := by
  unfold c66
  rw [a66_zero]
  simp

/-- `L(f, 7)` as the series over `n ≥ 1`. -/
theorem lf7_eq_shift (hs : Summable fun n : ℕ => |c66 (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ 7) :
    Lf7 = ∑' n : ℕ, c66 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 7 := by
  unfold Lf7
  have hsh : Summable fun n : ℕ => c66 (n + 1) / ((n + 1 : ℕ) : ℝ) ^ 7 := by
    refine Summable.of_norm_bounded hs (fun n => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 7)]
  have hsum : Summable fun n : ℕ => c66 n / (n : ℝ) ^ 7 := (summable_nat_add_iff 1).mp hsh
  rw [hsum.tsum_eq_zero_add]
  simp [c66_zero]

/-- **Rung D7 from the coefficient bounds.** -/
theorem rungD7_of_bounds
    (hs : Summable fun n : ℕ => |c66 (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (6 + 1))
    (hy : ∀ y : ℝ, 0 < y → Summable fun n : ℕ => c66 n * Real.exp (-(2 * π * (n : ℝ) * y))) :
    RungD7 := by
  have h := integral_qa c66 c66_zero 6 hs hy
  have hs7 : Summable fun n : ℕ => |c66 (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ 7 := hs
  simp only [show (6 + 1 : ℕ) = 7 from rfl] at h
  unfold RungD7 Lambda7
  rw [h, lf7_eq_shift hs7]
  have h6 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h6]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Tower.C6
