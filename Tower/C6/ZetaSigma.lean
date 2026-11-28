import Mathlib
import Tower.RV6.Psi

/-!
# `Σ σ₃(n) n^{-s} = ζ(s) ζ(s - 3)`

The first step towards `RungC0`: the Dirichlet series of `σ₃` is `ζ(s) ζ(s - 3)` for `Re s > 4`
(`σ₃ = 1 * id³`, Mathlib's `zeta_mul_pow_eq_sigma`, and the product of absolutely convergent L-series), and
the divisor sum `sig` of part 1 is Mathlib's `σ`.
-/

namespace Tower.C6

/-- The divisor sum of part 1 is Mathlib's `σ`. -/
theorem sig_eq_sigma (k n : ℕ) : Tower.RV6.sig k n = ((ArithmeticFunction.sigma k n : ℕ) : ℝ) := by
  rw [ArithmeticFunction.sigma_apply, Nat.cast_sum]
  unfold Tower.RV6.sig
  refine Finset.sum_congr rfl (fun d _ => ?_)
  exact (Nat.cast_pow d k).symm

/-- `pow 3`, as a complex arithmetic function, is `n ↦ n³` off `0`. -/
theorem pow3_apply {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n = (n : ℂ) ^ 3 := by
  have hc : ¬((3 : ℕ) = 0 ∧ n = 0) := by omega
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply, if_neg hc]
  exact Nat.cast_pow n 3

theorem term_pow3 (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => (ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n) s n
      = LSeries.term 1 (s - 3) n := by
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn, LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [pow3_apply hn, Pi.one_apply, Complex.cpow_sub _ _ hn', Complex.cpow_ofNat, one_div_div]

/-- `Σ n³ n^{-s} = ζ(s - 3)` for `Re s > 4`. -/
theorem LSeries_pow3 {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n => (ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n) s
      = riemannZeta (s - 3) := by
  have h3 : 1 < (s - 3).re := by
    have e : (s - 3).re = s.re - 3 := by simp
    linarith
  rw [← LSeries_one_eq_riemannZeta h3]
  unfold LSeries
  exact tsum_congr (fun n => term_pow3 s n)

theorem LSeriesSummable_pow3 {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 4) hs ⟨1, fun n hn => ?_⟩
  show ‖(ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n‖ ≤ 1 * (n : ℝ) ^ ((4 : ℝ) - 1)
  have e2 : (n : ℝ) ^ ((4 : ℝ) - 1) = (n : ℝ) ^ 3 := by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : ‖(ArithmeticFunction.pow 3 : ArithmeticFunction ℂ) n‖ = (n : ℝ) ^ 3 := by
    rw [pow3_apply hn, norm_pow, Complex.norm_natCast]
  rw [h1, e2]
  linarith

/-- **`Σ σ₃(n) n^{-s} = ζ(s) ζ(s - 3)`** for `Re s > 4`. -/
theorem LSeries_sigma3 {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.sigma 3 n : ℕ) : ℂ)) s
      = riemannZeta s * riemannZeta (s - 3) := by
  have h1 : 1 < s.re := by linarith
  have hz : LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr h1
  have hp := LSeriesSummable_pow3 hs
  have hmul := ArithmeticFunction.LSeries_mul' (f := (ArithmeticFunction.zeta : ArithmeticFunction ℂ))
    (g := (ArithmeticFunction.pow 3 : ArithmeticFunction ℂ)) hz hp
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.zeta_mul_pow_eq_sigma] at hmul
  have hZ : LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta h1
  rw [hZ, LSeries_pow3 hs] at hmul
  exact hmul

end Tower.C6
