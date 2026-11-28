import Mathlib
import Tower.C6.LSeriesG

/-!
# The Mellin transform of `ĝ` for `Re s > 5`

With `ĝ(it) = Σ bh(n) e^{-2πnt}` (`ghatE_eq_qa_bh`), Mathlib's `hasSum_mellin` ("the Mellin transform of a
power series in `e^{-t}` is a Dirichlet series") gives

**`mellin_ghC_eq`**: `∫₀^∞ t^{s-1} ĝ(it) dt = Γ(s)(2π)^{-s}(288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s) ζ(s - 3)`

for `Re s > 5`.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (qa sig ghatE summable_qa sig_zero)

/-- `ĝ(it)` as a complex function. -/
noncomputable def ghC (t : ℝ) : ℂ := (ghatE t : ℂ)

theorem bh_zero : bh 0 = 0 := by
  unfold bh
  simp [sig_zero]

theorem hasSum_ghC {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (bh n : ℂ) * ((Real.exp (-(2 * π * (n : ℝ)) * t) : ℝ) : ℂ)) (ghC t) := by
  have h := (summable_qa bh_abs_le ht).hasSum
  have e : (fun n : ℕ => (bh n : ℂ) * ((Real.exp (-(2 * π * (n : ℝ)) * t) : ℝ) : ℂ))
      = fun n : ℕ => ((bh n * Real.exp (-(2 * π * (n : ℝ) * t)) : ℝ) : ℂ) := by
    funext n
    rw [show -(2 * π * (n : ℝ)) * t = -(2 * π * (n : ℝ) * t) by ring, Complex.ofReal_mul]
  rw [e]
  unfold ghC
  rw [ghatE_eq_qa_bh ht]
  exact Complex.hasSum_ofReal.mpr h

/-- `Σ |bh(n)| / (2πn)^{Re s}` converges for `Re s > 5`. -/
theorem summable_bh_mellin {s : ℂ} (hs : 5 < s.re) :
    Summable (fun n : ℕ => ‖(bh n : ℂ)‖ / (2 * π * (n : ℝ)) ^ s.re) := by
  have hL : LSeriesSummable (fun n => (bh n : ℂ)) s := by
    refine LSeriesSummable_of_pow4 (C := 48960) (fun n => ?_) hs
    show ‖(bh n : ℂ)‖ ≤ 48960 * (n : ℝ) ^ 4
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact bh_abs_le n
  have hN : Summable (fun n => ‖LSeries.term (fun n => (bh n : ℂ)) s n‖) :=
    summable_norm_iff.mpr hL
  have hC := hN.mul_left ((2 * π) ^ (-s.re))
  refine hC.congr (fun n => ?_)
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with hn | hn
  · rw [if_pos hn, hn, bh_zero]
    simp
  · rw [if_neg hn, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) (Nat.cast_nonneg n),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * π)]
    ring

/-- `mellin ĝ (s) = Γ(s) (2π)^{-s} L(bh, s)` for `Re s > 5`. -/
theorem mellin_ghC {s : ℂ} (hs : 5 < s.re) :
    mellin ghC s = Complex.Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s) * LSeries (fun n => (bh n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have hp : ∀ n : ℕ, (bh n : ℂ) = 0 ∨ 0 < 2 * π * (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · left
      rw [h, bh_zero, Complex.ofReal_zero]
    · right
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h
      exact mul_pos (by positivity) hn
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasSum
      (fun n : ℕ => (bh n : ℂ) * ((Real.exp (-(2 * π * (n : ℝ)) * t) : ℝ) : ℂ)) (ghC t) :=
    fun t ht => hasSum_ghC ht
  have h := hasSum_mellin hp hs0 hF (summable_bh_mellin hs)
  rw [← h.tsum_eq]
  unfold LSeries
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · rw [hn, LSeries.term_zero, bh_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (Nat.cast_nonneg n),
      Complex.ofReal_natCast, Complex.cpow_neg]
    ring

/-- **The Mellin transform of `ĝ`** for `Re s > 5`. -/
theorem mellin_ghC_eq {s : ℂ} (hs : 5 < s.re) :
    mellin ghC s = Complex.Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s)
      * ((288 - 4608 * (2 : ℂ) ^ (-s) - 2592 * (3 : ℂ) ^ (-s) + 41472 * (6 : ℂ) ^ (-s))
        * (riemannZeta s * riemannZeta (s - 3))) := by
  rw [mellin_ghC hs, LSeries_bh hs]

end Tower.C6
