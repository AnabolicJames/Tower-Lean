import Mathlib
import Tower.C6.ZetaSigma
import Tower.RV6.QSeries
import Tower.RV6.Eichler2

/-!
# The Dirichlet series of the `q`-coefficients of `ĝ`

`ĝ(ix) = 32 (9 S₃(x) - 144 S₃(2x) - 81 S₃(3x) + 1296 S₃(6x)) = Σ bh(n) e^{-2πnx}` (`ghatE_eq_qa_bh`, RV6's
`qa_comb4`), and for `Re s > 5`

**`LSeries_bh`**: `Σ bh(n) n^{-s} = (288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s) ζ(s - 3)`,

from `LSeries_sigma3` and the dilation `Σ_{d | n} f(n/d) n^{-s} = d^{-s} Σ f(m) m^{-s}` (`LSeries_dil`).
-/

namespace Tower.C6

open Real
open Tower.RV6 (qa sig ghatE ghatE_eq_qa qa_comb4 sig_abs_le dil_abs_le)

/-- The `q`-coefficients of `ĝ`. -/
noncomputable def bh (n : ℕ) : ℝ :=
  288 * sig 3 n + (-4608) * (if 2 ∣ n then sig 3 (n / 2) else 0)
    + (-2592) * (if 3 ∣ n then sig 3 (n / 3) else 0) + 41472 * (if 6 ∣ n then sig 3 (n / 6) else 0)

/-- `ĝ = Σ bh(n) e^{-2πnx}`. -/
theorem ghatE_eq_qa_bh {x : ℝ} (hx : 0 < x) : ghatE x = qa bh x := by
  have h := qa_comb4 (A := sig 3) zero_le_one (sig_abs_le 3) 288 (-4608) (-2592) 41472 hx
  show ghatE x = qa (fun n => 288 * sig 3 n + (-4608) * (if 2 ∣ n then sig 3 (n / 2) else 0)
    + (-2592) * (if 3 ∣ n then sig 3 (n / 3) else 0) + 41472 * (if 6 ∣ n then sig 3 (n / 6) else 0)) x
  rw [h, ghatE_eq_qa hx]
  ring

theorem bh_abs_le (n : ℕ) : |bh n| ≤ 48960 * (n : ℝ) ^ 4 := by
  have h1 := sig_abs_le 3 n
  have h2 := dil_abs_le zero_le_one (sig_abs_le 3) 2 n
  have h3 := dil_abs_le zero_le_one (sig_abs_le 3) 3 n
  have h6 := dil_abs_le zero_le_one (sig_abs_le 3) 6 n
  have e : (n : ℝ) ^ (3 + 1) = (n : ℝ) ^ 4 := by norm_num
  rw [e] at h1 h2 h3 h6
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have a6 := abs_le.mp h6
  unfold bh
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2]

/-! ## Dilation of Dirichlet series -/

/-- `Σ_{d | n} f(n/d) n^{-s} = d^{-s} Σ f(m) m^{-s}`. -/
theorem LSeries_dil (f : ℕ → ℂ) (d : ℕ) (hd : 0 < d) (s : ℂ) :
    LSeries (fun n => if d ∣ n then f (n / d) else 0) s = (d : ℂ) ^ (-s) * LSeries f s := by
  unfold LSeries
  have hg : Function.Injective (fun m : ℕ => d * m) :=
    fun i j h => Nat.eq_of_mul_eq_mul_left hd h
  have hsupp : Function.support (LSeries.term (fun n => if d ∣ n then f (n / d) else 0) s)
      ⊆ Set.range (fun m : ℕ => d * m) := by
    intro n hn
    rw [Function.mem_support] at hn
    by_cases h : d ∣ n
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, hm.symm⟩
    · exfalso
      apply hn
      rcases eq_or_ne n 0 with h0 | h0
      · rw [h0, LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero h0, if_neg h, zero_div]
  rw [← hg.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  show LSeries.term (fun n => if d ∣ n then f (n / d) else 0) s (d * m)
    = (d : ℂ) ^ (-s) * LSeries.term f s m
  rcases eq_or_ne m 0 with hm | hm
  · rw [hm, mul_zero, LSeries.term_zero, LSeries.term_zero, mul_zero]
  · have hdm : d * m ≠ 0 := Nat.mul_ne_zero hd.ne' hm
    rw [LSeries.term_of_ne_zero hdm, LSeries.term_of_ne_zero hm, if_pos (dvd_mul_right d m),
      Nat.mul_div_cancel_left m hd, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    ring

/-- Growth `‖f n‖ ≤ C n⁴` gives absolute convergence for `Re s > 5`. -/
theorem LSeriesSummable_of_pow4 {f : ℕ → ℂ} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C * (n : ℝ) ^ 4) {s : ℂ}
    (hs : 5 < s.re) : LSeriesSummable f s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 5) hs ⟨C, fun n _ => ?_⟩
  have e : (n : ℝ) ^ ((5 : ℝ) - 1) = (n : ℝ) ^ 4 := by
    rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e]
  exact hf n

theorem LSeriesSummable_sig3 {s : ℂ} (hs : 5 < s.re) :
    LSeriesSummable (fun n => (sig 3 n : ℂ)) s := by
  refine LSeriesSummable_of_pow4 (C := 1) (fun n => ?_) hs
  show ‖(sig 3 n : ℂ)‖ ≤ 1 * (n : ℝ) ^ 4
  have h := sig_abs_le 3 n
  have e : (n : ℝ) ^ (3 + 1) = (n : ℝ) ^ 4 := by norm_num
  rw [e] at h
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h

theorem LSeriesSummable_dil3 (d : ℕ) {s : ℂ} (hs : 5 < s.re) :
    LSeriesSummable (fun n => if d ∣ n then (sig 3 (n / d) : ℂ) else 0) s := by
  refine LSeriesSummable_of_pow4 (C := 1) (fun n => ?_) hs
  show ‖(if d ∣ n then (sig 3 (n / d) : ℂ) else 0)‖ ≤ 1 * (n : ℝ) ^ 4
  have h := dil_abs_le zero_le_one (sig_abs_le 3) d n
  have e : (n : ℝ) ^ (3 + 1) = (n : ℝ) ^ 4 := by norm_num
  rw [e] at h
  by_cases hd : d ∣ n
  · rw [if_pos hd, Complex.norm_real, Real.norm_eq_abs]
    rw [if_pos hd] at h
    exact h
  · rw [if_neg hd, norm_zero]
    positivity

/-- `Σ σ₃(n) n^{-s} = ζ(s) ζ(s - 3)`, with the divisor sum of part 1. -/
theorem LSeries_sig3 {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n => (sig 3 n : ℂ)) s = riemannZeta s * riemannZeta (s - 3) := by
  have e : (fun n => (sig 3 n : ℂ)) = fun n => ((ArithmeticFunction.sigma 3 n : ℕ) : ℂ) := by
    funext n
    rw [sig_eq_sigma]
    exact Complex.ofReal_natCast _
  rw [e]
  exact LSeries_sigma3 hs

/-- **The Dirichlet series of the `q`-coefficients of `ĝ`.** -/
theorem LSeries_bh {s : ℂ} (hs : 5 < s.re) :
    LSeries (fun n => (bh n : ℂ)) s
      = (288 - 4608 * (2 : ℂ) ^ (-s) - 2592 * (3 : ℂ) ^ (-s) + 41472 * (6 : ℂ) ^ (-s))
        * (riemannZeta s * riemannZeta (s - 3)) := by
  have hfun : (fun n => (bh n : ℂ)) = (288 : ℂ) • (fun n => (sig 3 n : ℂ))
      + (-4608 : ℂ) • (fun n => if 2 ∣ n then (sig 3 (n / 2) : ℂ) else 0)
      + (-2592 : ℂ) • (fun n => if 3 ∣ n then (sig 3 (n / 3) : ℂ) else 0)
      + (41472 : ℂ) • (fun n => if 6 ∣ n then (sig 3 (n / 6) : ℂ) else 0) := by
    funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold bh
    split_ifs <;> push_cast <;> ring
  have s1 := LSeriesSummable_sig3 hs
  have s2 := LSeriesSummable_dil3 2 hs
  have s3 := LSeriesSummable_dil3 3 hs
  have s6 := LSeriesSummable_dil3 6 hs
  rw [hfun,
    LSeries_add (((s1.smul (288 : ℂ)).add (s2.smul (-4608 : ℂ))).add (s3.smul (-2592 : ℂ)))
      (s6.smul (41472 : ℂ)),
    LSeries_add ((s1.smul (288 : ℂ)).add (s2.smul (-4608 : ℂ))) (s3.smul (-2592 : ℂ)),
    LSeries_add (s1.smul (288 : ℂ)) (s2.smul (-4608 : ℂ)),
    LSeries_smul, LSeries_smul, LSeries_smul, LSeries_smul,
    LSeries_dil (fun n => (sig 3 n : ℂ)) 2 (by norm_num),
    LSeries_dil (fun n => (sig 3 n : ℂ)) 3 (by norm_num),
    LSeries_dil (fun n => (sig 3 n : ℂ)) 6 (by norm_num),
    LSeries_sig3 (s := s) (by linarith)]
  push_cast
  ring

end Tower.C6
