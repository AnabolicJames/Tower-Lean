import Mathlib
import Tower.C6.LogMellin

/-!
# The Gram rung, step 18: the antiderivative `Ē` and Theorem B′ integrated

With `d/dx fS(2, x) = 48π Mlg2 x` (`hasDerivAt_fS_two`) and `d/dx fC(3, x) = −2π fS(2, x)` (`hasDerivAt_fC_three`, termwise), the
closed form of `ρ̃` (`rhoT_closed2`) has the absolutely convergent antiderivative

  `Ē(t) = (96/(5π²)) (6t − 3/2) fS(2, 3t) − (6432/(35π³)) fC(3, 3t) − (12672/(35π³)) fC(3, 2t)`   (**`hasDerivAt_Ebar`**),

and with Theorem B′ in structural form (`thmB_struct`: `d/dt (f_L − Ψ̃_H) = ρ̃`), the mean value theorem gives
**`thmB_const`**: `f_L − Ψ̃_H − Ē` is constant on `(0, 1/3)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`d/dx fC(3, x) = −2π fS(2, x)`** (termwise differentiation). -/
theorem hasDerivAt_fC_three (x : ℝ) : HasDerivAt (fC 3) (-(2 * π) * fS 2 x) x := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hu : Summable (fun m : ℕ => 2 * π * (1 / ((m : ℝ) + 1) ^ 2)) :=
    (summable_one_div_succ_pow (s := 2) le_rfl).mul_left (2 * π)
  have hg : ∀ (m : ℕ) (y : ℝ), HasDerivAt (fun z => Real.cos (2 * π * ((m : ℝ) + 1) * z) / ((m : ℝ) + 1) ^ 3)
      (-(2 * π) * (Real.sin (2 * π * ((m : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 2)) y := by
    intro m y
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h1 := (((hasDerivAt_id' y).const_mul (2 * π * ((m : ℝ) + 1))).cos).div_const (((m : ℝ) + 1) ^ 3)
    refine h1.congr_deriv ?_
    first | (field_simp; done) | (field_simp; ring)
  have hg' : ∀ (m : ℕ) (y : ℝ), ‖-(2 * π) * (Real.sin (2 * π * ((m : ℝ) + 1) * y) / ((m : ℝ) + 1) ^ 2)‖
      ≤ 2 * π * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m y
    have hm : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos h2pi, abs_div, abs_of_pos hm]
    have hs := Real.abs_sin_le_one (2 * π * ((m : ℝ) + 1) * y)
    gcongr
  have hg0 : Summable (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 3) :=
    summable_bdd_div_succ_pow (s := 3) (by norm_num) (T := fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x))
      (C := 1) (fun m => Real.abs_cos_le_one _)
  have h := hasDerivAt_tsum hu hg hg' hg0 x
  rw [tsum_mul_left] at h
  exact h

/-- **The antiderivative of `ρ̃`**. -/
noncomputable def Ebar (t : ℝ) : ℝ :=
  96 / (5 * π ^ 2) * ((6 * t - 3 / 2) * fS 2 (3 * t)) - 6432 / (35 * π ^ 3) * fC 3 (3 * t)
    - 12672 / (35 * π ^ 3) * fC 3 (2 * t)

/-- **`Ē′ = ρ̃`** on `(0, 1/3)`. -/
theorem hasDerivAt_Ebar {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt Ebar (rhoT t) t := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hl3 : HasDerivAt (fun s : ℝ => 3 * s) (3 * 1) t := (hasDerivAt_id' t).const_mul (3 : ℝ)
  have hl2 : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hS3 : HasDerivAt (fun s => fS 2 (3 * s)) (48 * π * Mlg2 (3 * t) * (3 * 1)) t :=
    (hasDerivAt_fS_two (x := 3 * t) (by linarith) (by linarith)).comp t hl3
  have hC3 : HasDerivAt (fun s => fC 3 (3 * s)) (-(2 * π) * fS 2 (3 * t) * (3 * 1)) t :=
    (hasDerivAt_fC_three (3 * t)).comp t hl3
  have hC2 : HasDerivAt (fun s => fC 3 (2 * s)) (-(2 * π) * fS 2 (2 * t) * (2 * 1)) t :=
    (hasDerivAt_fC_three (2 * t)).comp t hl2
  have hlin : HasDerivAt (fun s : ℝ => 6 * s - 3 / 2) (6 * 1) t :=
    ((hasDerivAt_id' t).const_mul (6 : ℝ)).sub_const (3 / 2)
  have hE := (((hlin.mul hS3).const_mul (96 / (5 * π ^ 2))).sub (hC3.const_mul (6432 / (35 * π ^ 3)))).sub
    (hC2.const_mul (12672 / (35 * π ^ 3)))
  refine hE.congr_deriv ?_
  rw [rhoT_closed2 ht0 ht1]
  field_simp
  ring

/-- The difference `f_L − Ψ̃_H − Ē` has derivative `0` on `(0, 1/3)`. -/
theorem hasDerivAt_thmB_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    HasDerivAt (fun t => fL t - PsiH t - Ebar t) 0 t := by
  have h := (thmB_struct ht0 ht1).sub (hasDerivAt_Ebar ht0 ht1)
  exact h.congr_deriv (sub_self _)

theorem thmB_const_lt {t1 t2 : ℝ} (h1 : 0 < t1) (h12 : t1 < t2) (h2 : t2 < 1 / 3) :
    fL t1 - PsiH t1 - Ebar t1 = fL t2 - PsiH t2 - Ebar t2 := by
  have hc : ContinuousOn (fun t => fL t - PsiH t - Ebar t) (Icc t1 t2) := fun t ht =>
    (hasDerivAt_thmB_zero (by linarith [ht.1]) (by linarith [ht.2])).continuousAt.continuousWithinAt
  obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => fL t - PsiH t - Ebar t) (fun _ => (0 : ℝ)) h12 hc
    (fun t ht => hasDerivAt_thmB_zero (by linarith [ht.1]) (by linarith [ht.2]))
  have hne : t2 - t1 ≠ 0 := by linarith
  have e : (fL t2 - PsiH t2 - Ebar t2 - (fL t1 - PsiH t1 - Ebar t1)) / (t2 - t1) = 0 := hcd.symm
  rcases div_eq_zero_iff.mp e with h0 | h0
  · linarith
  · exact absurd h0 hne

/-- **Theorem B′ integrated**: `f_L − Ψ̃_H − Ē` is constant on `(0, 1/3)`. -/
theorem thmB_const {t1 t2 : ℝ} (h1 : 0 < t1) (h1' : t1 < 1 / 3) (h2 : 0 < t2) (h2' : t2 < 1 / 3) :
    fL t1 - PsiH t1 - Ebar t1 = fL t2 - PsiH t2 - Ebar t2 := by
  rcases lt_trichotomy t1 t2 with h | h | h
  · exact thmB_const_lt h1 h h2'
  · rw [h]
  · exact (thmB_const_lt h2 h h1').symm

end Tower.C6
