import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder

/-!
# Scaled monomials: the ladder of a product whose decay is only `e^{-t}`

The class `TwAdm` of `Tower/C6/TwMellin.lean` asks for `g = O(e^{-t})` at infinity.  For the monomials
`X^a Y^b Z^c V^d` (`X = I₀`, `Y = t I₁`, `Z = K₀`, `V = t K₁`) with `a + b = 2`, `c + d = 3`, that is, for the ladder of
`I₀² K₀³`, the pointwise bounds of `TwBessel.lean` only give `O(e^{-3t/8})` (and the true size of the worst one is
`t^{5/2} e^{-t}`), so `twAdm_twMono` does not apply.

Remedy: the functions `t ↦ m(3t)`.  **`twAdm_twMonoS`**: `twMonoS a b c d = twMono a b c d (3 ·)` is admissible when
`8(a+b) + (b+d) + 3 ≤ 8(c+d)` (decay `e^{-9t/8}`).  **`hasDerivAt_twMonoS`** is the monomial rule for them, with `9t²` in
place of `t²`.  The scaling is undone on the Mellin side by `three_cpow_mul_twM`:
`3^z · twM (g(3 ·)) z = twM g z`, and `t5_scale_lad` turns a ladder relation of the scaled functions into the relation
that `t5Rec_of_ladder` expects.
-/

namespace Tower.RV5

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
open Tower.C6

/-- `I₀(3t)^a (3t I₁(3t))^b K₀(3t)^c (3t K₁(3t))^d`. -/
noncomputable def twMonoS (a b c d : ℕ) (t : ℝ) : ℝ := twMono a b c d (3 * t)

/-- The monomial rule for the scaled monomials: `θ` commutes with the scaling, and `t²` becomes `9t²`. -/
theorem hasDerivAt_twMonoS (a b c d : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twMonoS a b c d)
      (((a : ℝ) * twMonoS (a - 1) (b + 1) c d t + (b : ℝ) * (9 * t ^ 2) * twMonoS (a + 1) (b - 1) c d t
        - (c : ℝ) * twMonoS a b (c - 1) (d + 1) t
        - (d : ℝ) * (9 * t ^ 2) * twMonoS a b (c + 1) (d - 1) t) / t) t := by
  have h3 : (0 : ℝ) < 3 * t := by positivity
  have ht0 : t ≠ 0 := ht.ne'
  have h := hasDerivAt_twMono a b c d h3
  have hc : HasDerivAt (fun x : ℝ => 3 * x) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  have hcomp := h.comp t hc
  refine hcomp.congr_deriv ?_
  unfold twMonoS
  rw [div_mul_eq_mul_div, div_eq_div_iff h3.ne' ht0]
  ring

theorem continuousOn_twMonoS (a b c d : ℕ) : ContinuousOn (twMonoS a b c d) (Set.Ioi 0) :=
  fun _ ht => (hasDerivAt_twMonoS a b c d ht).continuousAt.continuousWithinAt

theorem twMonoS_nonneg (a b c d : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ twMonoS a b c d t :=
  twMono_nonneg a b c d (by positivity)

/-- For `t ≥ 1` and `8(a+b) + (b+d) + 3 ≤ 8(c+d)`: `I₀^a (tI₁)^b K₀^c (tK₁)^d ≤ 8^b 2^c 16^d e^{-3t/8}`. -/
theorem twMono_le_exp38 {a b c d : ℕ} (h : 8 * (a + b) + (b + d) + 3 ≤ 8 * (c + d)) {t : ℝ}
    (ht : 1 ≤ t) : twMono a b c d t ≤ 8 ^ b * 2 ^ c * 16 ^ d * Real.exp (-(3 * t / 8)) := by
  have h0 : 0 < t := by linarith
  have hX : besselI0 t ≤ Real.exp t := Tower.RV6.besselI0_le_exp h0
  have hY := mul_besselI1_le_exp h0.le
  have hZ := besselK0_le_two_exp (x := t) (by linarith)
  have hV := mul_besselK1_le_exp ht
  have hX0 : 0 ≤ besselI0 t := (Tower.RV6.besselI0_pos t).le
  have hY0 : 0 ≤ t * besselI1 t := mul_nonneg h0.le (Tower.RV6.besselI1_nonneg h0.le)
  have hZ0 : 0 ≤ besselK0 t := Tower.RV6.besselK0_nonneg t
  have hV0 : 0 ≤ t * besselK1 t := mul_nonneg h0.le (Tower.RV6.besselK1_pos h0).le
  have e1 : besselI0 t ^ a ≤ Real.exp ((a : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hX0 hX a
  have e2 : (t * besselI1 t) ^ b ≤ 8 ^ b * Real.exp ((b : ℝ) * (9 * t / 8)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hY0 hY b
  have e3 : besselK0 t ^ c ≤ 2 ^ c * Real.exp ((c : ℝ) * (-t)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hZ0 hZ c
  have e4 : (t * besselK1 t) ^ d ≤ 16 ^ d * Real.exp ((d : ℝ) * (-(7 * t / 8))) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ hV0 hV d
  have hr : (8 : ℝ) * ((a : ℝ) + b) + ((b : ℝ) + d) + 3 ≤ 8 * ((c : ℝ) + d) := by exact_mod_cast h
  have hexp : (a : ℝ) * t + (b : ℝ) * (9 * t / 8) + (c : ℝ) * (-t) + (d : ℝ) * (-(7 * t / 8))
      ≤ -(3 * t / 8) := by
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hr)]
  have hC : (0 : ℝ) ≤ 8 ^ b * 2 ^ c * 16 ^ d := by positivity
  unfold twMono
  calc besselI0 t ^ a * (t * besselI1 t) ^ b * besselK0 t ^ c * (t * besselK1 t) ^ d
      ≤ Real.exp ((a : ℝ) * t) * (8 ^ b * Real.exp ((b : ℝ) * (9 * t / 8)))
          * (2 ^ c * Real.exp ((c : ℝ) * (-t))) * (16 ^ d * Real.exp ((d : ℝ) * (-(7 * t / 8)))) :=
        mul_le_mul (mul_le_mul (mul_le_mul e1 e2 (pow_nonneg hY0 b) (Real.exp_pos _).le) e3
          (pow_nonneg hZ0 c) (by positivity)) e4 (pow_nonneg hV0 d) (by positivity)
    _ = 8 ^ b * 2 ^ c * 16 ^ d * Real.exp ((a : ℝ) * t + (b : ℝ) * (9 * t / 8) + (c : ℝ) * (-t)
          + (d : ℝ) * (-(7 * t / 8))) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ 8 ^ b * 2 ^ c * 16 ^ d * Real.exp (-(3 * t / 8)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC

theorem twLam_three_mul_le {t : ℝ} (ht : 0 < t) : twLam (3 * t) ≤ twLam t := by
  unfold twLam
  have h1 : 2 / (3 * t) ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) ht (by linarith)
  have h2 : (0 : ℝ) < 2 / (3 * t) := by positivity
  linarith [Real.log_le_log h2 h1]

/-- A scaled monomial with `8(a+b) + (b+d) + 3 ≤ 8(c+d)` is admissible. -/
theorem twAdm_twMonoS {a b c d : ℕ} (h : 8 * (a + b) + (b + d) + 3 ≤ 8 * (c + d)) :
    TwAdm 0 (twMonoS a b c d) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (a + b) + 8 ^ b * 2 ^ c * 16 ^ d)
    (C' := 8 ^ b * 2 ^ c * 16 ^ d) (k := 0) (m := c) (continuousOn_twMonoS a b c d)
    (by rw [Nat.cast_zero, neg_zero]) (fun t ht ht1 => ?_) (fun t ht => ?_)
  · rw [abs_of_nonneg (twMonoS_nonneg a b c d ht), pow_zero, one_mul]
    have hL1 : 1 ≤ twLam t := one_le_twLam ht ht1
    have hLc : 1 ≤ twLam t ^ c := one_le_pow₀ hL1
    have hC0 : (0 : ℝ) ≤ 8 ^ b * 2 ^ c * 16 ^ d := by positivity
    have he : 0 ≤ Real.exp 1 ^ (a + b) := pow_nonneg (Real.exp_pos 1).le _
    by_cases h3 : 3 * t ≤ 1
    · have h30 : 0 < 3 * t := by positivity
      have h1 := twMono_le_small a b c d h30 h3
      have hb : (3 * t) ^ b ≤ 1 := pow_le_one₀ h30.le h3
      have hL3 : 1 ≤ twLam (3 * t) := one_le_twLam h30 h3
      have hLle : twLam (3 * t) ^ c ≤ twLam t ^ c :=
        pow_le_pow_left₀ (by linarith) (twLam_three_mul_le ht) c
      have hL0 : 0 ≤ twLam (3 * t) ^ c := pow_nonneg (by linarith) c
      calc twMonoS a b c d t ≤ Real.exp 1 ^ (a + b) * (3 * t) ^ b * twLam (3 * t) ^ c := h1
        _ ≤ Real.exp 1 ^ (a + b) * 1 * twLam t ^ c :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb he) hLle hL0 (by positivity)
        _ ≤ (Real.exp 1 ^ (a + b) + 8 ^ b * 2 ^ c * 16 ^ d) * twLam t ^ c := by
            nlinarith [mul_nonneg hC0 (le_trans zero_le_one hLc)]
    · have h3' : 1 ≤ 3 * t := by linarith
      have h1 := twMono_le_exp38 h h3'
      have hexp : Real.exp (-(3 * (3 * t) / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc twMonoS a b c d t ≤ 8 ^ b * 2 ^ c * 16 ^ d * Real.exp (-(3 * (3 * t) / 8)) := h1
        _ ≤ 8 ^ b * 2 ^ c * 16 ^ d * 1 := mul_le_mul_of_nonneg_left hexp hC0
        _ ≤ (Real.exp 1 ^ (a + b) + 8 ^ b * 2 ^ c * 16 ^ d) * twLam t ^ c := by
            nlinarith [mul_nonneg he (le_trans zero_le_one hLc),
              mul_nonneg hC0 (sub_nonneg.mpr hLc)]
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMonoS_nonneg a b c d ht0)]
    have h1 := twMono_le_exp38 h (t := 3 * t) (by linarith)
    have hC0 : (0 : ℝ) ≤ 8 ^ b * 2 ^ c * 16 ^ d := by positivity
    have hexp : Real.exp (-(3 * (3 * t) / 8)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hC0)

/-! ## Undoing the scaling on the Mellin side -/

theorem cpow_three_add_two (z : ℂ) : (3 : ℂ) ^ (z + 2) = 9 * (3 : ℂ) ^ z := by
  rw [Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0), Complex.cpow_two]
  ring

/-- `∫ g(3t) t^{s-1} dt = 3^{-s} ∫ g(t) t^{s-1} dt`. -/
theorem twM_comp_three (g : ℝ → ℝ) (s : ℂ) :
    twM (fun t => g (3 * t)) s = (3 : ℂ) ^ (-s) * twM g s := by
  have h := mellin_comp_mul_left (fun t : ℝ => ((g t : ℝ) : ℂ)) s (a := 3) (by norm_num)
  have e : ((3 : ℝ) : ℂ) = 3 := by norm_num
  rw [e, smul_eq_mul] at h
  exact h

theorem three_cpow_mul_twM (g : ℝ → ℝ) (z : ℂ) :
    (3 : ℂ) ^ z * twM (fun t => g (3 * t)) z = twM g z := by
  rw [twM_comp_three, ← mul_assoc, ← Complex.cpow_add _ _ (by norm_num : (3 : ℂ) ≠ 0),
    add_neg_cancel, Complex.cpow_zero, one_mul]

/-- A ladder relation of the scaled functions, multiplied by `3^z`. -/
theorem t5_scale_lad (z c1 c2 G1 G0 Gm : ℂ) (h : c1 * G1 = -z * G0 - 9 * c2 * Gm) :
    c1 * ((3 : ℂ) ^ z * G1) = -z * ((3 : ℂ) ^ z * G0) - c2 * ((3 : ℂ) ^ (z + 2) * Gm) := by
  rw [cpow_three_add_two]
  linear_combination ((3 : ℂ) ^ z) * h

theorem t5_scale_lad0 (z c1 G1 G0 : ℂ) (h : c1 * G1 = -z * G0) :
    c1 * ((3 : ℂ) ^ z * G1) = -z * ((3 : ℂ) ^ z * G0) := by
  linear_combination ((3 : ℂ) ^ z) * h

theorem t5_scale_lad5 (z c2 G0 Gm : ℂ) (h : 0 = -z * G0 - 9 * c2 * Gm) :
    0 = -z * ((3 : ℂ) ^ z * G0) - c2 * ((3 : ℂ) ^ (z + 2) * Gm) := by
  rw [cpow_three_add_two]
  linear_combination ((3 : ℂ) ^ z) * h

end Tower.RV5
