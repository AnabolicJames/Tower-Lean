import Mathlib
import Tower.RV6.Defs
import Tower.RV6.MellinU
import Tower.RV6.CKernel
import Tower.RV6.CJSeries
import Tower.RV6.CKZero
import Tower.RV6.GPoly
import Tower.RV5.Defs
import Tower.RV5.MellinU

/-!
# Five steps: the declarations of `Tower/RV6/GPoly.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (besselI0 besselIK_exp_abs_le_large besselK0 besselK0_nonneg cJ0
  exists_besselIK_exp_le hK norm_cJ0_le_besselI0 norm_hK_le)

/-- `G(J, H) = (3/8) H⁵ - (15/8) J H⁴ + (5/2) J² H³`: the rotation polynomial for five steps
(`J · G(J, H)` is the six-step polynomial `Tower.RV6.gpoly`). -/
noncomputable def gpoly (J H : ℂ) : ℂ :=
  3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3

/-- `G(j, j + iy) = j⁵ + i ((15/8) j⁴ y + (5/4) j² y³ + (3/8) y⁵)` for real `j`, `y`. -/
theorem gpoly_ofReal_add (j y : ℝ) :
    gpoly (j : ℂ) ((j : ℂ) + (y : ℂ) * Complex.I)
      = ((j ^ 5 : ℝ) : ℂ)
        + ((15 / 8 * j ^ 4 * y + 5 / 4 * j ^ 2 * y ^ 3 + 3 / 8 * y ^ 5 : ℝ) : ℂ)
          * Complex.I := by
  show 3 / 8 * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 5
        - 15 / 8 * (j : ℂ) * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 4
        + 5 / 2 * (j : ℂ) ^ 2 * ((j : ℂ) + (y : ℂ) * Complex.I) ^ 3
      = ((j ^ 5 : ℝ) : ℂ)
        + ((15 / 8 * j ^ 4 * y + 5 / 4 * j ^ 2 * y ^ 3 + 3 / 8 * y ^ 5 : ℝ) : ℂ)
          * Complex.I
  push_cast
  linear_combination ((-3 / 8 : ℂ) * Complex.I * (y : ℂ) ^ 5
      + (-5 / 4 : ℂ) * Complex.I * (j : ℂ) ^ 2 * (y : ℂ) ^ 3
      + (3 / 8 : ℂ) * Complex.I ^ 3 * (y : ℂ) ^ 5) * Complex.I_sq

/-- **`Re G(J, H) = J⁵`** when `J` is real and `Re H = J`. -/
theorem gpoly_re (J : ℝ) (H : ℂ) (hH : H.re = J) : (gpoly (J : ℂ) H).re = J ^ 5 := by
  have h0 : (H.re : ℂ) + (H.im : ℂ) * Complex.I = H := Complex.re_add_im H
  rw [hH] at h0
  have key := gpoly_ofReal_add J H.im
  rw [h0] at key
  rw [key, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

/-- On the imaginary axis: `G(a, -(2i/π) k) · r (c + iσ)` for real `a, k, r, c, σ`. -/
theorem gpoly_I_axis_mul (a k r c σ : ℝ) :
    gpoly (a : ℂ) (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) * ((r : ℂ) * ((c : ℂ) + (σ : ℂ) * Complex.I))
      = ((r * (12 / π ^ 5 * σ * k ^ 5 - 30 / π ^ 4 * c * (a * k ^ 4)
            - 20 / π ^ 3 * σ * (a ^ 2 * k ^ 3)) : ℝ) : ℂ)
        + ((r * (-(12 / π ^ 5 * c * k ^ 5) - 30 / π ^ 4 * σ * (a * k ^ 4)
            + 20 / π ^ 3 * c * (a ^ 2 * k ^ 3)) : ℝ) : ℂ) * Complex.I := by
  show (3 / 8 * (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) ^ 5
        - 15 / 8 * (a : ℂ) * (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) ^ 4
        + 5 / 2 * (a : ℂ) ^ 2 * (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) ^ 3)
        * ((r : ℂ) * ((c : ℂ) + (σ : ℂ) * Complex.I))
      = ((r * (12 / π ^ 5 * σ * k ^ 5 - 30 / π ^ 4 * c * (a * k ^ 4)
            - 20 / π ^ 3 * σ * (a ^ 2 * k ^ 3)) : ℝ) : ℂ)
        + ((r * (-(12 / π ^ 5 * c * k ^ 5) - 30 / π ^ 4 * σ * (a * k ^ 4)
            + 20 / π ^ 3 * c * (a ^ 2 * k ^ 3)) : ℝ) : ℂ) * Complex.I
  push_cast
  linear_combination ((12 : ℂ) * (c : ℂ) * Complex.I * (k : ℂ) ^ 5 * (π : ℂ)⁻¹ ^ 5 * (r : ℂ)
      + (-12 : ℂ) * (c : ℂ) * Complex.I ^ 3 * (k : ℂ) ^ 5 * (π : ℂ)⁻¹ ^ 5 * (r : ℂ)
      + (12 : ℂ) * Complex.I ^ 2 * (k : ℂ) ^ 5 * (π : ℂ)⁻¹ ^ 5 * (r : ℂ) * (σ : ℂ)
      + (-12 : ℂ) * Complex.I ^ 4 * (k : ℂ) ^ 5 * (π : ℂ)⁻¹ ^ 5 * (r : ℂ) * (σ : ℂ)
      + (-12 : ℂ) * (k : ℂ) ^ 5 * (π : ℂ)⁻¹ ^ 5 * (r : ℂ) * (σ : ℂ)
      + (-30 : ℂ) * (a : ℂ) * (c : ℂ) * Complex.I ^ 2 * (k : ℂ) ^ 4 * (π : ℂ)⁻¹ ^ 4 * (r : ℂ)
      + (30 : ℂ) * (a : ℂ) * (c : ℂ) * (k : ℂ) ^ 4 * (π : ℂ)⁻¹ ^ 4 * (r : ℂ)
      + (30 : ℂ) * (a : ℂ) * Complex.I * (k : ℂ) ^ 4 * (π : ℂ)⁻¹ ^ 4 * (r : ℂ) * (σ : ℂ)
      + (-30 : ℂ) * (a : ℂ) * Complex.I ^ 3 * (k : ℂ) ^ 4 * (π : ℂ)⁻¹ ^ 4 * (r : ℂ) * (σ : ℂ)
      + (-20 : ℂ) * (a : ℂ) ^ 2 * (c : ℂ) * Complex.I * (k : ℂ) ^ 3 * (π : ℂ)⁻¹ ^ 3 * (r : ℂ)
      + (-20 : ℂ) * (a : ℂ) ^ 2 * Complex.I ^ 2 * (k : ℂ) ^ 3 * (π : ℂ)⁻¹ ^ 3 * (r : ℂ) * (σ : ℂ)
      + (20 : ℂ) * (a : ℂ) ^ 2 * (k : ℂ) ^ 3 * (π : ℂ)⁻¹ ^ 3 * (r : ℂ) * (σ : ℂ)) * Complex.I_sq

/-- **The real part on the imaginary axis.** -/
theorem gpoly_I_axis_mul_re (a k r c σ : ℝ) :
    (gpoly (a : ℂ) (-(2 * Complex.I / (π : ℂ)) * (k : ℂ)) * ((r : ℂ) * ((c : ℂ) + (σ : ℂ) * Complex.I))).re
      = r * (12 / π ^ 5 * σ * k ^ 5 - 30 / π ^ 4 * c * (a * k ^ 4)
          - 20 / π ^ 3 * σ * (a ^ 2 * k ^ 3)) := by
  rw [gpoly_I_axis_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

theorem norm_gpoly_le (J H : ℂ) :
    ‖gpoly J H‖
      ≤ 3 / 8 * ‖H‖ ^ 5 + 15 / 8 * ‖J‖ * ‖H‖ ^ 4 + 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3 := by
  have c1 : ‖(3 / 8 : ℂ)‖ = 3 / 8 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have c2 : ‖(15 / 8 : ℂ)‖ = 15 / 8 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have c3 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  have n1 : ‖3 / 8 * H ^ 5‖ = 3 / 8 * ‖H‖ ^ 5 := by
    rw [norm_mul, norm_pow, c1]
  have n2 : ‖15 / 8 * J * H ^ 4‖ = 15 / 8 * ‖J‖ * ‖H‖ ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, c2]
  have n3 : ‖5 / 2 * J ^ 2 * H ^ 3‖ = 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, c3]
  have t1 : ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3‖
      ≤ ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4‖ + ‖5 / 2 * J ^ 2 * H ^ 3‖ :=
    norm_add_le _ _
  have t2 : ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4‖
      ≤ ‖3 / 8 * H ^ 5‖ + ‖15 / 8 * J * H ^ 4‖ := norm_sub_le _ _
  rw [n1, n2] at t2
  rw [n3] at t1
  show ‖3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3‖
    ≤ 3 / 8 * ‖H‖ ^ 5 + 15 / 8 * ‖J‖ * ‖H‖ ^ 4 + 5 / 2 * ‖J‖ ^ 2 * ‖H‖ ^ 3
  linarith

/-- `(3/8) ((2/π) K₀)⁵ + (15/8) I₀ ((2/π) K₀)⁴ + (5/2) I₀² ((2/π) K₀)³` at `v`. -/
noncomputable def sidePhi (v : ℝ) : ℝ :=
  3 / 8 * (2 / π * besselK0 v) ^ 5
    + 15 / 8 * besselI0 v * (2 / π * besselK0 v) ^ 4
    + 5 / 2 * besselI0 v ^ 2 * (2 / π * besselK0 v) ^ 3

/-- Monotonicity of the bound of `norm_gpoly_le` in both arguments. -/
theorem gpoly_bound_mono {j h a b : ℝ} (hj0 : 0 ≤ j) (hja : j ≤ a) (hh0 : 0 ≤ h) (hhb : h ≤ b) :
    3 / 8 * h ^ 5 + 15 / 8 * j * h ^ 4 + 5 / 2 * j ^ 2 * h ^ 3
      ≤ 3 / 8 * b ^ 5 + 15 / 8 * a * b ^ 4 + 5 / 2 * a ^ 2 * b ^ 3 := by
  have ha0 : 0 ≤ a := le_trans hj0 hja
  have a1 : h ^ 5 ≤ b ^ 5 := pow_le_pow_left₀ hh0 hhb 5
  have a2 : j * h ^ 4 ≤ a * b ^ 4 :=
    mul_le_mul hja (pow_le_pow_left₀ hh0 hhb 4) (pow_nonneg hh0 4) ha0
  have a3 : j ^ 2 * h ^ 3 ≤ a ^ 2 * b ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ hj0 hja 2) (pow_le_pow_left₀ hh0 hhb 3) (pow_nonneg hh0 3)
      (pow_nonneg ha0 2)
  linarith

/-- **`‖G(J₀(z), hK z)‖ ≤ sidePhi (Im z)`.** -/
theorem norm_gpoly_cJ0_hK_le (z : ℂ) : ‖gpoly (cJ0 z) (hK z)‖ ≤ sidePhi z.im := by
  have h1 := norm_gpoly_le (cJ0 z) (hK z)
  have h2 := gpoly_bound_mono (norm_nonneg (cJ0 z)) (norm_cJ0_le_besselI0 z)
    (norm_nonneg (hK z)) (norm_hK_le z)
  show ‖gpoly (cJ0 z) (hK z)‖
    ≤ 3 / 8 * (2 / π * besselK0 z.im) ^ 5
      + 15 / 8 * besselI0 z.im * (2 / π * besselK0 z.im) ^ 4
      + 5 / 2 * besselI0 z.im ^ 2 * (2 / π * besselK0 z.im) ^ 3
  exact le_trans h1 h2

/-- **For `0 < δ ≤ 3` there is `C` with `sidePhi(e^u) ≤ C e^{-δu}` for every real `u`.** -/
theorem sidePhi_exp_le {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, sidePhi (Real.exp u) ≤ C * Real.exp (-δ * u) := by
  have hκ : 0 ≤ Real.exp 1 * besselK0 1 :=
    mul_nonneg (Real.exp_pos 1).le (besselK0_nonneg 1)
  have hB15 : (0 : ℝ) ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 5 :=
    mul_nonneg (by norm_num) (pow_nonneg hκ 5)
  have hB24 : (0 : ℝ) ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 :=
    mul_nonneg (by norm_num) (pow_nonneg hκ 4)
  have l15 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 5 * Real.exp (-3 * u) :=
    fun u hu => besselIK_exp_abs_le_large 0 3 hu
  have l24 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4|
      ≤ 27 / 8 * (Real.exp 1 * besselK0 1) ^ 4 * Real.exp (-3 * u) :=
    fun u hu => besselIK_exp_abs_le_large 1 1 hu
  have l33 : ∀ u : ℝ, 0 < u → |besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3| ≤ Real.exp 1 * besselK0 1 * Real.exp (-3 * u) :=
    fun u hu => besselIK23_exp_abs_le_large hu
  obtain ⟨C15, hC15, k15⟩ := exists_besselIK_exp_le 0 5 hB15 l15 hδ hδ3
  obtain ⟨C24, hC24, k24⟩ := exists_besselIK_exp_le 1 4 hB24 l24 hδ hδ3
  obtain ⟨C33, hC33, k33⟩ := exists_besselIK_exp_le 2 3 hκ l33 hδ hδ3
  have hc : (0 : ℝ) ≤ 2 / π := (div_pos two_pos Real.pi_pos).le
  have hc15 : (0 : ℝ) ≤ 3 / 8 * (2 / π) ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hc 5)
  have hc24 : (0 : ℝ) ≤ 15 / 8 * (2 / π) ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hc 4)
  have hc33 : (0 : ℝ) ≤ 5 / 2 * (2 / π) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc 3)
  refine ⟨3 / 8 * (2 / π) ^ 5 * C15 + 15 / 8 * (2 / π) ^ 4 * C24 + 5 / 2 * (2 / π) ^ 3 * C33,
    add_nonneg (add_nonneg (mul_nonneg hc15 hC15) (mul_nonneg hc24 hC24))
      (mul_nonneg hc33 hC33), fun u => ?_⟩
  have e1 : sidePhi (Real.exp u)
      = 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3) := by
    show 3 / 8 * (2 / π * besselK0 (Real.exp u)) ^ 5
        + 15 / 8 * besselI0 (Real.exp u) * (2 / π * besselK0 (Real.exp u)) ^ 4
        + 5 / 2 * besselI0 (Real.exp u) ^ 2 * (2 / π * besselK0 (Real.exp u)) ^ 3
      = 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
    ring
  have e2 : 3 / 8 * (2 / π) ^ 5 * (C15 * Real.exp (-δ * u))
        + 15 / 8 * (2 / π) ^ 4 * (C24 * Real.exp (-δ * u))
        + 5 / 2 * (2 / π) ^ 3 * (C33 * Real.exp (-δ * u))
      = (3 / 8 * (2 / π) ^ 5 * C15 + 15 / 8 * (2 / π) ^ 4 * C24 + 5 / 2 * (2 / π) ^ 3 * C33)
        * Real.exp (-δ * u) := by ring
  have h : 3 / 8 * (2 / π) ^ 5 * (besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ 5)
        + 15 / 8 * (2 / π) ^ 4 * (besselI0 (Real.exp u) ^ 1 * besselK0 (Real.exp u) ^ 4)
        + 5 / 2 * (2 / π) ^ 3 * (besselI0 (Real.exp u) ^ 2 * besselK0 (Real.exp u) ^ 3)
      ≤ 3 / 8 * (2 / π) ^ 5 * (C15 * Real.exp (-δ * u))
        + 15 / 8 * (2 / π) ^ 4 * (C24 * Real.exp (-δ * u))
        + 5 / 2 * (2 / π) ^ 3 * (C33 * Real.exp (-δ * u)) :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left (k15 u) hc15)
      (mul_le_mul_of_nonneg_left (k24 u) hc24)) (mul_le_mul_of_nonneg_left (k33 u) hc33)
  exact le_trans (le_of_eq e1) (le_trans h (le_of_eq e2))

/-- **On the sides: `sidePhi(e^U sin y) ≤ C e^{-δU} y^{-δ}` for `0 < y ≤ π/2`.** -/
theorem sidePhi_side_le {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U y : ℝ, 0 < y → y ≤ π / 2 →
      sidePhi (Real.exp U * Real.sin y) ≤ C * Real.exp (-δ * U) * y ^ (-δ) := by
  obtain ⟨C, hC, h⟩ := sidePhi_exp_le hδ hδ3
  refine ⟨C * Real.exp (-δ * Real.log (2 / π)), mul_nonneg hC (Real.exp_pos _).le,
    fun U y hy0 hy1 => ?_⟩
  have h2pi : (0 : ℝ) < 2 / π := div_pos two_pos Real.pi_pos
  have hsin : 2 / π * y ≤ Real.sin y := Real.mul_le_sin hy0.le hy1
  have hlow : 0 < 2 / π * y := mul_pos h2pi hy0
  have hs0 : 0 < Real.sin y := lt_of_lt_of_le hlow hsin
  have h1 := h (U + Real.log (Real.sin y))
  have e1 : Real.exp (U + Real.log (Real.sin y)) = Real.exp U * Real.sin y := by
    rw [Real.exp_add, Real.exp_log hs0]
  rw [e1] at h1
  have hlog : Real.log (2 / π) + Real.log y ≤ Real.log (Real.sin y) := by
    have h2 := Real.log_le_log hlow hsin
    rw [Real.log_mul h2pi.ne' hy0.ne'] at h2
    exact h2
  have hexp : Real.exp (-δ * (U + Real.log (Real.sin y)))
      ≤ Real.exp (-δ * U + (-δ * Real.log (2 / π) + -δ * Real.log y)) := by
    apply Real.exp_le_exp.mpr
    have h3 := mul_le_mul_of_nonneg_left hlog hδ.le
    linarith
  have e2 : Real.exp (-δ * U + (-δ * Real.log (2 / π) + -δ * Real.log y))
      = Real.exp (-δ * U)
        * (Real.exp (-δ * Real.log (2 / π)) * Real.exp (-δ * Real.log y)) := by
    rw [Real.exp_add, Real.exp_add]
  have e3 : y ^ (-δ) = Real.exp (-δ * Real.log y) := by
    rw [Real.rpow_def_of_pos hy0, mul_comm (Real.log y) (-δ)]
  have h4 := mul_le_mul_of_nonneg_left hexp hC
  rw [e2] at h4
  have e4 : C * (Real.exp (-δ * U)
        * (Real.exp (-δ * Real.log (2 / π)) * Real.exp (-δ * Real.log y)))
      = C * Real.exp (-δ * Real.log (2 / π)) * Real.exp (-δ * U) * y ^ (-δ) := by
    rw [e3]
    ring
  rw [e4] at h4
  exact le_trans h1 h4

end Tower.RV5
