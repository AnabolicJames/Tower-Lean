import Mathlib
import Tower.RV6.Defs
import Tower.RV6.RungA2P
import Tower.RV6.CKZero
import Tower.RV6.GPoly
import Tower.RV6.RotRect
import Tower.RV6.RotSides
import Tower.RV5.Defs
import Tower.RV5.RungA2P
import Tower.RV5.GPoly
import Tower.RV5.RotRect

/-!
# Five steps: the declarations of `Tower/RV6/RotSides.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (cJ0 cexp_add_mul_I_im exp_mul_exp_of_add_eq hK norm_side_integral_le re_add_mul_I
  tendsto_zero_of_norm_le_exp)

/-- For `0 < δ ≤ 3` there is `C` with `‖rotK s (U + iy)‖ ≤ C e^{(s-δ)U} y^{-δ}` for every real `U`
and `0 < y ≤ π/2`. -/
theorem exists_norm_rotK_side_le {δ : ℝ} (hδ0 : 0 < δ) (hδ3 : δ ≤ 3) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U y : ℝ, 0 < y → y ≤ π / 2 →
      ‖rotK s ((U : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp ((s - δ) * U) * y ^ (-δ) := by
  obtain ⟨C, hC, h⟩ := sidePhi_side_le hδ0 hδ3
  refine ⟨C, hC, fun U y hy0 hy1 => ?_⟩
  have hn : ‖Complex.exp ((s : ℂ) * ((U : ℂ) + (y : ℂ) * Complex.I))‖ = Real.exp (s * U) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, re_add_mul_I]
  have h1 := norm_gpoly_cJ0_hK_le (Complex.exp ((U : ℂ) + (y : ℂ) * Complex.I))
  rw [cexp_add_mul_I_im] at h1
  have h2 := h U y hy0 hy1
  have h3 : ‖gpoly (cJ0 (Complex.exp ((U : ℂ) + (y : ℂ) * Complex.I))) (hK (Complex.exp ((U : ℂ) + (y : ℂ) * Complex.I)))‖ * Real.exp (s * U)
      ≤ C * Real.exp (-δ * U) * y ^ (-δ) * Real.exp (s * U) :=
    mul_le_mul_of_nonneg_right (le_trans h1 h2) (Real.exp_pos _).le
  have he : Real.exp (-δ * U) * Real.exp (s * U) = Real.exp ((s - δ) * U) :=
    exp_mul_exp_of_add_eq (by ring)
  have e : C * Real.exp (-δ * U) * y ^ (-δ) * Real.exp (s * U) = C * Real.exp ((s - δ) * U) * y ^ (-δ) := by
    rw [← he]
    ring
  rw [e] at h3
  show ‖gpoly (cJ0 (Complex.exp ((U : ℂ) + (y : ℂ) * Complex.I))) (hK (Complex.exp ((U : ℂ) + (y : ℂ) * Complex.I))) * Complex.exp ((s : ℂ) * ((U : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C * Real.exp ((s - δ) * U) * y ^ (-δ)
  rw [norm_mul, hn]
  exact h3

/-- **`‖sideInt s U‖ ≤ K e^{(s-δ)U}` for every real `U`**, for `0 < δ < 1`. -/
theorem exists_norm_sideInt_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : ℝ) :
    ∃ K : ℝ, ∀ U : ℝ, ‖sideInt s U‖ ≤ K * Real.exp ((s - δ) * U) := by
  have hδ3 : δ ≤ 3 := by linarith
  obtain ⟨C, _, h⟩ := exists_norm_rotK_side_le hδ0 hδ3 s
  have hpi : 0 < π := Real.pi_pos
  have h4 : (0 : ℝ) < π / 4 := by linarith
  have h42 : π / 4 < π / 2 := by linarith
  refine ⟨C * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) + C * (∫ y in (π / 4)..(π / 2), y ^ (-δ)), fun U => ?_⟩
  have p1 : ∀ y : ℝ, 0 < y → y ≤ π / 4 → ‖rotE s ((U : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp ((s - δ) * U) * y ^ (-δ) := by
    intro y hy1 hy2
    rw [rotE_eq_rotK s U hy1 (lt_of_le_of_lt hy2 h42)]
    exact h U y hy1 (le_trans hy2 h42.le)
  have p2 : ∀ y : ℝ, π / 4 < y → y ≤ π / 2 → ‖rotK s ((U : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp ((s - δ) * U) * y ^ (-δ) :=
    fun y hy1 hy2 => h U y (lt_trans h4 hy1) hy2
  have b1 : ‖(∫ y in (0 : ℝ)..(π / 4), rotE s ((U : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C * Real.exp ((s - δ) * U) * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) :=
    norm_side_integral_le (rotE s) C hδ1 s h4.le U p1
  have b2 : ‖(∫ y in (π / 4)..(π / 2), rotK s ((U : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C * Real.exp ((s - δ) * U) * (∫ y in (π / 4)..(π / 2), y ^ (-δ)) :=
    norm_side_integral_le (rotK s) C hδ1 s h42.le U p2
  have b3 : ‖(∫ y in (0 : ℝ)..(π / 4), rotE s ((U : ℂ) + (y : ℂ) * Complex.I)) + (∫ y in (π / 4)..(π / 2), rotK s ((U : ℂ) + (y : ℂ) * Complex.I))‖ ≤ ‖(∫ y in (0 : ℝ)..(π / 4), rotE s ((U : ℂ) + (y : ℂ) * Complex.I))‖ + ‖(∫ y in (π / 4)..(π / 2), rotK s ((U : ℂ) + (y : ℂ) * Complex.I))‖ := norm_add_le _ _
  have e : C * Real.exp ((s - δ) * U) * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) + C * Real.exp ((s - δ) * U) * (∫ y in (π / 4)..(π / 2), y ^ (-δ))
      = (C * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) + C * (∫ y in (π / 4)..(π / 2), y ^ (-δ))) * Real.exp ((s - δ) * U) := by ring
  have h5 : ‖(∫ y in (0 : ℝ)..(π / 4), rotE s ((U : ℂ) + (y : ℂ) * Complex.I)) + (∫ y in (π / 4)..(π / 2), rotK s ((U : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ C * Real.exp ((s - δ) * U) * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) + C * Real.exp ((s - δ) * U) * (∫ y in (π / 4)..(π / 2), y ^ (-δ)) := by
    linarith
  show ‖(∫ y in (0 : ℝ)..(π / 4), rotE s ((U : ℂ) + (y : ℂ) * Complex.I)) + (∫ y in (π / 4)..(π / 2), rotK s ((U : ℂ) + (y : ℂ) * Complex.I))‖ ≤ (C * (∫ y in (0 : ℝ)..(π / 4), y ^ (-δ)) + C * (∫ y in (π / 4)..(π / 2), y ^ (-δ))) * Real.exp ((s - δ) * U)
  exact le_trans h5 (le_of_eq e)

/-- **The right side tends to `0`.** -/
theorem tendsto_sideInt_atTop {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Filter.Tendsto (fun R : ℝ => sideInt s R) Filter.atTop (nhds 0) := by
  have hδ0 : 0 < (1 + s) / 2 := by linarith
  have hδ1 : (1 + s) / 2 < 1 := by linarith
  obtain ⟨K, hKb⟩ := exists_norm_sideInt_le hδ0 hδ1 s
  have hc : 0 < (1 - s) / 2 := by linarith
  have hb : ∀ R : ℝ, ‖sideInt s R‖ ≤ K * Real.exp (-((1 - s) / 2 * R)) := by
    intro R
    have h := hKb R
    have e : (s - (1 + s) / 2) * R = -((1 - s) / 2 * R) := by ring
    rw [e] at h
    exact h
  exact tendsto_zero_of_norm_le_exp hc hb

/-- **The left side tends to `0`.** -/
theorem tendsto_sideInt_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Filter.Tendsto (fun R : ℝ => sideInt s (-R)) Filter.atTop (nhds 0) := by
  have hδ0 : 0 < s / 2 := by linarith
  have hδ1 : s / 2 < 1 := by linarith
  obtain ⟨K, hKb⟩ := exists_norm_sideInt_le hδ0 hδ1 s
  have hb : ∀ R : ℝ, ‖sideInt s (-R)‖ ≤ K * Real.exp (-(s / 2 * R)) := by
    intro R
    have h := hKb (-R)
    have e : (s - s / 2) * -R = -(s / 2 * R) := by ring
    rw [e] at h
    exact h
  exact tendsto_zero_of_norm_le_exp hδ0 hb

end Tower.RV5
