import Mathlib
import Tower.C6.CurveLetter

/-!
# The Gram rung, step 7 (part 7): the weight-one letter

`lO 1 x y = -2 Σ sin(2πmx) e^{-2πmny}` is not a letter: at `y → 0` it behaves like `(x - 1/2)/y + c(x)`.  With
`lO1G x y = y⁻¹ (B₁(x) - twr 0 0 x y⁻¹ + twr 0 0 (1-x) y⁻¹)` (the σ-form without the constant) both `lO 1 x` and `lO1G x`
have `y`-derivative `-2 dS 1 x y` (`hasDerivAt_lO_one`; `hasDerivAt_lO1G`, from `∂_Y (Y twr 0 0 x Y) = twrx 0 1 x Y` and
the `x`-derivative of the σ-map of weight two), so `lO 1 x y = lO1G x y + cone x` (`lO_one_eq`) with a constant `cone x`,
and `y ↦ lO 1 x y - cone x` has pure-power behaviour (`isPP_lO_one`).  The value `cone x = cot(πx)/2` is the next file.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem one_add_mul_exp_neg_le {s : ℝ} (hs : 0 ≤ s) : (1 + s) * Real.exp (-s) ≤ 2 * Real.exp (-(s / 2)) := by
  have h1 := Real.add_one_le_exp (s / 2)
  have hp := Real.exp_pos (-(s / 2))
  have e : Real.exp (-s) = Real.exp (-(s / 2)) * Real.exp (-(s / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (1 + s) * Real.exp (-(s / 2)) ≤ 2 := by
    have h3 : (1 + s) * Real.exp (-(s / 2)) ≤ 2 * Real.exp (s / 2) * Real.exp (-(s / 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    rw [mul_assoc, e2, mul_one] at h3
    exact h3
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem twr_zero_zero (x Y : ℝ) :
    twr 0 0 x Y = ∑' p : ℕ × ℕ, Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))) := by
  unfold twr
  refine tsum_congr (fun p => ?_)
  simp only [pow_zero, one_mul]

theorem twrx_zero_one (x Y : ℝ) :
    twrx 0 1 x Y = ∑' p : ℕ × ℕ, (1 - 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))) := by
  unfold twrx
  refine tsum_congr (fun p => ?_)
  simp only [pow_zero, one_mul, Nat.sub_self, Nat.cast_one, pow_one]

/-- `∂_Y (Y twr 0 0 x Y) = twrx 0 1 x Y`. -/
theorem hasDerivAt_mul_tw00 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Y => Y * twr 0 0 x Y) (twrx 0 1 x Y) Y := by
  have hY4 : 0 < Y / 4 := by linarith
  have hu := (summable_twU 0 0 hx0 hY4).mul_left 2
  have hg : ∀ (p : ℕ × ℕ) (Y' : ℝ), Y' ∈ Set.Ioi (Y / 2) → HasDerivAt
      (fun Y => Y * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
      ((1 - 2 * π * ((p.1 : ℝ) + 1) * Y' * ((p.2 : ℝ) + x))
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y' * ((p.2 : ℝ) + x)))) Y' := by
    intro p Y' _
    have h1 : HasDerivAt (fun Y : ℝ => -(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)))
        (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x))) Y' := by
      have h := (((hasDerivAt_id' Y').const_mul (2 * π * ((p.1 : ℝ) + 1))).mul_const ((p.2 : ℝ) + x)).fun_neg
      rw [mul_one] at h
      exact h
    refine ((hasDerivAt_id' Y').fun_mul h1.exp).congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (Y' : ℝ), Y' ∈ Set.Ioi (Y / 2) →
      ‖(1 - 2 * π * ((p.1 : ℝ) + 1) * Y' * ((p.2 : ℝ) + x))
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y' * ((p.2 : ℝ) + x)))‖
      ≤ 2 * (((p.1 : ℝ) + 1) ^ 0 * (((p.2 : ℝ) + 1) ^ 0
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (Y / 4) * ((p.2 : ℝ) + x))))) := by
    intro p Y' hY'
    have hY'' : Y / 2 < Y' := hY'
    have hY'0 : 0 < Y' := by linarith
    have hc : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by positivity
    obtain ⟨s, hs⟩ : ∃ s, s = 2 * π * ((p.1 : ℝ) + 1) * Y' * ((p.2 : ℝ) + x) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by
      rw [hs]
      positivity
    rw [← hs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |1 - s| ≤ 1 + s := by
      rw [abs_le]
      constructor <;> linarith
    have h2 := one_add_mul_exp_neg_le hs0
    have h3 : Real.exp (-(s / 2)) ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (Y / 4) * ((p.2 : ℝ) + x))) := by
      apply Real.exp_le_exp.mpr
      rw [hs]
      have hh := mul_nonneg hc (sub_nonneg.mpr hY''.le)
      nlinarith [hh]
    calc |1 - s| * Real.exp (-s) ≤ (1 + s) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-(s / 2)) := h2
      _ ≤ 2 * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (Y / 4) * ((p.2 : ℝ) + x))) := by linarith
      _ = 2 * (((p.1 : ℝ) + 1) ^ 0 * (((p.2 : ℝ) + 1) ^ 0
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * (Y / 4) * ((p.2 : ℝ) + x))))) := by
          simp only [pow_zero, one_mul]
  have hmem : Y ∈ Set.Ioi (Y / 2) := by
    show Y / 2 < Y
    linarith
  have hg0 : Summable (fun p : ℕ × ℕ => Y * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)))) :=
    ((summable_tw 0 0 hx0 ⟨le_rfl, hx1⟩ hY).mul_left Y).congr (fun p => by simp only [pow_zero, one_mul])
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hmem hg0 hmem
  have hf : (fun Y => Y * twr 0 0 x Y)
      = fun Y => ∑' p : ℕ × ℕ, Y * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))) := by
    funext Y
    rw [twr_zero_zero, tsum_mul_left]
  rw [hf, twrx_zero_one]
  exact key

/-- The σ-form of the weight-one letter, without its constant. -/
noncomputable def lO1G (x y : ℝ) : ℝ := y⁻¹ * (bernoulliFun 1 x - twr 0 0 x y⁻¹ + twr 0 0 (1 - x) y⁻¹)

theorem hasDerivAt_lO1G {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => lO1G x y) (-2 * dS 1 x y) y := by
  have hY : 0 < y⁻¹ := inv_pos.mpr hy
  have hinv := hasDerivAt_inv hy.ne'
  have h1 : HasDerivAt (fun y : ℝ => y⁻¹ * twr 0 0 x y⁻¹) (twrx 0 1 x y⁻¹ * -(y ^ 2)⁻¹) y :=
    HasDerivAt.comp y (hasDerivAt_mul_tw00 hx0 hx1.le hY) hinv
  have h2 : HasDerivAt (fun y : ℝ => y⁻¹ * twr 0 0 (1 - x) y⁻¹) (twrx 0 1 (1 - x) y⁻¹ * -(y ^ 2)⁻¹) y :=
    HasDerivAt.comp y (hasDerivAt_mul_tw00 (x := 1 - x) (by linarith) (by linarith) hY) hinv
  have h3 : HasDerivAt (fun y : ℝ => bernoulliFun 1 x * y⁻¹) (bernoulliFun 1 x * -(y ^ 2)⁻¹) y :=
    hinv.const_mul (bernoulliFun 1 x)
  have h4 := (h3.fun_sub h1).fun_add h2
  have hd := dsigma_even (k := 2) le_rfl even_two hx0 hx1 hy
  simp only [show (2 - 1 : ℕ) = 1 from rfl, show (2 / 2 : ℕ) = 1 from rfl, pow_one] at hd
  rw [one_div y] at hd
  have hf : (fun y => lO1G x y)
      = fun y : ℝ => bernoulliFun 1 x * y⁻¹ - y⁻¹ * twr 0 0 x y⁻¹ + y⁻¹ * twr 0 0 (1 - x) y⁻¹ := by
    funext y
    unfold lO1G
    ring
  rw [hf]
  refine h4.congr_deriv ?_
  rw [hd]
  ring

theorem hasDerivAt_lO_one (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => lO 1 x y) (-2 * dS 1 x y) y := by
  have h := (hasDerivAt_ls_y 0 x hy).const_mul (-2)
  unfold lO
  exact h

/-- The constant of the weight-one letter (it is `cot(πx)/2`). -/
noncomputable def cone (x : ℝ) : ℝ := lO 1 x 1 - lO1G x 1

/-- **The σ-map of weight one, up to its constant.** -/
theorem lO_one_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    lO 1 x y = lO1G x y + cone x := by
  have hD : ∀ w ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y => lO 1 x y - lO1G x y) 0 w := by
    intro w hw
    have h := (hasDerivAt_lO_one x hw).fun_sub (hasDerivAt_lO1G hx0 hx1 hw)
    rwa [sub_self] at h
  have hconst : ∀ z ∈ Set.Ioi (0 : ℝ),
      (fun y => lO 1 x y - lO1G x y) z = (fun y => lO 1 x y - lO1G x y) 1 :=
    fun z hz => isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD w hw).deriv) hz (by norm_num)
  have h' : lO 1 x y - lO1G x y = lO 1 x 1 - lO1G x 1 := hconst y hy
  unfold cone
  linarith

/-- The weight-one letter minus its constant has pure-power behaviour: `(x - 1/2)/y` at `0`, `-cone x` at `∞`. -/
theorem isPP_lO_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IsPP (fun y => lO 1 x y - cone x) (Polynomial.C (bernoulliFun 1 x) * Polynomial.X ^ 1)
      (Polynomial.C (-cone x)) := by
  have hm : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hm1 : min x (1 - x) ≤ 1 := (min_le_left _ _).trans hx1.le
  have hβ0 : 0 < π * min x (1 - x) := mul_pos Real.pi_pos hm
  have hβπ : π * min x (1 - x) ≤ π := by
    have := mul_le_mul_of_nonneg_left hm1 Real.pi_pos.le
    linarith
  have hmem : x ∈ Icc (min x (1 - x)) 1 := ⟨min_le_left _ _, hx1.le⟩
  have hmem' : 1 - x ∈ Icc (min x (1 - x)) 1 := ⟨min_le_right _ _, by linarith⟩
  have hcont : ContinuousOn (fun y => lO 1 x y - cone x) (Ioi 0) :=
    (continuousOn_lO le_rfl x).sub continuousOn_const
  refine isPP_of_bounds (c := 2 * twU 0 0 (min x (1 - x)) (1 / 2)) (d := 2 * lcA 1) hcont
    (mul_nonneg zero_le_two (twU_nonneg 0 0 _ _)) (mul_nonneg zero_le_two (lcA_nonneg 1)) hβ0 hβπ
    (fun y hy hy1 => ?_) (fun y hy => ?_)
  · have hY : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have hY0 : 0 < y⁻¹ := inv_pos.mpr hy
    have he := lO_one_eq hx0 hx1 hy
    have key : lO 1 x y - cone x - bernoulliFun 1 x * y⁻¹ ^ 1
        = y⁻¹ ^ 1 * (-twr 0 0 x y⁻¹ + twr 0 0 (1 - x) y⁻¹) := by
      rw [he]
      unfold lO1G
      ring
    have b1 := (abs_tw_le 0 0 hm hmem hY0).trans (twU_le 0 0 hm hY)
    have b2 := (abs_tw_le 0 0 hm hmem' hY0).trans (twU_le 0 0 hm hY)
    have tri := abs_add_le (-twr 0 0 x y⁻¹) (twr 0 0 (1 - x) y⁻¹)
    rw [abs_neg] at tri
    have hU : 0 ≤ y⁻¹ ^ 1 := pow_nonneg hY0.le 1
    show |lO 1 x y - cone x - bernoulliFun 1 x * y⁻¹ ^ 1|
      ≤ 2 * twU 0 0 (min x (1 - x)) (1 / 2) * (y⁻¹ ^ 1 * Real.exp (-(π * min x (1 - x) * y⁻¹)))
    rw [key, abs_mul, abs_of_nonneg hU]
    have h6 : |(-twr 0 0 x y⁻¹ + twr 0 0 (1 - x) y⁻¹)|
        ≤ 2 * twU 0 0 (min x (1 - x)) (1 / 2) * Real.exp (-(π * min x (1 - x) * y⁻¹)) := by
      linarith
    calc y⁻¹ ^ 1 * |(-twr 0 0 x y⁻¹ + twr 0 0 (1 - x) y⁻¹)|
        ≤ y⁻¹ ^ 1 * (2 * twU 0 0 (min x (1 - x)) (1 / 2) * Real.exp (-(π * min x (1 - x) * y⁻¹))) :=
          mul_le_mul_of_nonneg_left h6 hU
      _ = 2 * twU 0 0 (min x (1 - x)) (1 / 2) * (y⁻¹ ^ 1 * Real.exp (-(π * min x (1 - x) * y⁻¹))) := by ring
  · show |lO 1 x y - cone x - -cone x| ≤ 2 * lcA 1 * Real.exp (-(π * y))
    have h := abs_ls_le 1 x hy
    rw [show lO 1 x y - cone x - -cone x = -2 * ls 1 x y by unfold lO; ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num]
    linarith

end Tower.C6
