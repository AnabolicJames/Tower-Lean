import Mathlib
import Tower.C6.GTwoLimit

/-!
# The Gram rung, step G3 for `k = 2`: the σ-map of weight two

The `k = 3` σ-map (`sigma_map_odd`) differentiated in `x` gives `dC₂` in terms of the towers (`deriv_sigma_three`), with
`∂ₓ hT₃ = 2 hT₂ + Y ∂_Y hT₂ = Y⁻¹ ∂_Y (Y² hT₂)` (`hasDerivAt_hT3_x`, `hasDerivAt_sq_mul_hT2`).  With the heat equation
`∂_y lc₂ = -dC₂` the function
`F(y) = 2 lc₂(x,y) + y⁻² hT₂(x,1/y) + y⁻² hT₂(1-x,1/y) - y⁻² B₂(x)/2 - 1/12`
has derivative `0` on `y > 0` (`hasDerivAt_Fk`), and tends to `0 + 1/24 + 1/24 - 0 - 1/12 = 0` as `y → ∞`
(`tendsto_lc_atTop`, `tendsto_sq_mul_hT_two`), so it vanishes (`Fk_eq_zero`):
**`sigma_map_two`**: `B₂/2 - 2 lc₂(x,y) = -y⁻² (B₂(x)/2 - hT₂(x,1/y) - hT₂(1-x,1/y))`, and
**`sigma_map_even_two_le`**: the even σ-map for every even `k ≥ 2`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-! ## A summable majorant for tower terms -/

/-- `Σ (m+1)^a (J+1)^b e^{-2π(m+1)(J+x₀)Y}` converges for `x₀ > 0`, `Y > 0`. -/
theorem summable_tower_bound (a b : ℕ) {x₀ Y : ℝ} (hx : 0 < x₀) (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x₀) * Y)) := by
  have hr1 : 0 < π * x₀ * Y := by positivity
  have hr2 : 0 < π * Y := by positivity
  have hf := summable_pow_exp_succ a hr1
  have hg := (summable_pow_exp_succ b hr2).mul_left (Real.exp (π * Y))
  have hfg := hf.mul_of_nonneg hg
    (fun m => (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ a * Real.exp (-(π * x₀ * Y * ((m : ℝ) + 1)))))
    (fun n => (by positivity : (0 : ℝ)
      ≤ Real.exp (π * Y) * (((n : ℝ) + 1) ^ b * Real.exp (-(π * Y * ((n : ℝ) + 1))))))
  refine hfg.of_nonneg_of_le (fun p => mul_nonneg (by positivity) (Real.exp_pos _).le) (fun p => ?_)
  have hm0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x₀) * Y))
      ≤ Real.exp (-(π * x₀ * Y * ((p.1 : ℝ) + 1))) * (Real.exp (π * Y) * Real.exp (-(π * Y * ((p.2 : ℝ) + 1)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : ((p.1 : ℝ) + 1) * x₀ ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x₀) := by nlinarith
    have h2 : (p.2 : ℝ) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x₀) := by nlinarith
    have hpY : 0 ≤ π * Y := hr2.le
    have h3 := mul_le_mul_of_nonneg_left h1 hpY
    have h4 := mul_le_mul_of_nonneg_left h2 hpY
    nlinarith
  have hA : 0 ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b := by positivity
  calc ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x₀) * Y))
      ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * (Real.exp (-(π * x₀ * Y * ((p.1 : ℝ) + 1)))
          * (Real.exp (π * Y) * Real.exp (-(π * Y * ((p.2 : ℝ) + 1))))) :=
        mul_le_mul_of_nonneg_left hexp hA
    _ = ((p.1 : ℝ) + 1) ^ a * Real.exp (-(π * x₀ * Y * ((p.1 : ℝ) + 1)))
        * (Real.exp (π * Y) * (((p.2 : ℝ) + 1) ^ b * Real.exp (-(π * Y * ((p.2 : ℝ) + 1))))) := by ring

/-! ## Derivatives of the towers -/

/-- `∂_Y hT₂(x, Y)`, termwise. -/
noncomputable def dYT2 (x Y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, -(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (((p.2 : ℝ) + x) ^ (2 - 1)
    * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)))

/-- `∂ₓ hT₃(x, Y) = 2 hT₂(x, Y) + Y ∂_Y hT₂(x, Y)`. -/
noncomputable def dxT3 (x Y : ℝ) : ℝ := 2 * hT 2 x Y + Y * dYT2 x Y

theorem norm_tY2_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y₀ Y : ℝ} (hY₀ : 0 < Y₀) (hY : Y₀ ≤ Y) (p : ℕ × ℕ) :
    ‖-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (((p.2 : ℝ) + x) ^ (2 - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)))‖
      ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y₀))) := by
  have hJ0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJx1 : (p.2 : ℝ) + x ≤ (p.2 : ℝ) + 1 := by linarith
  have hE : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y₀)) := by
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by positivity
    nlinarith
  have hEn : 0 ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)) := (Real.exp_pos _).le
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  have hA : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (((p.2 : ℝ) + x)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))) := by positivity
  rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_nonneg hA]
  have h1 : 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hJx1 (by positivity)
  have h2 : ((p.2 : ℝ) + x) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      ≤ ((p.2 : ℝ) + 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y₀)) :=
    mul_le_mul hJx1 hE hEn (by positivity)
  calc 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (((p.2 : ℝ) + x)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)))
      ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y₀))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y₀))) := by ring

theorem summable_tY2 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    Summable fun p : ℕ × ℕ => -(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (((p.2 : ℝ) + x) ^ (2 - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))) :=
  Summable.of_norm_bounded ((summable_tower_bound 1 2 hx0 hY).mul_left (2 * π))
    (fun p => norm_tY2_le hx0 hx1 hY le_rfl p)

/-- **`∂_Y hT₂(x, Y) = dYT2 x Y`** for `0 < x ≤ 1`, `Y > 0`. -/
theorem hasDerivAt_hT2_Y {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Y => hT 2 x Y) (dYT2 x Y) Y := by
  have hY2 : 0 < Y / 2 := by linarith
  have hu := (summable_tower_bound 1 2 hx0 hY2).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (Y' : ℝ), Y' ∈ Set.Ioi (Y / 2) → HasDerivAt
      (fun Y => ((p.2 : ℝ) + x) ^ (2 - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)))
      (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (((p.2 : ℝ) + x) ^ (2 - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y')))) Y' := by
    intro p Y' _
    have h1 : HasDerivAt (fun Y : ℝ => -(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
        (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x))) Y' := by
      simpa using ((hasDerivAt_id Y').const_mul (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x))).fun_neg
    refine (h1.exp.const_mul (((p.2 : ℝ) + x) ^ (2 - 1))).congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (Y' : ℝ), Y' ∈ Set.Ioi (Y / 2) →
      ‖-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * (((p.2 : ℝ) + x) ^ (2 - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y')))‖
      ≤ 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (Y / 2)))) :=
    fun p Y' hY' => norm_tY2_le hx0 hx1 hY2 (le_of_lt hY') p
  have hmem : Y ∈ Set.Ioi (Y / 2) := by
    show Y / 2 < Y
    linarith
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hmem
    (summable_hT_term 2 hx0 hx1 hY) hmem
  have hf : (fun Y => hT 2 x Y) = fun Y => ∑' p : ℕ × ℕ, ((p.2 : ℝ) + x) ^ (2 - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)) := by
    funext Y
    rfl
  rw [hf]
  unfold dYT2
  exact key

/-- **`∂_Y (Y² hT₂(x, Y)) = Y ∂ₓ hT₃(x, Y)`**. -/
theorem hasDerivAt_sq_mul_hT2 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun Y => Y ^ 2 * hT 2 x Y) (Y * dxT3 x Y) Y := by
  have h := (hasDerivAt_pow 2 Y).fun_mul (hasDerivAt_hT2_Y hx0 hx1 hY)
  refine h.congr_deriv ?_
  unfold dxT3
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  push_cast
  ring

/-- **`∂ₓ hT₃(x, Y) = dxT3 x Y`** for `0 < x < 1`, `Y > 0`. -/
theorem hasDerivAt_hT3_x {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun x => hT 3 x Y) (dxT3 x Y) x := by
  have hx2 : 0 < x / 2 := by linarith
  have hu := (summable_tower_bound 1 2 hx2 hY).mul_left (2 + 2 * π * Y)
  have hg : ∀ (p : ℕ × ℕ) (x' : ℝ), x' ∈ Set.Ioo (x / 2) 1 → HasDerivAt
      (fun x => ((p.2 : ℝ) + x) ^ (3 - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y)))
      (((p.2 : ℝ) + x') ^ (2 - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y))
        * (2 - 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y)) x' := by
    intro p x' _
    have hpow : HasDerivAt (fun x : ℝ => ((p.2 : ℝ) + x) ^ (3 - 1)) (2 * ((p.2 : ℝ) + x')) x' := by
      have h := ((hasDerivAt_id' x').const_add (p.2 : ℝ)).fun_pow (3 - 1)
      convert h using 1
      norm_num
    have hlin : HasDerivAt (fun x : ℝ => -(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
        (-(2 * π * ((p.1 : ℝ) + 1) * Y)) x' := by
      have h := ((((hasDerivAt_id' x').const_add (p.2 : ℝ)).const_mul
        (2 * π * ((p.1 : ℝ) + 1))).mul_const Y).fun_neg
      convert h using 1
      ring
    refine (hpow.fun_mul hlin.exp).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    ring
  have hg' : ∀ (p : ℕ × ℕ) (x' : ℝ), x' ∈ Set.Ioo (x / 2) 1 →
      ‖((p.2 : ℝ) + x') ^ (2 - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y))
        * (2 - 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y)‖
      ≤ (2 + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y))) := by
    intro p x' hx'
    obtain ⟨hxa, hxb⟩ := hx'
    have hx'0 : 0 < x' := by linarith
    have hJ0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have hJx1 : (p.2 : ℝ) + x' ≤ (p.2 : ℝ) + 1 := by linarith
    have h0 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * Y := by positivity
    have hE : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y))
        ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hEn : 0 ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y)) := (Real.exp_pos _).le
    have hE0n : 0 ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y)) := (Real.exp_pos _).le
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    have hA0 : 0 ≤ ((p.2 : ℝ) + x') * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y)) := by
      positivity
    have hc0 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA0]
    have h1 : 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y
        ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y := by nlinarith
    have hb : |2 - 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y|
        ≤ 2 + 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y := by
      rw [abs_le]
      constructor <;> linarith
    have hkey : ((p.2 : ℝ) + 1) * (2 + 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y)
        ≤ (2 + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2) := by
      have h3 : (0 : ℝ) ≤ ((p.2 : ℝ) + 1) * ((p.1 : ℝ) * (p.2 : ℝ) + (p.1 : ℝ) + (p.2 : ℝ)) := by positivity
      nlinarith
    calc ((p.2 : ℝ) + x') * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y))
          * |2 - 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x') * Y|
        ≤ ((p.2 : ℝ) + 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y))
          * (2 + 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y) :=
        mul_le_mul (mul_le_mul hJx1 hE hEn (by positivity)) hb (abs_nonneg _) (by positivity)
      _ = ((p.2 : ℝ) + 1) * (2 + 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y)) := by ring
      _ ≤ (2 + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y)) :=
        mul_le_mul_of_nonneg_right hkey hE0n
      _ = (2 + 2 * π * Y) * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ 2
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x / 2) * Y))) := by ring
  have hmem : x ∈ Set.Ioo (x / 2) 1 := ⟨by linarith, hx1⟩
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hmem
    (summable_hT_term 3 hx0 hx1.le hY) hmem
  have hs1 := summable_hT_term 2 hx0 hx1.le hY
  have hs2 := summable_tY2 hx0 hx1.le hY
  have hsum : ∑' p : ℕ × ℕ, ((p.2 : ℝ) + x) ^ (2 - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y))
      * (2 - 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Y) = dxT3 x Y := by
    have h := ((hs1.hasSum.mul_left 2).add (hs2.hasSum.mul_left Y)).tsum_eq
    unfold dxT3 hT dYT2
    rw [← h]
    refine tsum_congr (fun p => ?_)
    ring
  exact key.congr_deriv hsum

/-! ## The `k = 3` σ-map differentiated in `x` -/

/-- `-2 dC₂(x, y) = -y⁻³ (B₂(x) - ∂ₓhT₃(x, 1/y) - ∂ₓhT₃(1-x, 1/y))` for `0 < x < 1`, `y > 0`. -/
theorem deriv_sigma_three {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    -2 * dC 2 x y = -(y⁻¹ ^ 3) * (bernoulliFun 2 x - dxT3 x y⁻¹ - dxT3 (1 - x) y⁻¹) := by
  have hY : 0 < y⁻¹ := inv_pos.mpr hy
  have h1x0 : 0 < 1 - x := by linarith
  have h1x1 : 1 - x < 1 := by linarith
  have hL : HasDerivAt (fun x' => -2 * ls 3 x' y) (-2 * dC 2 x y) x :=
    (hasDerivAt_ls_x 2 hy x).const_mul (-2)
  have hB : HasDerivAt (bernoulliFun 3) (3 * bernoulliFun 2 x) x := by
    convert hasDerivAt_bernoulliFun 3 x using 1
    all_goals norm_num
  have hA : HasDerivAt (fun x' => hT 3 x' y⁻¹) (dxT3 x y⁻¹) x := hasDerivAt_hT3_x hx0 hx1 hY
  have hC : HasDerivAt (fun x' => hT 3 (1 - x') y⁻¹) (dxT3 (1 - x) y⁻¹ * -1) x :=
    (hasDerivAt_hT3_x h1x0 h1x1 hY).comp x ((hasDerivAt_id' x).const_sub 1)
  have hR : HasDerivAt (fun x' => -(y⁻¹ ^ 3) * (bernoulliFun 3 x' / 3 - hT 3 x' y⁻¹ + hT 3 (1 - x') y⁻¹))
      (-(y⁻¹ ^ 3) * (3 * bernoulliFun 2 x / 3 - dxT3 x y⁻¹ + dxT3 (1 - x) y⁻¹ * -1)) x :=
    (((hB.div_const 3).sub hA).add hC).const_mul _
  have heq : (fun x' => -(y⁻¹ ^ 3) * (bernoulliFun 3 x' / 3 - hT 3 x' y⁻¹ + hT 3 (1 - x') y⁻¹))
      =ᶠ[𝓝 x] fun x' => -2 * ls 3 x' y := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with x' hx'
    rw [sigma_map_odd (k := 3) (by norm_num) ⟨1, by norm_num⟩ hx'.1 hx'.2 hy,
      show ((3 - 1) / 2 : ℕ) = 1 from rfl, pow_one, one_div]
    push_cast
    ring
  have h := (hL.congr_of_eventuallyEq heq).unique hR
  linear_combination h

/-! ## The line letters vanish at the cusp -/

/-- `lc_k(x, y) → 0` as `y → ∞`. -/
theorem tendsto_lc_atTop (k : ℕ) (x : ℝ) : Tendsto (fun y => lc k x y) atTop (𝓝 0) := by
  have hb := summable_mn 0 (k - 1) one_pos
  have hlim : ∀ p : ℕ × ℕ, Tendsto
      (fun y => ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) atTop (𝓝 0) := by
    intro p
    have hc : 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by positivity
    have he : Tendsto (fun y => ew y p) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).congr (fun y => rfl)
    simpa using he.const_mul (((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x))
  have hbound : ∀ᶠ y in atTop, ∀ p : ℕ × ℕ,
      ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
        ≤ ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ (k - 1) * ew 1 p := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    intro p
    rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ew_pos y p).le,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((p.2 : ℝ) + 1) ^ (k - 1))]
    calc ((p.2 : ℝ) + 1) ^ (k - 1) * |Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)| * ew y p
        ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * 1 * ew 1 p :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) (ew_anti hy p)
            (ew_pos y p).le (by positivity)
      _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew 1 p := by ring
  have key := tendsto_tsum_of_dominated_convergence hb hlim hbound
  simp only [tsum_zero] at key
  unfold lc
  exact key

/-! ## The function `F` and the `k = 2` σ-map -/

/-- `F(y) = 2 lc₂(x,y) + y⁻² hT₂(x,1/y) + y⁻² hT₂(1-x,1/y) - y⁻² B₂(x)/2 - 1/12`. -/
noncomputable def Fk (x y : ℝ) : ℝ :=
  2 * lc 2 x y + y⁻¹ ^ 2 * hT 2 x y⁻¹ + y⁻¹ ^ 2 * hT 2 (1 - x) y⁻¹ - y⁻¹ ^ 2 * (bernoulliFun 2 x / 2) - 1 / 12

/-- **`F' = 0`** on `y > 0`. -/
theorem hasDerivAt_Fk {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) : HasDerivAt (Fk x) 0 y := by
  have hyi : 0 < y⁻¹ := inv_pos.mpr hy
  have h1x0 : 0 < 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hinv := hasDerivAt_inv hy.ne'
  have hlc : HasDerivAt (fun y => lc 2 x y) (-dC 2 x y) y := hasDerivAt_lc_y 1 x hy
  have hK1 : HasDerivAt (fun y => y⁻¹ ^ 2 * hT 2 x y⁻¹) (y⁻¹ * dxT3 x y⁻¹ * -(y ^ 2)⁻¹) y :=
    (hasDerivAt_sq_mul_hT2 hx0 hx1.le hyi).comp y hinv
  have hK2 : HasDerivAt (fun y => y⁻¹ ^ 2 * hT 2 (1 - x) y⁻¹) (y⁻¹ * dxT3 (1 - x) y⁻¹ * -(y ^ 2)⁻¹) y :=
    (hasDerivAt_sq_mul_hT2 h1x0 h1x1 hyi).comp y hinv
  have hB := (hinv.fun_pow 2).mul_const (bernoulliFun 2 x / 2)
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hB
  have hall := ((((hlc.const_mul 2).add hK1).add hK2).sub hB).sub
    (hasDerivAt_const (x := y) (c := (1 / 12 : ℝ)))
  have hd := deriv_sigma_three hx0 hx1 hy
  refine hall.congr_deriv ?_
  linear_combination hd

/-- **`F = 0`** on `y > 0`. -/
theorem Fk_eq_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) : Fk x y = 0 := by
  have hconst : ∀ z ∈ Set.Ioi (0 : ℝ), Fk x z = Fk x 1 := fun z hz =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun w hw => (hasDerivAt_Fk hx0 hx1 hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hasDerivAt_Fk hx0 hx1 hw).deriv) hz (by norm_num)
  have h1x0 : 0 < 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hlim : Tendsto (Fk x) atTop
      (𝓝 (2 * 0 + 1 / 24 + 1 / 24 - 0 ^ 2 * (bernoulliFun 2 x / 2) - 1 / 12)) :=
    (((((tendsto_lc_atTop 2 x).const_mul 2).add
      ((tendsto_sq_mul_hT_two hx0 hx1.le).comp tendsto_inv_atTop_nhdsGT_zero)).add
      ((tendsto_sq_mul_hT_two h1x0 h1x1).comp tendsto_inv_atTop_nhdsGT_zero)).sub
      ((tendsto_inv_atTop_zero.pow 2).mul_const (bernoulliFun 2 x / 2))).sub tendsto_const_nhds
  rw [show (2 * 0 + 1 / 24 + 1 / 24 - 0 ^ 2 * (bernoulliFun 2 x / 2) - 1 / 12 : ℝ) = 0 by norm_num] at hlim
  have hev : (fun _ : ℝ => Fk x 1) =ᶠ[atTop] Fk x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (hconst z hz).symm
  have h1 : Fk x 1 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
  exact (hconst y hy).trans h1

/-- **The σ-map for `k = 2`**: `B₂/2 - 2 lc₂(x,y) = (-1)^{2/2} y^{-2} (B₂(x)/2 - hT₂(x,1/y) - hT₂(1-x,1/y))`. -/
theorem sigma_map_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    (bernoulli 2 : ℝ) / (2 : ℕ) - 2 * lc 2 x y
      = (-1) ^ (2 / 2) / y ^ 2 * (bernoulliFun 2 x / (2 : ℕ) - hT 2 x (1 / y) - hT 2 (1 - x) (1 / y)) := by
  have hF := Fk_eq_zero hx0 hx1 hy
  unfold Fk at hF
  rw [bernoulli_two, show (2 / 2 : ℕ) = 1 from rfl, pow_one, one_div]
  push_cast
  linear_combination (-1 : ℝ) * hF

/-- **The even σ-map for every even `k ≥ 2`.** -/
theorem sigma_map_even_two_le {k : ℕ} (hk : 2 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {y : ℝ} (hy : 0 < y) :
    (bernoulli k : ℝ) / k - 2 * lc k x y
      = (-1) ^ (k / 2) / y ^ k * (bernoulliFun k x / k - hT k x (1 / y) - hT k (1 - x) (1 / y)) := by
  rcases Nat.lt_or_ge k 3 with h | h
  · obtain rfl : k = 2 := by omega
    exact sigma_map_two hx0 hx1 hy
  · exact sigma_map_even h he hx0 hx1 hy

end Tower.C6
