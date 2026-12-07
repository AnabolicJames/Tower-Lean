import Mathlib
import Tower.C6.AnchorFL
import Tower.C6.AnchorPsiC0
import Tower.C6.QEll
import Tower.C6.QAsm

/-!
# Conjecture 6: the constant of Theorem B, `f_L(1/6)`, the Gram rung

* **`thmB_C`**: `f_L - Ψ̃_H - Ē = C` on `(0, 1/3)` with `C = c₀(f_L) - c₀(Ψ̃_H) - Ē(1/3)`: the two anchors (`fL_anchor_lim`,
  `psiH_anchor_lim`) have the same singular part `ASing/(8π²)`, and `Ē` is continuous (**`continuous_Ebar`**).
* The values `fS(2, ½) = fS(2, 1) = 0`, `fC(3, 1) = ζ(3)`, `fC(3, ½) = -¾ζ(3)` (even/odd split) and `fC(3, ⅔) = fC(3, ⅓)`
  give **`Ebar_sixth_sub_third`**: `Ē(1/6) - Ē(1/3) = (1608/5) ζ(3)/π³`.
* **`fL_sixth`**: `f_L(1/6) = (27648/(7π²)) Λ₇ - (72/7) ζ(7)/π⁷` (the `ζ(3)` and `ζ(5)` parts cancel), so with Lemma N
  (`lemmaN`) **`rungGram`**: `Q₀₀ = 13824/(7π) Λ₇ - (36/7) ζ(7)/π⁶`, and **`c6_of_R2`**: Conjecture 6 from rung R2.
-/

namespace Tower.C6

open Real Filter Topology Set

theorem continuous_fS_two : Continuous (fS 2) := by
  have hc : ∀ m : ℕ, Continuous (fun x : ℝ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 2) :=
    fun m => by
      first
        | fun_prop
        | exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _
  have hb : ∀ (m : ℕ) (x : ℝ), ‖Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 2‖ ≤ 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  exact continuous_tsum hc (summable_inv_succ_pow (s := 2) le_rfl) hb

theorem continuous_fC_three : Continuous (fC 3) :=
  continuous_iff_continuousAt.2 (fun x => (hasDerivAt_fC_three x).continuousAt)

theorem continuous_Ebar : Continuous Ebar := by
  have h3 : Continuous (fun t : ℝ => 3 * t) := continuous_const.mul continuous_id
  have h2 : Continuous (fun t : ℝ => 2 * t) := continuous_const.mul continuous_id
  have e : Ebar = fun t => 96 / (5 * π ^ 2) * ((6 * t - 3 / 2) * fS 2 (3 * t)) - 6432 / (35 * π ^ 3) * fC 3 (3 * t)
      - 12672 / (35 * π ^ 3) * fC 3 (2 * t) := rfl
  rw [e]
  exact ((continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const).mul
    (continuous_fS_two.comp h3))).sub (continuous_const.mul (continuous_fC_three.comp h3))).sub
    (continuous_const.mul (continuous_fC_three.comp h2))

/-- **The constant of Theorem B.** -/
theorem thmB_C {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    fL t - PsiH t - Ebar t = (-96 * zr 5 / π ^ 5 - 34732 / 45 * zr 7 / π ^ 7)
      - (2816 / 21 * zr 3 / π ^ 3 - 48 * zr 5 / π ^ 5 - 37072 / 45 * zr 7 / π ^ 7) - Ebar (1 / 3) := by
  have hE : Tendsto (fun s : ℝ => Ebar (1 / 3 - s)) (𝓝[>] 0) (𝓝 (Ebar (1 / 3))) := by
    have hc : Continuous (fun s : ℝ => Ebar (1 / 3 - s)) := continuous_Ebar.comp (continuous_const.sub continuous_id)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    first
      | simpa using h
      | (convert h using 3; norm_num)
  have hlim := (fL_anchor_lim.sub psiH_anchor_lim).sub hE
  have hconst : Tendsto (fun s : ℝ => (fL (1 / 3 - s) - ASing s / (8 * π ^ 2)) - (PsiH (1 / 3 - s) - ASing s / (8 * π ^ 2))
      - Ebar (1 / 3 - s)) (𝓝[>] 0) (𝓝 (fL t - PsiH t - Ebar t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
    rw [thmB_const ht0 ht1 (show (0 : ℝ) < 1 / 3 - s by linarith [hs.2]) (show 1 / 3 - s < (1 : ℝ) / 3 by linarith [hs.1])]
    ring
  exact tendsto_nhds_unique hconst hlim

/-! ### The values of `Ē` at `1/6` and `1/3` -/

theorem fS_two_one : fS 2 1 = 0 := by
  unfold fS
  have h : ∀ m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * 1) / ((m : ℝ) + 1) ^ 2 = 0 := by
    intro m
    rw [show 2 * π * ((m : ℝ) + 1) * 1 = ((2 * (m + 1) : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi, zero_div]
  simp only [h, tsum_zero]

theorem fS_two_half : fS 2 (1 / 2) = 0 := by
  unfold fS
  have h : ∀ m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * (1 / 2)) / ((m : ℝ) + 1) ^ 2 = 0 := by
    intro m
    rw [show 2 * π * ((m : ℝ) + 1) * (1 / 2) = ((m + 1 : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi, zero_div]
  simp only [h, tsum_zero]

theorem fC_three_one : fC 3 1 = zr 3 := by
  unfold fC zr
  refine tsum_congr (fun m => ?_)
  rw [show 2 * π * ((m : ℝ) + 1) * 1 = ((m + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring, Real.cos_nat_mul_two_pi]

theorem fC_one_sub (s : ℕ) (x : ℝ) : fC s (1 - x) = fC s x := by
  unfold fC
  refine tsum_congr (fun m => ?_)
  rw [show 2 * π * ((m : ℝ) + 1) * (1 - x) = ((m + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * ((m : ℝ) + 1) * x by push_cast; ring,
    Real.cos_nat_mul_two_pi_sub]

theorem fC_three_half : fC 3 (1 / 2) = -(3 / 4) * zr 3 := by
  have hg : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3) := summable_inv_succ_pow (by norm_num)
  have hi2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    have h' : 2 * a = 2 * b := h
    omega
  have hi21 : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    have h' : 2 * a + 1 = 2 * b + 1 := h
    omega
  have hsplit := tsum_even_add_odd (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3) (hg.comp_injective hi2)
    (hg.comp_injective hi21)
  try beta_reduce at hsplit
  try dsimp only at hsplit
  have hodd : ∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 3 = 1 / 8 * zr 3 := by
    unfold zr
    rw [← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    have h2 : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [h2]
    ring
  have hz : zr 3 = ∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 3 + 1 / 8 * zr 3 := by
    rw [← hodd]
    exact hsplit.symm
  have hf : Summable (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * (1 / 2)) / ((m : ℝ) + 1) ^ 3) :=
    summable_bdd_div_succ_pow (C := 1) (by norm_num) (fun m => Real.abs_cos_le_one _)
  have hfsplit := tsum_even_add_odd (f := fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * (1 / 2)) / ((m : ℝ) + 1) ^ 3)
    (hf.comp_injective hi2) (hf.comp_injective hi21)
  try beta_reduce at hfsplit
  try dsimp only at hfsplit
  have he : ∑' k : ℕ, Real.cos (2 * π * (((2 * k : ℕ) : ℝ) + 1) * (1 / 2)) / (((2 * k : ℕ) : ℝ) + 1) ^ 3
      = -∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 3 := by
    rw [← tsum_neg]
    refine tsum_congr (fun k => ?_)
    rw [show 2 * π * (((2 * k : ℕ) : ℝ) + 1) * (1 / 2) = ((k : ℕ) : ℝ) * (2 * π) + π by push_cast; ring,
      Real.cos_nat_mul_two_pi_add_pi]
    ring
  have ho : ∑' k : ℕ, Real.cos (2 * π * (((2 * k + 1 : ℕ) : ℝ) + 1) * (1 / 2)) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 3
      = ∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 3 := by
    refine tsum_congr (fun k => ?_)
    rw [show 2 * π * (((2 * k + 1 : ℕ) : ℝ) + 1) * (1 / 2) = ((k + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_nat_mul_two_pi]
  unfold fC
  rw [← hfsplit, he, ho, hodd]
  linarith [hz]

/-- **`Ē(1/6) - Ē(1/3) = (1608/5) ζ(3)/π³`.** -/
theorem Ebar_sixth_sub_third : Ebar (1 / 6) - Ebar (1 / 3) = 1608 / 5 * zr 3 / π ^ 3 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold Ebar
  rw [show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (3 : ℝ) * (1 / 3) = 1 by norm_num, show (2 : ℝ) * (1 / 3) = 1 - 1 / 3 by norm_num, fC_one_sub,
    fS_two_half, fS_two_one, fC_three_half, fC_three_one]
  first
    | (field_simp; ring)
    | field_simp

theorem zr_seven_eq : zr 7 = zeta7 := by
  first
    | exact zN_seven
    | (unfold zr; rw [← zN_seven]; rfl)

/-- **`f_L(1/6)`.** -/
theorem fL_sixth : fL (1 / 6) = 27648 / (7 * π ^ 2) * Lambda7 - 72 / 7 * zr 7 / π ^ 7 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hC := thmB_C (t := 1 / 6) (by norm_num) (by norm_num)
  have hE := Ebar_sixth_sub_third
  have hP := psiH_sixth
  linear_combination hC + hE + hP

/-- **The Gram rung.** -/
theorem rungGram : RungGram := by
  unfold RungGram
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [lemmaN, fL_sixth, zr_seven_eq]
  first
    | (field_simp; ring)
    | field_simp

/-- **Conjecture 6 from rung R2.** -/
theorem c6_of_R2 (h2 : RungR2) : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_Gram h2 rungGram

end Tower.C6
