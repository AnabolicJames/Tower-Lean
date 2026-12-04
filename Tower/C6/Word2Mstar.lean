import Mathlib
import Tower.C6.Word2T1

/-!
# Wave C6-L119: word 2, part 3 — the Mellin term `M*(lO₃ · rp lO₅, 0)` split at `y = 1`

The fL side of the anchor, word 2 (design v3, A4).  For the soft pair `F = lO₃(x) · rp lO₅(x)`:

* `A_F = a₃X³(a₅X⁴/4 + c₅)` (`intA(C a X⁵) = C(a/4) X⁴`, **`intA_CX5`**), so
  **`Mstar_w2`**: `M*(F, 0) = ∫₁^∞ F/y + ∫₁^∞ (F(1/Z) - a₃Z³(a₅Z⁴/4 + c₅))/Z dZ + a₃(-a₅/28 - c₅/3)`
  (the definition `MsAB` at `w = 0` and `y = 1/Z` on `(0,1]`, **`integral_Ioc_inv`**);
* **`cz5_eq`**: `c₅ = czero(lO₅ x) = RI₁(lO₅ x) = (1/2 - x) B₄/4`;
* **`tendsto_top_w2`**: `∫₁^∞ F_{1-3s}(y)/y dy → 0` (dominated convergence).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem intA_CX5 (a : ℝ) : intA (Polynomial.C a * Polynomial.X ^ 5) = Polynomial.C (a / 4) * Polynomial.X ^ 4 := by
  ext m
  rcases m with _ | k
  · rw [intA_coeff_zero, Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · rw [intA_coeff_succ, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k = 3
    · subst hk
      rw [if_pos (by omega), if_pos (by omega)]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), zero_div]

theorem polZero_C (c : ℝ) (w : ℤ) : polZero (Polynomial.C c) w = if w = 0 then 0 else c / (w : ℝ) := by
  have h := polZero_CX c 0 w
  rw [pow_zero, mul_one] at h
  rw [h]
  simp

/-- **`∫₀¹ g(y) dy/y = ∫₁^∞ g(1/Z) dZ/Z`**. -/
theorem integral_Ioc_inv (g : ℝ → ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, g y * y⁻¹ = ∫ Z in Ioi (1 : ℝ), g Z⁻¹ * Z⁻¹ := by
  have hderiv : ∀ u ∈ Ioi (1 : ℝ), HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi 1) u :=
    fun u hu => (hasDerivAt_inv (ne_of_gt (lt_trans one_pos hu))).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u⁻¹) (Ioi 1) := fun u _ v _ h => inv_injective h
  have hcv := integral_image_eq_integral_abs_deriv_smul (f' := fun u : ℝ => -(u ^ 2)⁻¹) measurableSet_Ioi
    hderiv hinj (fun y : ℝ => g y * y⁻¹)
  have himg : (fun u : ℝ => u⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (1 : ℝ) < u := hu
      exact ⟨inv_pos.mpr (lt_trans one_pos hu'), inv_lt_one_of_one_lt₀ hu'⟩
    · intro hv
      refine ⟨v⁻¹, (one_lt_inv₀ hv.1).mpr hv.2, ?_⟩
      show v⁻¹⁻¹ = v
      exact inv_inv v
  rw [himg] at hcv
  simp only [smul_eq_mul] at hcv
  rw [integral_Ioc_eq_integral_Ioo, hcv]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := lt_trans one_pos hu
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  show |-(u ^ 2)⁻¹| * (g u⁻¹ * u⁻¹⁻¹) = g u⁻¹ * u⁻¹
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), inv_inv]
  linear_combination (g u⁻¹ * u⁻¹) * hinv

/-- The leading coefficient of `lO₃(x)` at `0`. -/
noncomputable def a3w (x : ℝ) : ℝ := (-1) ^ ((3 - 1) / 2) * (bernoulliFun 3 x / ((3 : ℕ) : ℝ))

/-- The leading coefficient of `lO₅(x)` at `0`. -/
noncomputable def a5w (x : ℝ) : ℝ := (-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 x / ((5 : ℕ) : ℝ))

/-- The constant term of `rp lO₅(x)` at `0`. -/
noncomputable def cz5 (x : ℝ) : ℝ := czero (lO 5 x) (Polynomial.C (a5w x) * Polynomial.X ^ 5) (Polynomial.C 0)

theorem cz5_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : cz5 x = (1 / 2 - x) * ((bernoulli 4 : ℝ) / 4) := by
  have h5 : IsPP (lO 5 x) (Polynomial.C (a5w x) * Polynomial.X ^ 5) (Polynomial.C 0) :=
    isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (a5w x) (k := 5) (by norm_num)
  have hR := RI1_lO (k := 5) (by norm_num) (by decide) hx0 hx1
  have hC : RI1 (lO 5 x) = cz5 x := by
    unfold RI1 cz5
    rw [CTzero_eq (h5.isPP_rp c0 c1).hasCTzero, Polynomial.coeff_add, intA_coeff_zero, Polynomial.coeff_C_zero,
      zero_add]
  rw [← hC, hR]
  norm_num

/-- **`M*(lO₃ · rp lO₅, 0)` split at `y = 1`.** -/
theorem Mstar_w2 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Mstar (fun z => lO 3 x z * rp (lO 5 x) z) 0
      = (∫ y in Ioi 1, lO 3 x y * rp (lO 5 x) y * y⁻¹)
        + (∫ Z in Ioi 1, (lO 3 x Z⁻¹ * rp (lO 5 x) Z⁻¹ - a3w x * Z ^ 3 * (a5w x / 4 * Z ^ 4 + cz5 x)) * Z⁻¹)
        + a3w x * (a5w x / 4 / (-7) + cz5 x / (-3)) := by
  have h5 : IsPP (lO 5 x) (Polynomial.C (a5w x) * Polynomial.X ^ 5) (Polynomial.C 0) :=
    isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1
  have h3 : IsPP (lO 3 x) (Polynomial.C (a3w x) * Polynomial.X ^ 3) (Polynomial.C 0) :=
    isPP_lO (k := 3) (by norm_num) (by decide) hx0 hx1
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (a5w x) (k := 5) (by norm_num)
  have hrh := isPP_rp_C h5 c0 c1
  have hF := h3.mul hrh
  have e : Polynomial.C (0 : ℝ) * (Polynomial.C (-0) * Polynomial.X ^ 1) = 0 := by simp
  rw [e, intA_CX5] at hF
  have hcz : czero (lO 5 x) (Polynomial.C (a5w x) * Polynomial.X ^ 5) (Polynomial.C 0) = cz5 x := rfl
  rw [hcz] at hF
  rw [hF.Mstar_eq]
  unfold MsAB
  beta_reduce
  have hP1 : ∫ y in Ioi 1, (lO 3 x y * rp (lO 5 x) y - Polynomial.eval y (0 : Polynomial ℝ)) * y ^ ((0 : ℤ) - 1)
      = ∫ y in Ioi 1, lO 3 x y * rp (lO 5 x) y * y⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [Polynomial.eval_zero, sub_zero, zero_sub, zpow_neg_one]
  have hP2 : ∫ y in Ioc 0 1, (lO 3 x y * rp (lO 5 x) y
        - Polynomial.eval y⁻¹ (Polynomial.C (a3w x) * Polynomial.X ^ 3
          * (Polynomial.C (a5w x / 4) * Polynomial.X ^ 4 + Polynomial.C (cz5 x)))) * y ^ ((0 : ℤ) - 1)
      = ∫ Z in Ioi 1, (lO 3 x Z⁻¹ * rp (lO 5 x) Z⁻¹ - a3w x * Z ^ 3 * (a5w x / 4 * Z ^ 4 + cz5 x)) * Z⁻¹ := by
    have hg := integral_Ioc_inv (fun y => lO 3 x y * rp (lO 5 x) y - a3w x * y⁻¹ ^ 3 * (a5w x / 4 * y⁻¹ ^ 4 + cz5 x))
    calc _ = ∫ y in Ioc (0 : ℝ) 1, (fun y => lO 3 x y * rp (lO 5 x) y
            - a3w x * y⁻¹ ^ 3 * (a5w x / 4 * y⁻¹ ^ 4 + cz5 x)) y * y⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, zero_sub, zpow_neg_one]
      _ = ∫ Z in Ioi (1 : ℝ), (fun y => lO 3 x y * rp (lO 5 x) y
            - a3w x * y⁻¹ ^ 3 * (a5w x / 4 * y⁻¹ ^ 4 + cz5 x)) Z⁻¹ * Z⁻¹ := hg
      _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
          simp only [inv_inv]
  have hpz : polZero (Polynomial.C (a3w x) * Polynomial.X ^ 3
      * (Polynomial.C (a5w x / 4) * Polynomial.X ^ 4 + Polynomial.C (cz5 x))) 0
      = a3w x * (a5w x / 4 / (-7) + cz5 x / (-3)) := by
    rw [polZero_shift, polZero_add, polZero_CX, polZero_C]
    norm_num
  have hpi : polInf (0 : Polynomial ℝ) 0 = 0 := by simp [polInf]
  rw [hP1, hP2, hpz, hpi]
  ring

/-- **`∫₁^∞ F_{1-3s}(y)/y dy → 0`**. -/
theorem tendsto_top_w2 :
    Tendsto (fun s : ℝ => ∫ y in Ioi 1, lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y * y⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hc : -(4 * π) < 0 := by linarith
  set C := 2 / π * (hT 3 1 1 * Real.exp (2 * π * 1) * (hT 5 1 1 * Real.exp (2 * π * 1))) with hCdef
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 3) := Ioo_mem_nhdsGT (by norm_num)
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun y => lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y * y⁻¹) (volume.restrict (Ioi 1)) := by
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    obtain ⟨A, hF⟩ := isPP_lO_mul_rp (a := 3) (b := 5) (by norm_num) (by decide) (by norm_num) (by decide) hx0 hx1
    have hinv : ContinuousOn (fun y : ℝ => y⁻¹) (Ioi 1) :=
      continuousOn_inv₀.mono (fun y hy => (ne_of_gt (lt_trans one_pos hy) : y ≠ 0))
    exact ((hF.continuousOn.mono (Ioi_subset_Ioi zero_le_one)).mul hinv).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (Ioi 1)),
      ‖lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y * y⁻¹‖ ≤ C * Real.exp (-(4 * π) * y) := by
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy' : (1 : ℝ) < y := hy
    have hy0 : 0 < y := lt_trans one_pos hy'
    have hb := abs_lO_mul_rp_le_exp 3 (b := 5) (by norm_num) (by decide) hx0 hx1 one_pos hy'.le
    have hyi : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy'.le
    have hyi0 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hyi0, hCdef]
    calc |lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y| * y⁻¹
        ≤ |lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y| * 1 :=
          mul_le_mul_of_nonneg_left hyi (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hb
  have hlim : ∀ᵐ y ∂(volume.restrict (Ioi 1)),
      Tendsto (fun s : ℝ => lO 3 (1 - 3 * s) y * rp (lO 5 (1 - 3 * s)) y * y⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    have hy0 : 0 < y := lt_trans one_pos hy
    have h1 : Tendsto (fun s : ℝ => |lO 3 (1 - 3 * s) y| * (hT 5 1 y / π) * y⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have h := (((tendsto_lO_soft 3 (by norm_num) hy0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).abs.mul_const
        (hT 5 1 y / π)).mul_const y⁻¹
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with s hs
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    have hyi0 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy0.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hyi0]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_rp_lO_le (k := 5) (by norm_num) (by decide) hx0 hx1 hy0) (abs_nonneg _)) hyi0
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 1))
    (fun y => C * Real.exp (-(4 * π) * y)) hmeas hbound ((integrableOn_exp_mul_Ioi hc 1).const_mul _) hlim
  rw [integral_zero] at hD
  exact hD

end Tower.C6
