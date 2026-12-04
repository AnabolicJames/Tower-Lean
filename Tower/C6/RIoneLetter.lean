import Mathlib
import Tower.C6.SoftDual

/-!
# Wave C6-L112: the length-one regularised integral of an odd letter

The fL side of the anchor, step 4.  For odd `k ≥ 3`, even `m = k - 1` and `0 < x < 1`:
**`RI1_lO`**: `RI₁(lO k x) = (1/2 - x) B_m / m`.

Proof.  With `V(y) = ∫_{1/2}^x lE m ξ y dξ`, the heat equation `∂_y lE m ξ = 2 dC m ξ = 2 ∂_ξ ls k ξ` and `ls k (1/2) = 0` give
`V' = -lO k x = (rp (lO k x))'`; both sides tend to their constants at `∞`, so `rp (lO k x) = V - (x - 1/2) B_m/m`
(**`rp_lO_eq`**).  Each `lE m ξ` is a single power at `0` up to `y^{-m} e^{-πμ/y}` uniformly for `ξ` between `1/2` and `x`
(`μ = min x (1-x)`), so `V` has no constant term at `0` and the constant term of `rp (lO k x)` is `-(x - 1/2) B_m/m`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem mnS_anti (a b : ℕ) {y y' : ℝ} (hy : 0 < y) (h : y ≤ y') : mnS a b y' ≤ mnS a b y := by
  have hs1 := summable_mn a b (lt_of_lt_of_le hy h)
  have hs2 := summable_mn a b hy
  unfold mnS
  refine hs1.tsum_le_tsum (fun p => ?_) hs2
  have h1 : ew y' p ≤ ew y p := by
    unfold ew
    apply Real.exp_le_exp.mpr
    have : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

theorem continuous_dC (k : ℕ) {y : ℝ} (hy : 0 < y) : Continuous (fun x => dC k x y) := by
  unfold dC
  refine continuous_tsum (fun p => by fun_prop) ((summable_mn 1 k hy).mul_left (2 * π)) (fun p x => ?_)
  have hA : 0 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by have := Real.pi_pos; positivity : (0 : ℝ) ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k)),
    abs_of_nonneg (ew_pos y p).le, pow_one]
  have hc := abs_cos_le_one (2 * π * ((p.1 : ℝ) + 1) * x)
  have hB : 0 ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) := by have := Real.pi_pos; positivity
  calc 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * |Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)| * ew y p
      ≤ 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * 1 * ew y p := by
        gcongr
        exact (ew_pos y p).le
    _ = 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k * ew y p) := by ring

theorem continuous_lE_x (m : ℕ) (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) : Continuous (fun ξ => lE m ξ y) := by
  have h : ∀ ξ, HasDerivAt (fun x => lc (m - 1 + 1) x y) (dS (m - 1) ξ y) ξ := fun ξ => hasDerivAt_lc_x (m - 1) hy ξ
  have e : m - 1 + 1 = m := by omega
  rw [e] at h
  have hc : Continuous (fun ξ => lc m ξ y) := continuous_iff_continuousAt.mpr (fun ξ => (h ξ).continuousAt)
  unfold lE
  fun_prop

/-- The tower is bounded uniformly in its shift on `[μ, 1]`. -/
theorem hT_half_le {m : ℕ} (hm : 1 ≤ m) {μ ξ : ℝ} (hμ : 0 < μ) (hμξ : μ ≤ ξ) (hξ1 : ξ ≤ 1) :
    hT m ξ (1 / 2) ≤ μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2) := by
  have hs1 := summable_hT_term m (x := ξ) (by linarith) hξ1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hs2 := (summable_hT_term m (x := μ) hμ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mul_left
    (μ ^ (1 - (m : ℤ)))
  unfold hT
  rw [← tsum_mul_left]
  refine hs1.tsum_le_tsum (fun p => ?_) hs2
  have hn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hpow : ((p.2 : ℝ) + ξ) ^ (m - 1) ≤ μ ^ (1 - (m : ℤ)) * ((p.2 : ℝ) + μ) ^ (m - 1) := by
    have h1 : (p.2 : ℝ) + ξ ≤ ((p.2 : ℝ) + μ) / μ := by
      rw [le_div_iff₀ hμ]
      nlinarith
    have h2 : ((p.2 : ℝ) + ξ) ^ (m - 1) ≤ (((p.2 : ℝ) + μ) / μ) ^ (m - 1) :=
      pow_le_pow_left₀ (by linarith) h1 _
    have h3 : (((p.2 : ℝ) + μ) / μ) ^ (m - 1) = μ ^ (1 - (m : ℤ)) * ((p.2 : ℝ) + μ) ^ (m - 1) := by
      have e : (1 - (m : ℤ)) = -((m - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hm]; ring
      rw [e, zpow_neg, zpow_natCast, div_pow, div_eq_inv_mul]
    rw [← h3]
    exact h2
  have hexp : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + ξ) * (1 / 2)))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + μ) * (1 / 2))) := by
    apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    have h1 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * (ξ - μ) * (1 / 2) := by
      have : 0 ≤ ξ - μ := by linarith
      positivity
    nlinarith
  calc ((p.2 : ℝ) + ξ) ^ (m - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + ξ) * (1 / 2)))
      ≤ (μ ^ (1 - (m : ℤ)) * ((p.2 : ℝ) + μ) ^ (m - 1))
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + μ) * (1 / 2))) :=
        mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
    _ = μ ^ (1 - (m : ℤ)) * (((p.2 : ℝ) + μ) ^ (m - 1)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + μ) * (1 / 2)))) := by ring

/-- The remainder of `lE m ξ` at `0`, uniformly for `ξ ∈ [μ, 1 - μ]`. -/
theorem lE_rem_le {m : ℕ} (hm : 2 ≤ m) (he : Even m) {μ ξ : ℝ} (hμ : 0 < μ) (hμξ : μ ≤ ξ) (hξμ : ξ ≤ 1 - μ)
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    |lE m ξ y - (-1) ^ (m / 2) * (bernoulliFun m ξ / m) * y⁻¹ ^ m|
      ≤ 2 * μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2) * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹))) := by
  have hξ0 : 0 < ξ := by linarith
  have hξ1 : ξ < 1 := by linarith
  have hs := sigma_map_even_two_le hm he hξ0 hξ1 hy
  have key : lE m ξ y - (-1) ^ (m / 2) * (bernoulliFun m ξ / m) * y⁻¹ ^ m
      = -((-1) ^ (m / 2) * y⁻¹ ^ m * (hT m ξ (1 / y) + hT m (1 - ξ) (1 / y))) := by
    unfold lE
    rw [hs, div_eq_mul_inv ((-1 : ℝ) ^ (m / 2)) (y ^ m), ← inv_pow]
    ring
  have hs1 : |((-1 : ℝ) ^ (m / 2))| = 1 := by simp
  have hU : 0 ≤ y⁻¹ ^ m := pow_nonneg (inv_pos.mpr hy).le m
  have hT0 : 0 ≤ hT m ξ (1 / y) + hT m (1 - ξ) (1 / y) :=
    add_nonneg (hT_nonneg m hξ0 _) (hT_nonneg m (by linarith) _)
  have hrem := tower_rem_le (k := m) hξ0 hξ1 hy hy1
  have hmin : μ ≤ min ξ (1 - ξ) := le_min hμξ (by linarith)
  have hexp : Real.exp (-(π * min ξ (1 - ξ) * y⁻¹)) ≤ Real.exp (-(π * μ * y⁻¹)) := by
    apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    have hy' : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
    have : π * μ * y⁻¹ ≤ π * min ξ (1 - ξ) * y⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ hy'
      exact mul_le_mul_of_nonneg_left hmin Real.pi_pos.le
    linarith
  have hb1 := hT_half_le (m := m) (by omega) hμ hμξ hξ1.le
  have hb2 := hT_half_le (m := m) (by omega) hμ (show μ ≤ 1 - ξ by linarith) (by linarith : 1 - ξ ≤ 1)
  have hC : hT m ξ (1 / 2) + hT m (1 - ξ) (1 / 2) ≤ 2 * μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2) := by linarith
  have hC0 : 0 ≤ hT m ξ (1 / 2) + hT m (1 - ξ) (1 / 2) :=
    add_nonneg (hT_nonneg m hξ0 _) (hT_nonneg m (by linarith) _)
  rw [key, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU, abs_of_nonneg hT0]
  calc y⁻¹ ^ m * (hT m ξ (1 / y) + hT m (1 - ξ) (1 / y))
      ≤ y⁻¹ ^ m * ((hT m ξ (1 / 2) + hT m (1 - ξ) (1 / 2)) * Real.exp (-(π * min ξ (1 - ξ) * y⁻¹))) :=
        mul_le_mul_of_nonneg_left hrem hU
    _ ≤ y⁻¹ ^ m * ((2 * μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2)) * Real.exp (-(π * μ * y⁻¹))) := by
        apply mul_le_mul_of_nonneg_left _ hU
        exact mul_le_mul hC hexp (Real.exp_pos _).le (by linarith)
    _ = 2 * μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2) * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹))) := by ring

/-- The `ξ`-integral of the even letters. -/
noncomputable def Vlo (m : ℕ) (x y : ℝ) : ℝ := ∫ ξ in (1 / 2 : ℝ)..x, lE m ξ y

theorem hasDerivAt_Vlo {k : ℕ} (hk : 3 ≤ k) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Vlo (k - 1) x y) (-lO k x y) y := by
  set m := k - 1 with hmdef
  have hm1 : m - 1 + 1 = m := by omega
  have hmk : m + 1 = k := by omega
  have hy2 : 0 < y / 2 := by linarith
  -- derivative of the integrand
  have hd : ∀ (ξ y' : ℝ), 0 < y' → HasDerivAt (fun y => lE m ξ y) (2 * dC m ξ y') y' := by
    intro ξ y' hy'
    have h := hasDerivAt_lc_y (m - 1) ξ hy'
    rw [hm1] at h
    unfold lE
    convert (h.const_mul (-2)).const_add ((bernoulli m : ℝ) / m) using 1
    · funext t
      ring
    · ring
  have hbound : ∀ (ξ y' : ℝ), y / 2 < y' → ‖2 * dC m ξ y'‖ ≤ 2 * (2 * π * mnS 1 m (y / 2)) := by
    intro ξ y' hy'
    have h1 := abs_dC_le m ξ (show 0 < y' by linarith)
    have h2 := mnS_anti 1 m hy2 hy'.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.pi_pos
    nlinarith
  have hint : IntervalIntegrable (fun ξ => lE m ξ y) volume (1 / 2) x :=
    (continuous_lE_x m (by omega) hy).intervalIntegrable _ _
  have hs : Ioi (y / 2) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun y ξ => lE m ξ y) (F' := fun y ξ => 2 * dC m ξ y) (x₀ := y) (a := 1 / 2) (b := x)
    (bound := fun _ => 2 * (2 * π * mnS 1 m (y / 2))) hs
    ((eventually_gt_nhds hy).mono (fun y' hy' => (continuous_lE_x m (by omega) hy').aestronglyMeasurable))
    hint
    (continuous_const.mul (continuous_dC m hy)).aestronglyMeasurable
    (ae_of_all _ (fun ξ _ y' hy' => hbound ξ y' (mem_Ioi.mp hy')))
    intervalIntegrable_const
    (ae_of_all _ (fun ξ _ y' hy' => hd ξ y' (by have := mem_Ioi.mp hy'; linarith)))
  have hD : HasDerivAt (fun y' => Vlo m x y') (∫ ξ in (1 / 2 : ℝ)..x, 2 * dC m ξ y) y := hres.2
  have hval : ∫ ξ in (1 / 2 : ℝ)..x, 2 * dC m ξ y = -lO k x y := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ξ => ls (m + 1) ξ y)
      (f' := fun ξ => dC m ξ y) (a := 1 / 2) (b := x) (fun ξ _ => hasDerivAt_ls_x m hy ξ)
      ((continuous_dC m hy).intervalIntegrable _ _)
    rw [hftc, hmk, ls_half]
    unfold lO
    ring
  rw [hval] at hD
  exact hD

theorem continuous_bernoulliFun' (m : ℕ) : Continuous (bernoulliFun m) := by
  unfold bernoulliFun
  exact Polynomial.continuous _

/-- **`rp (lO k x) = V - (x - 1/2) B_m/m`**. -/
theorem rp_lO_eq {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    rp (lO k x) y = Vlo (k - 1) x y - (x - 1 / 2) * ((bernoulli (k - 1) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  set m := k - 1 with hmdef
  have hf := isPP_lO hk ho hx0 hx1
  set L : ℝ := (x - 1 / 2) * ((bernoulli m : ℝ) / (m : ℝ)) with hL
  let D : ℝ → ℝ := fun t => rp (lO k x) t - Vlo m x t
  have hDd : ∀ t, 0 < t → HasDerivAt D 0 t := by
    intro t ht
    have h1 := hasDerivAt_rp hf.continuousOn ht
    have h2 := hasDerivAt_Vlo hk x ht
    have h3 := h1.sub h2
    simp only [sub_self] at h3
    exact h3
  have hconst : ∀ Y, 0 < Y → D Y = D y := by
    intro Y hY
    have hsub : ∀ t ∈ uIcc y Y, 0 < t := by
      intro t ht
      rcases le_total y Y with h | h
      · rw [uIcc_of_le h] at ht
        exact lt_of_lt_of_le hy ht.1
      · rw [uIcc_of_ge h] at ht
        exact lt_of_lt_of_le hY ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := D) (f' := fun _ => (0 : ℝ)) (a := y) (b := Y)
      (fun t ht => hDd t (hsub t ht)) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h
    linarith
  -- the limit at infinity
  have hA0 : (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have hA1 : (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have hrp := hf.isPP_rp hA0 hA1
  obtain ⟨-, K, κ, hK, hκ, -, hinf⟩ := hrp
  have hB : ∀ Y : ℝ, (-intB (Polynomial.C (0 : ℝ))).eval Y = 0 := by
    intro Y
    rw [intB_C]
    simp
  have hlim1 : Tendsto (fun Y => rp (lO k x) Y) atTop (𝓝 0) := by
    have hb : Tendsto (fun Y => K * Real.exp (-(κ * Y))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => -(κ * Y)) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ)).congr (fun Y => rfl)
      have h2 := ((Real.tendsto_exp_atBot.comp h1).congr (fun Y => rfl) :
        Tendsto (fun Y : ℝ => Real.exp (-(κ * Y))) atTop (𝓝 0)).const_mul K
      rw [mul_zero] at h2
      exact h2
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1] with Y hY
    have h := hinf Y hY
    rw [hB, sub_zero] at h
    exact h
  have hlim2 : Tendsto (fun Y => Vlo m x Y) atTop (𝓝 L) := by
    have hb : Tendsto (fun Y => |x - 1 / 2| * (2 * lcA m * Real.exp (-(π * Y)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => -(π * Y)) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)).congr (fun Y => rfl)
      have h2 := ((Real.tendsto_exp_atBot.comp h1).congr (fun Y => rfl) :
        Tendsto (fun Y : ℝ => Real.exp (-(π * Y))) atTop (𝓝 0)).const_mul (|x - 1 / 2| * (2 * lcA m))
      rw [mul_zero] at h2
      refine h2.congr (fun Y => ?_)
      ring
    have hsq : Tendsto (fun Y => L - Vlo m x Y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_ge_atTop 1] with Y hY
      have hY0 : 0 < Y := by linarith
      have e : L - Vlo m x Y = ∫ ξ in (1 / 2 : ℝ)..x, 2 * lc m ξ Y := by
        have hi1 : IntervalIntegrable (fun ξ => lE m ξ Y) volume (1 / 2) x :=
          (continuous_lE_x m (by omega) hY0).intervalIntegrable _ _
        unfold Vlo
        rw [hL]
        have hc : ∫ ξ in (1 / 2 : ℝ)..x, ((bernoulli m : ℝ) / (m : ℝ)) = (x - 1 / 2) * ((bernoulli m : ℝ) / (m : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc, ← intervalIntegral.integral_sub intervalIntegrable_const hi1]
        refine intervalIntegral.integral_congr (fun ξ _ => ?_)
        show (bernoulli m : ℝ) / (m : ℝ) - lE m ξ Y = 2 * lc m ξ Y
        unfold lE
        ring
      rw [Real.norm_eq_abs, e]
      have hb2 : ∀ ξ ∈ Set.uIoc (1 / 2 : ℝ) x, ‖2 * lc m ξ Y‖ ≤ 2 * lcA m * Real.exp (-(π * Y)) := by
        intro ξ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_lc_le m ξ hY
        linarith
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb2
      rw [Real.norm_eq_abs] at h
      calc |∫ ξ in (1 / 2 : ℝ)..x, 2 * lc m ξ Y| ≤ 2 * lcA m * Real.exp (-(π * Y)) * |x - 1 / 2| := h
        _ = |x - 1 / 2| * (2 * lcA m * Real.exp (-(π * Y))) := by ring
    have h3 := (tendsto_const_nhds (x := L)).sub hsq
    rw [sub_zero] at h3
    exact h3.congr (fun Y => by ring)
  have hlimD : Tendsto D atTop (𝓝 (0 - L)) := hlim1.sub hlim2
  have hev : ∀ᶠ Y in atTop, D Y = D y := by
    filter_upwards [eventually_gt_atTop 0] with Y hY
    exact hconst Y hY
  have hDy : D y = 0 - L := tendsto_nhds_unique ((tendsto_const_nhds (x := D y)).congr' (hev.mono
    (fun Y h => h.symm))) hlimD
  have : rp (lO k x) y - Vlo m x y = 0 - L := hDy
  linarith

/-- **`RI₁(lO k x) = (1/2 - x) B_{k-1}/(k-1)`.** -/
theorem RI1_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    RI1 (lO k x) = (1 / 2 - x) * ((bernoulli (k - 1) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
  set m := k - 1 with hmdef
  have hm2 : 2 ≤ m := by omega
  have hme : Even m := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j, by omega⟩
  set μ : ℝ := min x (1 - x) with hμdef
  have hμ0 : 0 < μ := lt_min hx0 (by linarith)
  have hμx : μ ≤ x := min_le_left _ _
  have hμx' : μ ≤ 1 - x := min_le_right _ _
  have hμh : μ ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have h1 := lt_of_lt_of_le h hμx
    have h2 := lt_of_lt_of_le h hμx'
    linarith
  set c : ℝ → ℝ := fun ξ => (-1) ^ (m / 2) * (bernoulliFun m ξ / m) with hc
  have hcc : Continuous c := by
    have := continuous_bernoulliFun' m
    rw [hc]
    fun_prop
  set P : ℝ := ∫ ξ in (1 / 2 : ℝ)..x, c ξ with hP
  set K' : ℝ := 2 * μ ^ (1 - (m : ℤ)) * hT m μ (1 / 2) with hK'
  set L : ℝ := (x - 1 / 2) * ((bernoulli m : ℝ) / (m : ℝ)) with hL
  have hCT : HasCTzero (rp (lO k x)) (-L) := by
    refine HasCTzero.of_nhdsGT (p := Polynomial.C P * Polynomial.X ^ m)
      (by rw [Polynomial.coeff_C_mul_X_pow]; exact if_neg (by omega)) ?_
    -- the remainder
    have hbd : ∀ y, 0 < y → y ≤ 1 →
        ‖rp (lO k x) y - -L - (Polynomial.C P * Polynomial.X ^ m).eval y⁻¹‖
          ≤ |x - 1 / 2| * (K' * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹)))) := by
      intro y hy hy1
      have hr := rp_lO_eq hk ho hx0 hx1 hy
      rw [← hmdef] at hr
      have hi1 : IntervalIntegrable (fun ξ => lE m ξ y) volume (1 / 2) x :=
        (continuous_lE_x m (by omega) hy).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun ξ => c ξ * y⁻¹ ^ m) volume (1 / 2) x :=
        (hcc.mul continuous_const).intervalIntegrable _ _
      have e : rp (lO k x) y - -L - (Polynomial.C P * Polynomial.X ^ m).eval y⁻¹
          = ∫ ξ in (1 / 2 : ℝ)..x, (lE m ξ y - c ξ * y⁻¹ ^ m) := by
        rw [hr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        unfold Vlo
        rw [hL, hP]
        ring
      rw [e]
      have hb : ∀ ξ ∈ Set.uIoc (1 / 2 : ℝ) x, ‖lE m ξ y - c ξ * y⁻¹ ^ m‖
          ≤ K' * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹))) := by
        intro ξ hξ
        have hξ' : μ ≤ ξ ∧ ξ ≤ 1 - μ := by
          rcases le_total (1 / 2 : ℝ) x with h | h
          · rw [uIoc_of_le h] at hξ
            exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          · rw [uIoc_of_ge h] at hξ
            exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        rw [Real.norm_eq_abs]
        have := lE_rem_le hm2 hme hμ0 hξ'.1 hξ'.2 hy hy1
        simp only [hc, hK']
        exact this
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
      calc ‖∫ ξ in (1 / 2 : ℝ)..x, (lE m ξ y - c ξ * y⁻¹ ^ m)‖
          ≤ K' * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹))) * |x - 1 / 2| := h
        _ = |x - 1 / 2| * (K' * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹)))) := by ring
    have hpm : 0 < π * μ := mul_pos Real.pi_pos hμ0
    have hK0 : 0 ≤ K' := by
      rw [hK']
      have := hT_nonneg m hμ0 (1 / 2)
      have : 0 < μ ^ (1 - (m : ℤ)) := zpow_pos hμ0 _
      positivity
    have hg : Tendsto (fun y : ℝ => |x - 1 / 2| * (K' * ((2 / (π * μ)) ^ m * m.factorial
        * Real.exp (-(π * μ / 2 * y⁻¹))))) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : 0 < π * μ / 2 := by positivity
      have h1' : Tendsto (fun y : ℝ => -(π * μ / 2 * y⁻¹)) (𝓝[>] 0) atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc2)).congr (fun y => rfl)
      have h1 : Tendsto (fun y : ℝ => Real.exp (-(π * μ / 2 * y⁻¹))) (𝓝[>] 0) (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp h1').congr (fun y => rfl)
      have h2 := (h1.const_mul ((2 / (π * μ)) ^ m * m.factorial)).const_mul K'
      have h3 := h2.const_mul |x - 1 / 2|
      simp only [mul_zero] at h3
      refine h3.congr (fun y => ?_)
      ring
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hy
    have h1 := hbd y hy.1 hy.2
    have h2 := pow_mul_exp_neg_le m hpm (inv_pos.mpr hy.1).le
    have h3 : Real.exp (-(π * μ * y⁻¹)) = Real.exp (-((π * μ) * y⁻¹)) := rfl
    have h4 : y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹))
        ≤ (2 / (π * μ)) ^ m * m.factorial * Real.exp (-(π * μ / 2 * y⁻¹)) := h2
    have h5 : K' * (y⁻¹ ^ m * Real.exp (-(π * μ * y⁻¹)))
        ≤ K' * ((2 / (π * μ)) ^ m * m.factorial * Real.exp (-(π * μ / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left h4 hK0
    have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (x - 1 / 2))
    exact h1.trans h6
  unfold RI1
  rw [CTzero_eq hCT, hL]
  ring

end Tower.C6
