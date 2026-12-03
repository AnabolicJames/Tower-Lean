import Mathlib
import Tower.C6.T1Tonelli

/-!
# Wave C6-L67: `S2 = rp g + c_g y = -(1/π) SBs` and the σ-form of `R_f`

Step 11, part 4 of the Gram rung (Lemma R′).  For a letter `g = L_l(β)` with `l = b + 2`,
`S2 = rp g + c_g y` is the series `-(1/π) SBs a b β y`, where the parity of `a` is opposite
to the parity of `b` (in Lemma R′, `k + l` is odd).  For `f = L_k(α)`, the remainder
`R_f = f - c_f y^{-k}` is the σ-map tower form.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The terms of `SBs`, written with `ew`. -/
theorem SBs_eq_ew (a b : ℕ) (β y : ℝ) :
    SBs a b β y = ∑' q : ℕ × ℕ, ((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)
      / ((q.1 : ℝ) + 1) * ew y q := rfl

theorem abs_SBs_term_le (a b : ℕ) (β y : ℝ) (q : ℕ × ℕ) :
    |((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q|
      ≤ ((q.1 : ℝ) + 1) ^ 0 * ((q.2 : ℝ) + 1) ^ b * ew y q := by
  have hq1 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg _
  have hm : (1 : ℝ) ≤ (q.1 : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) < (q.1 : ℝ) + 1 := by linarith
  have hn : (0 : ℝ) ≤ ((q.2 : ℝ) + 1) ^ b := by positivity
  have ht := abs_trigK_le (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hm0, abs_of_pos (ew_pos y q), pow_zero, one_mul]
  have h1 : ((q.2 : ℝ) + 1) ^ b * |trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)| / ((q.1 : ℝ) + 1)
      ≤ ((q.2 : ℝ) + 1) ^ b := by
    rw [div_le_iff₀ hm0]
    calc ((q.2 : ℝ) + 1) ^ b * |trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)|
        ≤ ((q.2 : ℝ) + 1) ^ b * 1 := mul_le_mul_of_nonneg_left ht hn
      _ ≤ ((q.2 : ℝ) + 1) ^ b * ((q.1 : ℝ) + 1) := mul_le_mul_of_nonneg_left hm hn
  exact mul_le_mul_of_nonneg_right h1 (ew_pos y q).le

theorem summable_SBs_term (a b : ℕ) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable fun q : ℕ × ℕ =>
      ((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q :=
  Summable.of_norm_bounded (summable_mn 0 b hy) (fun q => by
    rw [Real.norm_eq_abs]
    exact abs_SBs_term_le a b β y q)

/-- The `y`-derivative series of `SBs`, up to the factor `-2π`. -/
noncomputable def SBd (a b : ℕ) (β y : ℝ) : ℝ :=
  ∑' q : ℕ × ℕ, ((q.2 : ℝ) + 1) ^ (b + 1) * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) * ew y q

theorem sbs_alg {N t M e : ℝ} (hM : M ≠ 0) (b : ℕ) :
    N ^ b * t / M * (e * -(2 * π * M * N)) = -(2 * π) * (N ^ (b + 1) * t * e) := by
  have h1 : N ^ b * t / M * (e * -(2 * π * M * N)) = N ^ b * t * (M / M) * (e * -(2 * π * N)) := by ring
  rw [h1, div_self hM]
  ring

/-- **`∂_y SBs = -2π SBd`** for `y > 0`. -/
theorem hasDerivAt_SBs (a b : ℕ) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => SBs a b β y) (-(2 * π) * SBd a b β y) y := by
  have hy2 : 0 < y / 2 := by linarith
  have hu := (summable_mn 0 (b + 1) hy2).mul_left (2 * π)
  have hg : ∀ (q : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) → HasDerivAt
      (fun y => ((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q)
      (-(2 * π) * (((q.2 : ℝ) + 1) ^ (b + 1) * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) * ew y' q)) y' := by
    intro q y' _
    have hm0 : (q.1 : ℝ) + 1 ≠ 0 := by positivity
    have h2 := (hasDerivAt_ew q y').const_mul
      (((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1))
    refine h2.congr_deriv ?_
    exact sbs_alg hm0 b
  have hg' : ∀ (q : ℕ × ℕ) (y' : ℝ), y' ∈ Set.Ioi (y / 2) →
      ‖-(2 * π) * (((q.2 : ℝ) + 1) ^ (b + 1) * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) * ew y' q)‖
        ≤ 2 * π * (((q.1 : ℝ) + 1) ^ 0 * ((q.2 : ℝ) + 1) ^ (b + 1) * ew (y / 2) q) := by
    intro q y' hy'
    have hy'' : y / 2 ≤ y' := le_of_lt hy'
    have hN : (0 : ℝ) ≤ ((q.2 : ℝ) + 1) ^ (b + 1) := by positivity
    have ht := abs_trigK_le (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)
    have h2π : (0 : ℝ) < 2 * π := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos h2π, abs_of_nonneg hN,
      abs_of_pos (ew_pos y' q), pow_zero, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ h2π.le
    calc ((q.2 : ℝ) + 1) ^ (b + 1) * |trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)| * ew y' q
        ≤ ((q.2 : ℝ) + 1) ^ (b + 1) * 1 * ew (y / 2) q :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht hN) (ew_anti hy'' q) (ew_pos y' q).le (by positivity)
      _ = ((q.2 : ℝ) + 1) ^ (b + 1) * ew (y / 2) q := by ring
  have hmem : y ∈ Set.Ioi (y / 2) := by
    show y / 2 < y
    linarith
  have key := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hmem
    (summable_SBs_term a b β hy) hmem
  have hf : (fun y => SBs a b β y) = fun y => ∑' q : ℕ × ℕ,
      ((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q := by
    funext y
    exact SBs_eq_ew a b β y
  rw [hf]
  have hval : ∑' q : ℕ × ℕ, -(2 * π) * (((q.2 : ℝ) + 1) ^ (b + 1)
      * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) * ew y q) = -(2 * π) * SBd a b β y := by
    unfold SBd
    exact tsum_mul_left
  exact key.congr_deriv hval

theorem SBd_of_odd {a : ℕ} (ha : Odd a) (b : ℕ) (β y : ℝ) : SBd a b β y = lc (b + 2) β y := by
  have he : Even (a + 1) := by
    obtain ⟨j, rfl⟩ := ha
    exact ⟨j + 1, by ring⟩
  rw [show b + 2 = b + 1 + 1 from rfl, lc_succ]
  unfold SBd trigK
  simp only [if_pos he]

theorem SBd_of_even {a : ℕ} (ha : Even a) (b : ℕ) (β y : ℝ) : SBd a b β y = ls (b + 2) β y := by
  have hne : ¬ Even (a + 1) := by
    rw [Nat.even_add_one]
    exact not_not.mpr ha
  rw [show b + 2 = b + 1 + 1 from rfl, ls_succ]
  unfold SBd trigK
  simp only [if_neg hne]

/-- `SBs a b β y → 0` as `y → ∞`. -/
theorem tendsto_SBs_atTop (a b : ℕ) (β : ℝ) : Tendsto (fun y => SBs a b β y) atTop (𝓝 0) := by
  have hb := summable_mn 0 b one_pos
  have hlim : ∀ q : ℕ × ℕ, Tendsto (fun y => ((q.2 : ℝ) + 1) ^ b
      * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q) atTop (𝓝 0) := by
    intro q
    have hc : 0 < 2 * π * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) := by positivity
    have he : Tendsto (fun y => ew y q) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).congr (fun y => rfl)
    have h := he.const_mul
      (((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1))
    rw [mul_zero] at h
    exact h
  have hbound : ∀ᶠ y in atTop, ∀ q : ℕ × ℕ,
      ‖((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1) * ew y q‖
        ≤ ((q.1 : ℝ) + 1) ^ 0 * ((q.2 : ℝ) + 1) ^ b * ew 1 q := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    intro q
    rw [Real.norm_eq_abs]
    exact (abs_SBs_term_le a b β y q).trans (mul_le_mul_of_nonneg_left (ew_anti hy q) (by positivity))
  have key := tendsto_tsum_of_dominated_convergence hb hlim hbound
  simp only [tsum_zero] at key
  exact key.congr (fun y => (SBs_eq_ew a b β y).symm)

/-- A linear function has constant term `0` at `∞`. -/
theorem hasCTtop_lin (c : ℝ) : HasCTtop (fun y => c * y) 0 := by
  refine ⟨Polynomial.C c * Polynomial.X ^ 1, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  · refine tendsto_const_nhds.congr (fun y => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring

theorem hasCTtop_SBs (a b : ℕ) (β c : ℝ) :
    HasCTtop (fun y => -(1 / π) * SBs a b β y - c * y) 0 := by
  have h := (HasCTtop.of_tendsto ((tendsto_SBs_atTop a b β).const_mul (-(1 / π)))).sub (hasCTtop_lin c)
  rw [mul_zero, sub_zero] at h
  exact h

theorem pi_alg (L c : ℝ) : -(1 / π) * (-(2 * π) * L) - c * 1 = -(c - 2 * L) := by
  have e : 1 / π * π = 1 := one_div_mul_cancel Real.pi_ne_zero
  linear_combination (2 * L) * e

theorem pi_alg' (L : ℝ) : -(1 / π) * (-(2 * π) * L) - 0 * 1 = -(-2 * L) := by
  have e : 1 / π * π = 1 := one_div_mul_cancel Real.pi_ne_zero
  linear_combination (2 * L) * e

/-- **`S2` for an even letter**: `rp (L_(b+2)(β)) y + B_(b+2)/(b+2) y = -(1/π) SBs a b β y` (`a` odd). -/
theorem rp_lE_SBs {a b : ℕ} (ha : Odd a) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    rp (lE (b + 2) β) y
      = -(1 / π) * SBs a b β y - (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) * y := by
  have hF : ContinuousOn (lE (b + 2) β) (Ioi 0) := by
    show ContinuousOn (fun y => (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) - 2 * lc (b + 2) β y) (Ioi 0)
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc (by omega) β))
  have hΦ : ∀ y, 0 < y → HasDerivAt
      (fun y => -(1 / π) * SBs a b β y - (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) * y)
      (-(lE (b + 2) β y)) y := by
    intro y hy
    have h1 := ((hasDerivAt_SBs a b β hy).const_mul (-(1 / π))).fun_sub
      ((hasDerivAt_id' (x := y)).const_mul ((bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ)))
    refine h1.congr_deriv ?_
    rw [SBd_of_odd ha]
    exact pi_alg (lc (b + 2) β y) ((bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ))
  have h := rp_eq_of_hasDerivAt hF hΦ (hasCTtop_SBs a b β _) hy
  rw [h, sub_zero]

/-- **`S2` for an odd letter**: `rp (L_(b+2)(β)) y = -(1/π) SBs a b β y` (`a` even). -/
theorem rp_lO_SBs {a b : ℕ} (ha : Even a) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    rp (lO (b + 2) β) y = -(1 / π) * SBs a b β y := by
  have hF : ContinuousOn (lO (b + 2) β) (Ioi 0) := by
    show ContinuousOn (fun y => -2 * ls (b + 2) β y) (Ioi 0)
    exact continuousOn_const.mul (continuousOn_ls (by omega) β)
  have hΦ : ∀ y, 0 < y → HasDerivAt (fun y => -(1 / π) * SBs a b β y - 0 * y) (-(lO (b + 2) β y)) y := by
    intro y hy
    have h1 := ((hasDerivAt_SBs a b β hy).const_mul (-(1 / π))).fun_sub
      ((hasDerivAt_id' (x := y)).const_mul (0 : ℝ))
    refine h1.congr_deriv ?_
    rw [SBd_of_even ha]
    exact pi_alg' (ls (b + 2) β y)
  have h := rp_eq_of_hasDerivAt hF hΦ (hasCTtop_SBs a b β 0) hy
  rw [h]
  simp only [zero_mul, sub_zero]

/-- **σ-form of `R_f`, even weight.** -/
theorem RF_lE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {y : ℝ} (hy : 0 < y) :
    lE k α y - (-1) ^ (k / 2) * (bernoulliFun k α / k) * y⁻¹ ^ k
      = -((-1) ^ (k / 2) * (hT k α y⁻¹ / y ^ k + hT k (1 - α) y⁻¹ / y ^ k)) := by
  have h := sigma_map_even_two_le hk he hα0 hα1 hy
  unfold lE
  rw [h]
  simp only [one_div, inv_pow]
  ring

/-- **σ-form of `R_f`, odd weight.** -/
theorem RF_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {y : ℝ} (hy : 0 < y) :
    lO k α y - (-1) ^ ((k - 1) / 2) * (bernoulliFun k α / k) * y⁻¹ ^ k
      = -((-1) ^ ((k - 1) / 2) * (hT k α y⁻¹ / y ^ k - hT k (1 - α) y⁻¹ / y ^ k)) := by
  have h := sigma_map_odd hk ho hα0 hα1 hy
  unfold lO
  rw [h]
  simp only [one_div, inv_pow]
  ring

end Tower.C6
