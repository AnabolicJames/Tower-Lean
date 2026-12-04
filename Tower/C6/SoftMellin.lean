import Mathlib
import Tower.C6.SingleSoft

/-!
# Wave C6-L127: Mellin transforms of letters at the soft point (design v4, U4)

With `hzs n x = Σ_J (J + x)^{-n}`: **`Mstar_lO_neg'`**, **`Mstar_lE_neg'`**: for every `r ≥ 1`,
`M*(lO l β, -r) = -(-1)^{(l-1)/2} C (hzs (r+1) β - hzs (r+1) (1-β))` and
`M*(lE l β, -r) = -(-1)^{l/2} C (hzs (r+1) β + hzs (r+1) (1-β))`, `C = (r+l-1)!/(2π)^{r+l} ζ(r+l)` (σ-form and the Mellin
transform of a pair of towers).  At the soft point `β = 1 - ε`: `hzs n ε = ε^{-n} + hzs n (1 + ε)` (**`hzs_shift`**) and
`hzs n` is continuous at `1` with value `ζ(n)` (**`tendsto_hzs_one`**), so `M*(lO l (1-ε), -r) + K ε^{-(r+1)} → 0` and
`M*(lE l (1-ε), -r) - K' ε^{-(r+1)} → 2K' ζ(r+1)` (**`tendsto_Mstar_lO_soft`**, **`tendsto_Mstar_lE_soft`**); at `w = 0`,
`π cot(πε) - 1/ε → 0` (**`tendsto_pi_cot_sub_inv`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The lattice sum `Σ_J (J + x)^{-n}`. -/
noncomputable def hzs (n : ℕ) (x : ℝ) : ℝ := ∑' J : ℕ, ((J : ℝ) + x) ^ (-(n : ℤ))

/-- **`M*` of an odd letter at a negative exponent.** -/
theorem Mstar_lO_neg' {l : ℕ} (hl : 3 ≤ l) (ho : Odd l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {r : ℕ} (hr : 1 ≤ r) :
    Mstar (lO l β) (-(r : ℤ))
      = -((-1) ^ ((l - 1) / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1))
        * (hzs (r + 1) β - hzs (r + 1) (1 - β)) := by
  have hf := isPP_lO hl ho hβ0 hβ1
  rw [Mstar_sigma hf (by omega)]
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lO l β y - (-1) ^ ((l - 1) / 2) * (bernoulliFun l β / l) * y⁻¹ ^ l) * y ^ (-(r : ℤ) - 1)
      = (y ^ 2)⁻¹ * (-((-1) ^ ((l - 1) / 2)) * (y⁻¹ ^ (r + l - 1) * (hT l β y⁻¹ + (-1) * hT l (1 - β) y⁻¹))) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [RF_lO (by omega) ho hβ0 hβ1 hy0]
    have hz : y ^ (-(r : ℤ) - 1) = y⁻¹ ^ (r + 1) := by
      rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hpow : y⁻¹ ^ (r + 1) * (y ^ l)⁻¹ = (y ^ 2)⁻¹ * y⁻¹ ^ (r + l - 1) := by
      rw [← inv_pow, ← inv_pow, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-((-1 : ℝ) ^ ((l - 1) / 2)) * (hT l β y⁻¹ - hT l (1 - β) y⁻¹)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => -((-1) ^ ((l - 1) / 2)) * (Z ^ (r + l - 1) * (hT l β Z + (-1) * hT l (1 - β) Z))),
    integral_const_mul, mellin_hT_pair l r (by omega) hr hβ0 (by linarith) hβ1.le (by linarith) (-1)]
  unfold hzs
  ring

/-- **`M*` of an even letter at a negative exponent.** -/
theorem Mstar_lE_neg' {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {r : ℕ} (hr : 1 ≤ r) :
    Mstar (lE l β) (-(r : ℤ))
      = -((-1) ^ (l / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1))
        * (hzs (r + 1) β + hzs (r + 1) (1 - β)) := by
  have hf := isPP_lE hl he hβ0 hβ1
  rw [Mstar_sigma hf (by omega)]
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lE l β y - (-1) ^ (l / 2) * (bernoulliFun l β / l) * y⁻¹ ^ l) * y ^ (-(r : ℤ) - 1)
      = (y ^ 2)⁻¹ * (-((-1) ^ (l / 2)) * (y⁻¹ ^ (r + l - 1) * (hT l β y⁻¹ + 1 * hT l (1 - β) y⁻¹))) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [RF_lE hl he hβ0 hβ1 hy0]
    have hz : y ^ (-(r : ℤ) - 1) = y⁻¹ ^ (r + 1) := by
      rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hpow : y⁻¹ ^ (r + 1) * (y ^ l)⁻¹ = (y ^ 2)⁻¹ * y⁻¹ ^ (r + l - 1) := by
      rw [← inv_pow, ← inv_pow, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-((-1 : ℝ) ^ (l / 2)) * (hT l β y⁻¹ + hT l (1 - β) y⁻¹)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => -((-1) ^ (l / 2)) * (Z ^ (r + l - 1) * (hT l β Z + 1 * hT l (1 - β) Z))),
    integral_const_mul, mellin_hT_pair l r (by omega) hr hβ0 (by linarith) hβ1.le (by linarith) 1]
  unfold hzs
  ring

/-! ### The lattice sums near the soft point -/

theorem summable_hzs {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    Summable (fun J : ℕ => ((J : ℝ) + x) ^ (-(n : ℤ))) := summable_shift_zpow hx hn

theorem hzs_shift {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) : hzs n x = x ^ (-(n : ℤ)) + hzs n (x + 1) := by
  unfold hzs
  rw [(summable_hzs hn hx).tsum_eq_zero_add]
  congr 1
  · simp
  · refine tsum_congr (fun J => ?_)
    push_cast
    congr 1
    ring

theorem hzs_one {n : ℕ} : hzs n 1 = zr n := by
  unfold hzs zr
  refine tsum_congr (fun J => ?_)
  rw [zpow_neg, zpow_natCast, one_div]

theorem tendsto_hzs_one {n : ℕ} (hn : 2 ≤ n) : Tendsto (hzs n) (𝓝 1) (𝓝 (zr n)) := by
  rw [← hzs_one]
  unfold hzs
  have hb := summable_hzs hn (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_tsum_of_dominated_convergence (bound := fun J : ℕ => ((J : ℝ) + 1 / 2) ^ (-(n : ℤ))) hb
    (fun J => ?_) ?_
  · have hc : ContinuousAt (fun x : ℝ => ((J : ℝ) + x) ^ (-(n : ℤ))) 1 := by
      refine ContinuousAt.zpow₀ (continuousAt_const.add continuousAt_id) _ (Or.inl ?_)
      show (J : ℝ) + 1 ≠ 0
      positivity
    exact hc.tendsto
  · filter_upwards [Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx J
    have hx0 : (0 : ℝ) < (J : ℝ) + 1 / 2 := by positivity
    have hle : (J : ℝ) + 1 / 2 ≤ (J : ℝ) + x := by
      have : (1 / 2 : ℝ) < x := hx
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (zpow_pos (by linarith) _)]
    exact zpow_neg_le_of_le hx0 hle n

/-- `hzs n (1 - ε) + σ hzs n ε - σ ε^{-n} → (1 + σ) ζ(n)`. -/
theorem tendsto_hzs_soft {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    Tendsto (fun ε : ℝ => hzs n (1 - ε) + σ * hzs n ε - σ * ε ^ (-(n : ℤ))) (𝓝[>] 0) (𝓝 ((1 + σ) * zr n)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1)).sub hid
    simpa using h
  have h2 : Tendsto (fun ε : ℝ => ε + 1) (𝓝[>] 0) (𝓝 1) := by
    have h := hid.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1))
    simpa using h
  have h := ((tendsto_hzs_one hn).comp h1).add (((tendsto_hzs_one hn).comp h2).const_mul σ)
  rw [show zr n + σ * zr n = (1 + σ) * zr n by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  show hzs n (1 - ε) + σ * hzs n (ε + 1) = hzs n (1 - ε) + σ * hzs n ε - σ * ε ^ (-(n : ℤ))
  rw [hzs_shift hn hε0]
  ring

/-- **The odd letter at the soft point, negative exponent.** -/
theorem tendsto_Mstar_lO_soft {l : ℕ} (hl : 3 ≤ l) (ho : Odd l) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun ε : ℝ => Mstar (lO l (1 - ε)) (-(r : ℤ))
        - (-1) ^ ((l - 1) / 2) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1))
          * ε ^ (-((r + 1 : ℕ) : ℤ)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_hzs_soft (n := r + 1) (by omega) (-1)).const_mul
    (-((-1 : ℝ) ^ ((l - 1) / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1)))
  rw [show (1 + (-1 : ℝ)) * zr (r + 1) = 0 by ring, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  have hβ0 : 0 < 1 - ε := by linarith [hε.2]
  have hβ1 : 1 - ε < 1 := by linarith [hε.1]
  rw [Mstar_lO_neg' hl ho hβ0 hβ1 hr, show (1 : ℝ) - (1 - ε) = ε by ring]
  ring

/-- **The even letter at the soft point, negative exponent.** -/
theorem tendsto_Mstar_lE_soft {l : ℕ} (hl : 2 ≤ l) (he : Even l) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun ε : ℝ => Mstar (lE l (1 - ε)) (-(r : ℤ))
        + (-1) ^ (l / 2) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1))
          * ε ^ (-((r + 1 : ℕ) : ℤ)))
      (𝓝[>] 0) (𝓝 (-((-1) ^ (l / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1)
        * zr (r + l - 1 + 1)) * (2 * zr (r + 1)))) := by
  have h := (tendsto_hzs_soft (n := r + 1) (by omega) 1).const_mul
    (-((-1 : ℝ) ^ (l / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1)))
  rw [show (1 + (1 : ℝ)) * zr (r + 1) = 2 * zr (r + 1) by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  have hβ0 : 0 < 1 - ε := by linarith [hε.2]
  have hβ1 : 1 - ε < 1 := by linarith [hε.1]
  rw [Mstar_lE_neg' hl he hβ0 hβ1 hr, show (1 : ℝ) - (1 - ε) = ε by ring]
  ring

/-! ### The cotangent at the soft point -/

theorem tendsto_pi_cot_sub_inv : Tendsto (fun ε : ℝ => π * Real.cot (π * ε) - ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hb : Tendsto (fun ε : ℝ => π ^ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => π ^ 2 * ε) (𝓝 0) (𝓝 (π ^ 2 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (π ^ 2)
    rw [mul_zero] at h
    exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine squeeze_zero_norm' ?_ hb
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hev] with ε hε
  have hε0 : 0 < ε := hε.1
  have hu0 : 0 < π * ε := mul_pos hpi hε0
  have hu1 : π * ε ≤ 1 := by nlinarith [Real.pi_lt_four, hε.2]
  have h1 := ucot_le hu0 hu1
  have h2 := ucot_ge hu0 hu1
  have e : π * Real.cot (π * ε) - ε⁻¹ = ((π * ε) * Real.cot (π * ε) - 1) / ε := by
    first | (field_simp; done) | (field_simp; ring)
  have hu2 : 0 ≤ (π * ε) ^ 2 := by positivity
  have hu4 : (π * ε) ^ 4 ≤ (π * ε) ^ 2 := by
    have : (π * ε) ^ 4 = (π * ε) ^ 2 * (π * ε) ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right hu2 (by nlinarith)
  have hu6 : (π * ε) ^ 6 ≤ (π * ε) ^ 2 := by
    have : (π * ε) ^ 6 = (π * ε) ^ 2 * (π * ε) ^ 4 := by ring
    rw [this]
    exact mul_le_of_le_one_right hu2 (by nlinarith)
  have hsq : (π * ε) ^ 2 = π ^ 2 * ε * ε := by ring
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hε0, div_le_iff₀ hε0, abs_le]
  constructor <;> nlinarith

end Tower.C6
