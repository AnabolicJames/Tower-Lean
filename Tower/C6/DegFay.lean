import Mathlib
import Tower.C6.EbarAnti

/-!
# The Gram rung, C3 step 1: parity and the degenerate Fay identity of weight (1, 1)

Written by `tools/gen_degfay.py` (the head by hand).  For `Ψ̃_H(1/6)` the products of odd letters must be reduced to the even sector by
Fay's identity; the products at one point need the degenerate case `x₂ → 1 - x₁` of `dfay_0`:

* parity: `Ht_one_sub`: `H̃_{j+1}(1 - x) = (-1)^{j+1} H̃_{j+1}(x)` (through the towers, `GTw_one_sub`, `corrT_one_sub`); `qc_one_sub`, `qs_one_sub`;
* `tendsto_mul_cot_one_sub`: `ε cot(π(1 - ε)) → -1/π`;
* **`deg0`**: `H̃₁(a)² + H̃₂(a) = 2 qc₀₁(0) + 4 qc₀₁(a) - 1/4` on `(0, 1)`: the limit `ε → 0⁺` of `dfay_0` at `(a, 1 - a - ε)`, where
  `H̃₁(1 - ε) (H̃₁(1 - a - ε) + H̃₁(a)) → H̃₂(1 - a)`;
* `deg1` … `deg4`: the diagonal derivatives `(2π)⁻ʳ dʳ/daʳ` of `deg0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Parity under `x ↦ 1 - x` -/

theorem neg_one_pow_mul_self (j : ℕ) : ((-1 : ℝ) ^ (j + 1)) * ((-1 : ℝ) ^ (j + 1)) = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨j + 1, rfl⟩

theorem GTw_one_sub (j : ℕ) (x t : ℝ) : GTw j (1 - x) t = (-1) ^ (j + 1) * GTw j x t := by
  unfold GTw
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  linear_combination (-(twr j 0 (1 - x) t)) * neg_one_pow_mul_self j

theorem corrT_one_sub (j : ℕ) (x t : ℝ) : corrT j (1 - x) t = (-1) ^ (j + 1) * corrT j x t := by
  match j with
  | 0 =>
    show (1 - x) - 1 / 2 = (-1) ^ (0 + 1) * (x - 1 / 2)
    ring
  | 1 =>
    show -(2 * π * t)⁻¹ = (-1) ^ (1 + 1) * -(2 * π * t)⁻¹
    ring
  | j + 2 =>
    show (0 : ℝ) = (-1) ^ (j + 2 + 1) * 0
    ring

/-- **Parity**: `H̃_{j+1}(1 - x, Z) = (-1)^{j+1} H̃_{j+1}(x, Z)` for `0 < x < 1`. -/
theorem Ht_one_sub (j : ℕ) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hZ : 0 < Z) :
    Ht (j + 1) (1 - x) Z = (-1) ^ (j + 1) * Ht (j + 1) x Z := by
  have h1 := Hq_eq_tower j hx0 hx1 hZ
  have h2 := Hq_eq_tower j (x := 1 - x) (by linarith) (by linarith) hZ
  unfold Ht
  rw [h1, h2, GTw_one_sub, corrT_one_sub]
  ring

theorem qc_one_sub (a b : ℕ) (x Z : ℝ) : qc a b (1 - x) Z = qc a b x Z := by
  unfold qc
  refine tsum_congr (fun p => ?_)
  rw [show 2 * π * ((p.1 : ℝ) + 1) * (1 - x) = ((p.1 + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * ((p.1 : ℝ) + 1) * x by
    push_cast; ring, Real.cos_nat_mul_two_pi_sub]

theorem qs_one_sub (a b : ℕ) (x Z : ℝ) : qs a b (1 - x) Z = -qs a b x Z := by
  unfold qs
  rw [← tsum_neg]
  refine tsum_congr (fun p => ?_)
  rw [show 2 * π * ((p.1 : ℝ) + 1) * (1 - x) = ((p.1 + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * ((p.1 : ℝ) + 1) * x by
    push_cast; ring, Real.sin_nat_mul_two_pi_sub]
  ring

/-! ### The degenerate limit -/

/-- `ε cot(π(1 - ε)) → -1/π` as `ε → 0⁺`. -/
theorem tendsto_mul_cot_one_sub :
    Tendsto (fun e : ℝ => e * Real.cot (π * (1 - e))) (𝓝[>] 0) (𝓝 (-(1 / π))) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h1 : Tendsto (fun e : ℝ => π * e) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun e : ℝ => π * e) (𝓝 0) (𝓝 (π * 0)) :=
        (continuous_const.mul continuous_id').tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact mul_ne_zero hpi (ne_of_gt he)
  have h2 := (Real.tendsto_sin_div_nhdsNE_zero.comp h1).inv₀ one_ne_zero
  have h3 : Tendsto (fun e : ℝ => Real.cos (π * e)) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun e : ℝ => Real.cos (π * e)) (𝓝 0) (𝓝 (Real.cos (π * 0))) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')).tendsto 0
    rw [mul_zero, Real.cos_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 := (h3.mul h2).const_mul (-(1 / π))
  rw [inv_one, mul_one, mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with e he
  have hpe0 : 0 < π * e := mul_pos Real.pi_pos he.1
  have hpe1 : π * e < π := by nlinarith [Real.pi_pos, he.2]
  have hs : Real.sin (π * e) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpe0 hpe1).ne'
  have he0 : e ≠ 0 := ne_of_gt he.1
  simp only [Function.comp_apply]
  rw [Real.cot_eq_cos_div_sin, show π * (1 - e) = π - π * e by ring, Real.cos_pi_sub, Real.sin_pi_sub]
  first | (field_simp; done) | (field_simp; ring)

/-- **The degenerate Fay identity of weight (1, 1)**: `H̃₁(a)² + H̃₂(a) = 2 qc₀₁(0) + 4 qc₀₁(a) - 1/4` on `(0, 1)`. -/
theorem deg0 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    Ht 1 a Z * Ht 1 a Z + Ht 2 a Z = 2 * qc 0 1 0 Z + 4 * qc 0 1 a Z - 1 / 4 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hb0 : 0 < 1 - a := by linarith
  have hb1 : 1 - a < 1 := by linarith
  have hpar1 : Ht 1 (1 - a) Z = -Ht 1 a Z := by
    have h : Ht 1 (1 - a) Z = (-1) ^ (0 + 1) * Ht 1 a Z := Ht_one_sub 0 ha0 ha1 hZ
    rw [h]
    ring
  have hpar2 : Ht 2 (1 - a) Z = Ht 2 a Z := by
    have h : Ht 2 (1 - a) Z = (-1) ^ (1 + 1) * Ht 2 a Z := Ht_one_sub 1 ha0 ha1 hZ
    rw [h]
    ring
  -- the letter at `1 - a - e`
  have hD : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 (1 - a) Z) (1 - a - 0) := by
    rw [sub_zero]
    exact hD_Ht (K := 1) (K' := 2) (by norm_num) rfl sK_one hb0 hb1 hZ
  have hg := hD.comp_const_sub (1 - a) 0
  have hA : Tendsto (fun e => Ht 1 (1 - a - e) Z) (𝓝[>] 0) (𝓝 (Ht 1 (1 - a) Z)) := by
    have h := hg.continuousAt.tendsto
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun e => e⁻¹ * (Ht 1 (1 - a - e) Z + Ht 1 a Z)) (𝓝[>] 0)
      (𝓝 (-(1 * (2 * π) * Ht 2 (1 - a) Z))) := by
    refine hg.tendsto_slope_zero_right.congr' (Eventually.of_forall (fun e => ?_))
    simp only [smul_eq_mul, zero_add, sub_zero]
    rw [hpar1]
    ring
  -- `e H̃₁(1 - e) → -1/(2π)`
  have hHq : Tendsto (fun e => Hq 1 (1 - e) Z) (𝓝[>] 0) (𝓝 (Hq 1 1 Z)) := by
    have h := ((hasDerivAt_Hq_x 0 hZ (1 - 0)).comp_const_sub 1 0).continuousAt.tendsto
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hC0 := (hid.mul (hHq.const_mul 2)).add (tendsto_mul_cot_one_sub.div_const 2)
  have hval : (0 : ℝ) * (2 * Hq 1 1 Z) + -(1 / π) / 2 = -(1 / (2 * π)) := by
    first | (field_simp; ring) | (field_simp; done) | ring
  rw [hval] at hC0
  have hC : Tendsto (fun e => e * Ht 1 (1 - e) Z) (𝓝[>] 0) (𝓝 (-(1 / (2 * π)))) := by
    refine hC0.congr' (Eventually.of_forall (fun e => ?_))
    show e * (2 * Hq 1 (1 - e) Z) + e * Real.cot (π * (1 - e)) / 2 = e * Ht 1 (1 - e) Z
    unfold Ht
    rw [kap_one]
    ring
  -- the left side
  have hL := (hA.const_mul (Ht 1 a Z)).sub (hC.mul hB)
  -- the right side
  have hQ1 : Tendsto (fun e => qc 0 1 (1 - e) Z) (𝓝[>] 0) (𝓝 (qc 0 1 1 Z)) := by
    have h := ((hD_qc (a := 0) (a' := 1) rfl 1 hZ (1 - 0)).comp_const_sub 1 0).continuousAt.tendsto
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hQ2 : Tendsto (fun e => qc 0 1 (1 - a - e) Z) (𝓝[>] 0) (𝓝 (qc 0 1 (1 - a) Z)) := by
    have h := ((hD_qc (a := 0) (a' := 1) rfl 1 hZ (1 - a - 0)).comp_const_sub (1 - a) 0).continuousAt.tendsto
    simp only [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hR := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub
    (((hQ1.add hQ2).add (tendsto_const_nhds (x := qc 0 1 a Z))).const_mul 2)
  -- the two sides agree for `0 < e < 1 - a`
  have hev : (fun e => Ht 1 a Z * Ht 1 (1 - a - e) Z - e * Ht 1 (1 - e) Z * (e⁻¹ * (Ht 1 (1 - a - e) Z + Ht 1 a Z)))
      =ᶠ[𝓝[>] 0] (fun e => 1 / 4 - 2 * (qc 0 1 (1 - e) Z + qc 0 1 (1 - a - e) Z + qc 0 1 a Z)) := by
    filter_upwards [Ioo_mem_nhdsGT hb0] with e he
    have h := dfay_0 (x1 := a) (x2 := 1 - a - e) ha0 (by linarith [he.2]) (by linarith [he.1]) hZ
    rw [show a + (1 - a - e) = 1 - e by ring] at h
    have hee : e * e⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt he.1)
    linear_combination h + (-(Ht 1 (1 - e) Z * (Ht 1 (1 - a - e) Z + Ht 1 a Z))) * hee
  have hlim := tendsto_nhds_unique (hL.congr' hev) hR
  have hq1 : qc 0 1 1 Z = qc 0 1 0 Z := by
    have h := qc_one_sub 0 1 0 Z
    rw [sub_zero] at h
    exact h
  have hq2 : qc 0 1 (1 - a) Z = qc 0 1 a Z := qc_one_sub 0 1 a Z
  rw [hpar1, hpar2, hq1, hq2] at hlim
  have h2pi : (1 / (2 * π)) * (2 * π) = 1 := by field_simp
  linear_combination (-1 : ℝ) * hlim - Ht 2 a Z * h2pi

/-! ### The diagonal derivatives -/

/-- **deg1**: `(2π)⁻¹ d/da` of `deg0` (the diagonal derivative 1 of the degenerate Fay identity). -/
theorem deg1 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    (2 : ℝ) * (Ht 1 a Z) * (Ht 2 a Z) + (-1 : ℝ) * Ht 3 a Z + (4 : ℝ) * qs 1 1 a Z = 0 := by
  have dH1 : HasDerivAt (fun y => Ht 1 y Z) (sK 1 * (2 * π) * Ht 2 a Z) a :=
    hD_Ht (K := 1) (K' := 2) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH2 : HasDerivAt (fun y => Ht 2 y Z) (sK 2 * (2 * π) * Ht 3 a Z) a :=
    hD_Ht (K := 2) (K' := 3) (by norm_num) rfl rfl ha0 ha1 hZ
  have dqc0 : HasDerivAt (fun y => qc 0 1 y Z) (-(2 * π) * qs 1 1 a Z) a := hD_qc (a := 0) (a' := 1) rfl 1 hZ a
  have hF := ((((((dH1.fun_mul dH1).const_mul (1 : ℝ)).fun_add (dH2.const_mul (1 : ℝ))).fun_add (hasDerivAt_const a ((-2 : ℝ) * qc 0 1 0 Z))).fun_add (dqc0.const_mul (-4 : ℝ))).fun_add (hasDerivAt_const a ((1 : ℝ) / 4)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1) ha0 ha1 hF (fun y hy0 hy1 => by
    linear_combination deg0 hy0 hy1 hZ)
  simp only [sK_one, sK_two, sK_three, sK_four, sK_five, sK_six] at hu
  have h2 : (2 * π) * ((2 : ℝ) * (Ht 1 a Z) * (Ht 2 a Z) + (-1 : ℝ) * Ht 3 a Z + (4 : ℝ) * qs 1 1 a Z) = 0 := by
    linear_combination hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **deg2**: `(2π)⁻¹ d/da` of `deg1` (the diagonal derivative 2 of the degenerate Fay identity). -/
theorem deg2 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    (2 : ℝ) * (Ht 2 a Z) * (Ht 2 a Z) + (-2 : ℝ) * (Ht 1 a Z) * (Ht 3 a Z) + (-1 : ℝ) * Ht 4 a Z + (4 : ℝ) * qc 2 1 a Z = 0 := by
  have dH1 : HasDerivAt (fun y => Ht 1 y Z) (sK 1 * (2 * π) * Ht 2 a Z) a :=
    hD_Ht (K := 1) (K' := 2) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH2 : HasDerivAt (fun y => Ht 2 y Z) (sK 2 * (2 * π) * Ht 3 a Z) a :=
    hD_Ht (K := 2) (K' := 3) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH3 : HasDerivAt (fun y => Ht 3 y Z) (sK 3 * (2 * π) * Ht 4 a Z) a :=
    hD_Ht (K := 3) (K' := 4) (by norm_num) rfl rfl ha0 ha1 hZ
  have dqs1 : HasDerivAt (fun y => qs 1 1 y Z) (2 * π * qc 2 1 a Z) a := hD_qs (a := 1) (a' := 2) rfl 1 hZ a
  have hF := ((((dH1.fun_mul dH2).const_mul (2 : ℝ)).fun_add (dH3.const_mul (-1 : ℝ))).fun_add (dqs1.const_mul (4 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1) ha0 ha1 hF (fun y hy0 hy1 => by
    linear_combination deg1 hy0 hy1 hZ)
  simp only [sK_one, sK_two, sK_three, sK_four, sK_five, sK_six] at hu
  have h2 : (2 * π) * ((2 : ℝ) * (Ht 2 a Z) * (Ht 2 a Z) + (-2 : ℝ) * (Ht 1 a Z) * (Ht 3 a Z) + (-1 : ℝ) * Ht 4 a Z + (4 : ℝ) * qc 2 1 a Z) = 0 := by
    linear_combination hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **deg3**: `(2π)⁻¹ d/da` of `deg2` (the diagonal derivative 3 of the degenerate Fay identity). -/
theorem deg3 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    (-6 : ℝ) * (Ht 2 a Z) * (Ht 3 a Z) + (-2 : ℝ) * (Ht 1 a Z) * (Ht 4 a Z) + (1 : ℝ) * Ht 5 a Z + (-4 : ℝ) * qs 3 1 a Z = 0 := by
  have dH1 : HasDerivAt (fun y => Ht 1 y Z) (sK 1 * (2 * π) * Ht 2 a Z) a :=
    hD_Ht (K := 1) (K' := 2) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH2 : HasDerivAt (fun y => Ht 2 y Z) (sK 2 * (2 * π) * Ht 3 a Z) a :=
    hD_Ht (K := 2) (K' := 3) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH3 : HasDerivAt (fun y => Ht 3 y Z) (sK 3 * (2 * π) * Ht 4 a Z) a :=
    hD_Ht (K := 3) (K' := 4) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH4 : HasDerivAt (fun y => Ht 4 y Z) (sK 4 * (2 * π) * Ht 5 a Z) a :=
    hD_Ht (K := 4) (K' := 5) (by norm_num) rfl rfl ha0 ha1 hZ
  have dqc2 : HasDerivAt (fun y => qc 2 1 y Z) (-(2 * π) * qs 3 1 a Z) a := hD_qc (a := 2) (a' := 3) rfl 1 hZ a
  have hF := (((((dH2.fun_mul dH2).const_mul (2 : ℝ)).fun_add ((dH1.fun_mul dH3).const_mul (-2 : ℝ))).fun_add (dH4.const_mul (-1 : ℝ))).fun_add (dqc2.const_mul (4 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1) ha0 ha1 hF (fun y hy0 hy1 => by
    linear_combination deg2 hy0 hy1 hZ)
  simp only [sK_one, sK_two, sK_three, sK_four, sK_five, sK_six] at hu
  have h2 : (2 * π) * ((-6 : ℝ) * (Ht 2 a Z) * (Ht 3 a Z) + (-2 : ℝ) * (Ht 1 a Z) * (Ht 4 a Z) + (1 : ℝ) * Ht 5 a Z + (-4 : ℝ) * qs 3 1 a Z) = 0 := by
    linear_combination hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **deg4**: `(2π)⁻¹ d/da` of `deg3` (the diagonal derivative 4 of the degenerate Fay identity). -/
theorem deg4 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    (6 : ℝ) * (Ht 3 a Z) * (Ht 3 a Z) + (-8 : ℝ) * (Ht 2 a Z) * (Ht 4 a Z) + (2 : ℝ) * (Ht 1 a Z) * (Ht 5 a Z) + (1 : ℝ) * Ht 6 a Z + (-4 : ℝ) * qc 4 1 a Z = 0 := by
  have dH1 : HasDerivAt (fun y => Ht 1 y Z) (sK 1 * (2 * π) * Ht 2 a Z) a :=
    hD_Ht (K := 1) (K' := 2) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH2 : HasDerivAt (fun y => Ht 2 y Z) (sK 2 * (2 * π) * Ht 3 a Z) a :=
    hD_Ht (K := 2) (K' := 3) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH3 : HasDerivAt (fun y => Ht 3 y Z) (sK 3 * (2 * π) * Ht 4 a Z) a :=
    hD_Ht (K := 3) (K' := 4) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH4 : HasDerivAt (fun y => Ht 4 y Z) (sK 4 * (2 * π) * Ht 5 a Z) a :=
    hD_Ht (K := 4) (K' := 5) (by norm_num) rfl rfl ha0 ha1 hZ
  have dH5 : HasDerivAt (fun y => Ht 5 y Z) (sK 5 * (2 * π) * Ht 6 a Z) a :=
    hD_Ht (K := 5) (K' := 6) (by norm_num) rfl rfl ha0 ha1 hZ
  have dqs3 : HasDerivAt (fun y => qs 3 1 y Z) (2 * π * qc 4 1 a Z) a := hD_qs (a := 3) (a' := 4) rfl 1 hZ a
  have hF := (((((dH2.fun_mul dH3).const_mul (-6 : ℝ)).fun_add ((dH1.fun_mul dH4).const_mul (-2 : ℝ))).fun_add (dH5.const_mul (1 : ℝ))).fun_add (dqs3.const_mul (-4 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1) ha0 ha1 hF (fun y hy0 hy1 => by
    linear_combination deg3 hy0 hy1 hZ)
  simp only [sK_one, sK_two, sK_three, sK_four, sK_five, sK_six] at hu
  have h2 : (2 * π) * ((6 : ℝ) * (Ht 3 a Z) * (Ht 3 a Z) + (-8 : ℝ) * (Ht 2 a Z) * (Ht 4 a Z) + (2 : ℝ) * (Ht 1 a Z) * (Ht 5 a Z) + (1 : ℝ) * Ht 6 a Z + (-4 : ℝ) * qc 4 1 a Z) = 0 := by
    linear_combination hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

end Tower.C6
