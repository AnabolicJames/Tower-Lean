import Mathlib
import Tower.C6.CompSoft

/-!
# Wave C6-L142: the triple-soft word (design v5)

`RI₃(S2, D4, D4) = M*(S2 · rp(D4 · rp D4), 1)` and `rp(Y · rp Y) = (rp Y)²/2` (**`rp_mul_rp_self`**), so the triple is
`½ M*(S2 · (rp D4)², 1)`.  In the `Z`-frame `X(1/Z) = ρZ²(α + s ε S(εZ) + H_X)`, `R(1/Z) = c_z + βZ³ + τF̃₂(εZ) + K_R` with
`c_z = -τ F̃₂(0)`; with `G(V) = F̃₂(0) - F̃₂(V) = ∫₀^V u² S`, **`triple_soft_tendsto`**:
`M*(X R², 1) - ET(ε) → 0`,
`ET = ρα[2τ(c_z ε⁻¹F̃₃(0) - c_z F̃₂(0) + β ε⁻⁴ F̃₆(0)/4) + τ²(2J(3,2) ε⁻¹ - F̃₂(0)²)]
   + ρs[β² ε⁻⁶ F̃₆(0) - 2βτ ε⁻³ (F̃₂(0) F̃₃(0) - J(3,2)) + τ² T] + polZero(A, 1)`,
`T = ∫₀^∞ S G²` the depth-three Bose constant (**`Tb`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The square of a primitive -/

theorem tendsto_rp_atTop {Y : ℝ → ℝ} {A : Polynomial ℝ} (hY : IsPP Y A 0) : Tendsto (rp Y) atTop (𝓝 0) := by
  have hY' := hY
  obtain ⟨hc, K, κ, hK, hκ, -, h1⟩ := hY
  have h1' : ∀ y, 1 ≤ y → |Y y| ≤ K * Real.exp (-(κ * y)) := by
    intro y hy
    have h := h1 y hy
    simpa using h
  have hg : Tendsto (fun y => K / κ * Real.exp (-(κ * y))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul (K / κ)
    rw [mul_zero] at h
    exact h
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  exact abs_rp_top_le hY' hκ h1' hy

theorem rp_mul_rp_self {Y : ℝ → ℝ} {A AF : Polynomial ℝ} (hY : IsPP Y A 0)
    (hF : IsPP (fun y => Y y * rp Y y) AF 0) {y : ℝ} (hy : 0 < y) :
    rp (fun y => Y y * rp Y y) y = (rp Y y) ^ 2 / 2 := by
  rw [hF.rp_eq_integral_Ioi hy]
  have hc := hY.continuousOn
  have hd : ∀ u ∈ Ioi y, HasDerivAt (fun u => -(rp Y u) ^ 2 / 2) (Y u * rp Y u) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hy hu
    have h := ((hasDerivAt_rp hc hu0).pow 2).neg.div_const 2
    convert h using 1
    push_cast
    ring
  have hcont : ContinuousWithinAt (fun u => -(rp Y u) ^ 2 / 2) (Ici y) y :=
    ((hasDerivAt_rp hc hy).continuousAt.pow 2).neg.div_const 2 |>.continuousWithinAt
  have hlim : Tendsto (fun u => -(rp Y u) ^ 2 / 2) atTop (𝓝 0) := by
    have h := ((tendsto_rp_atTop hY).pow 2).neg.div_const 2
    simpa using h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd (hF.integrableOn_Ioi_zero hy) hlim]
  ring

theorem Mstar_congr_pos {f g : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (h : ∀ y, 0 < y → f y = g y) (w : ℤ) :
    Mstar f w = Mstar g w := by
  have hg := hf.congr h
  rw [hf.Mstar_eq, hg.Mstar_eq]
  unfold MsAB
  have e1 : ∫ y in Ioi (1 : ℝ), (f y - B.eval y) * y ^ (w - 1) = ∫ y in Ioi (1 : ℝ), (g y - B.eval y) * y ^ (w - 1) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [h y (lt_trans one_pos hy)])
  have e2 : ∫ y in Ioc (0 : ℝ) 1, (f y - A.eval y⁻¹) * y ^ (w - 1) = ∫ y in Ioc (0 : ℝ) 1, (g y - A.eval y⁻¹) * y ^ (w - 1) :=
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => by rw [h y hy.1])
  rw [e1, e2]

/-! ### Bose pieces -/

/-- `G(V) = ∫₀^V u² S`. -/
noncomputable def Gb2 (V : ℝ) : ℝ := Fbt 2 0 - Fbt 2 V

/-- **The depth-three Bose constant** `T = ∫₀^∞ S(V) G(V)² dV`. -/
noncomputable def Tb : ℝ := ∫ V in Ioi (0 : ℝ), Sb V * Gb2 V ^ 2

theorem Gb2_nonneg {V : ℝ} (hV : 0 ≤ V) : 0 ≤ Gb2 V := by
  unfold Gb2
  linarith [Fbt_le 2 (by norm_num) hV]

theorem Gb2_eq {V : ℝ} (hV : 0 ≤ V) : Gb2 V = ∫ u in Ioc (0 : ℝ) V, u ^ 2 * Sb u := by
  unfold Gb2
  rw [Fbt_eq 2 (by norm_num) hV, intervalIntegral.integral_of_le hV]
  ring

theorem Gb2_le {V : ℝ} (hV : 0 < V) : Gb2 V ≤ V ^ 2 / (4 * π) := by
  have hpi := Real.pi_pos
  rw [Gb2_eq hV.le]
  have i1 : IntegrableOn (fun u : ℝ => u ^ 2 * Sb u) (Ioc 0 V) :=
    (integrableOn_pow_mul_Sb 2 (by norm_num)).mono_set Ioc_subset_Ioi_self
  have i2 : IntegrableOn (fun u : ℝ => 1 / (2 * π) * u ^ 1) (Ioc 0 V) := (integrableOn_Ioc_pow 1 V).const_mul _
  have hle : ∀ u ∈ Ioc (0 : ℝ) V, u ^ 2 * Sb u ≤ 1 / (2 * π) * u ^ 1 := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hS := Sb_le hu0
    have hpi' : (2 * π) ≠ 0 := by positivity
    calc u ^ 2 * Sb u ≤ u ^ 2 * (1 / (2 * π * u)) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 1 / (2 * π) * u ^ 1 := by
          rw [one_div, one_div, mul_inv (2 * π) u, pow_two, pow_one]
          calc u * u * ((2 * π)⁻¹ * u⁻¹) = (2 * π)⁻¹ * u * (u * u⁻¹) := by ring
            _ = (2 * π)⁻¹ * u := by rw [mul_inv_cancel₀ hu0.ne', mul_one]
  have h := setIntegral_mono_on i1 i2 measurableSet_Ioc hle
  rw [integral_const_mul, integral_Ioc_pow_eq 1 hV.le] at h
  calc (∫ u in Ioc (0 : ℝ) V, u ^ 2 * Sb u) ≤ 1 / (2 * π) * (V ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ)) := h
    _ = V ^ 2 / (4 * π) := by push_cast; ring

theorem Gb2_le_Fbt {V : ℝ} (hV : 0 ≤ V) : Gb2 V ≤ Fbt 2 0 := by
  unfold Gb2
  linarith [Fbt_nonneg 2 hV]

theorem continuousOn_Gb2 : ContinuousOn Gb2 (Ioi 0) :=
  continuousOn_const.sub (continuousOn_Fbt 2 (by norm_num))

theorem integrableOn_Sb_Gb2_sq : IntegrableOn (fun V => Sb V * Gb2 V ^ 2) (Ioi 0) := by
  have hpi := Real.pi_pos
  have hg : IntegrableOn (fun V => Fbt 2 0 / (4 * π) * (V ^ 2 * Sb V)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb 2 (by norm_num)).const_mul _
  refine Integrable.mono' hg ?_ (ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_))
  · exact ((continuousOn_Sb.mul (continuousOn_Gb2.pow 2))).aestronglyMeasurable measurableSet_Ioi
  · have hV0 : 0 < V := hV
    have hS := (Sb_pos hV0).le
    have hG0 := Gb2_nonneg hV0.le
    have hG1 := Gb2_le hV0
    have hG2 := Gb2_le_Fbt hV0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS (pow_nonneg hG0 2))]
    calc Sb V * Gb2 V ^ 2 = Sb V * (Gb2 V * Gb2 V) := by ring
      _ ≤ Sb V * (V ^ 2 / (4 * π) * Fbt 2 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hG1 hG2 hG0 (by positivity)) hS
      _ = Fbt 2 0 / (4 * π) * (V ^ 2 * Sb V) := by ring

theorem integrableOn_Sb_pow_Gb2 (n : ℕ) : IntegrableOn (fun V => V ^ (n + 1) * Sb V * Gb2 V) (Ioi 0) := by
  have hg : IntegrableOn (fun V => Fbt 2 0 * (V ^ (n + 1) * Sb V)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb (n + 1) (by omega)).const_mul _
  refine Integrable.mono' hg ?_ (ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_))
  · exact ((((continuous_pow _).continuousOn).mul continuousOn_Sb).mul continuousOn_Gb2).aestronglyMeasurable
      measurableSet_Ioi
  · have hV0 : 0 < V := hV
    have hS := (Sb_pos hV0).le
    have hG0 := Gb2_nonneg hV0.le
    have hG2 := Gb2_le_Fbt hV0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hV0.le _) hS) hG0)]
    calc V ^ (n + 1) * Sb V * Gb2 V ≤ V ^ (n + 1) * Sb V * Fbt 2 0 :=
          mul_le_mul_of_nonneg_left hG2 (mul_nonneg (pow_nonneg hV0.le _) hS)
      _ = Fbt 2 0 * (V ^ (n + 1) * Sb V) := by ring

/-- `∫₀^∞ V³ S G = F̃₂(0) F̃₃(0) - J(3,2)`. -/
theorem integral_Sb_pow3_Gb2 : ∫ V in Ioi (0 : ℝ), V ^ (2 + 1) * Sb V * Gb2 V = Fbt 2 0 * Fbt 3 0 - Jb 3 2 := by
  have i1 : IntegrableOn (fun V => Fbt 2 0 * (V ^ 3 * Sb V)) (Ioi 0) := (integrableOn_pow_mul_Sb 3 (by norm_num)).const_mul _
  have i2 := integrableOn_Jb 3 2 (by norm_num) (by norm_num)
  have e : ∫ V in Ioi (0 : ℝ), V ^ (2 + 1) * Sb V * Gb2 V
      = ∫ V in Ioi (0 : ℝ), Fbt 2 0 * (V ^ 3 * Sb V) - V ^ 3 * Sb V * Fbt 2 V := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun V _ => ?_)
    unfold Gb2
    ring
  rw [e, integral_sub i1 i2, integral_const_mul]
  unfold Jb Fbt
  rfl

/-- `∫₀^∞ F̃₂² = 2 J(3,2)`. -/
theorem integral_Fbt2_sq : ∫ V in Ioi (0 : ℝ), Fbt 2 V ^ 2 = 2 * Jb 3 2 := by
  have hF0 : ∀ V, 0 ≤ V → 0 ≤ Fbt 2 V := fun V hV => Fbt_nonneg 2 hV
  have i1 : IntegrableOn (fun V => Fbt 2 V ^ 2) (Ioi 0) := by
    have hg : IntegrableOn (fun V => Fbt 2 0 * (V ^ 0 * Fbt 2 V)) (Ioi 0) :=
      (integrableOn_pow_mul_Fbt 0 2 (by norm_num)).const_mul _
    refine Integrable.mono' hg ?_ (ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_))
    · exact ((continuousOn_Fbt 2 (by norm_num)).pow 2).aestronglyMeasurable measurableSet_Ioi
    · have hV0 : (0 : ℝ) ≤ V := le_of_lt hV
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hF0 V hV0) 2), pow_zero, one_mul]
      have := Fbt_le 2 (by norm_num) hV0
      nlinarith [hF0 V hV0]
  have i2 := integrableOn_Jb 3 2 (by norm_num) (by norm_num)
  have i3 : IntegrableOn (fun V => Fbt 2 V ^ 2 - 2 * (V ^ 3 * Sb V * Fbt 2 V)) (Ioi 0) := i1.sub (i2.const_mul 2)
  have hd : ∀ V ∈ Ioi (0 : ℝ), HasDerivAt (fun V => V * Fbt 2 V ^ 2)
      (Fbt 2 V ^ 2 - 2 * (V ^ 3 * Sb V * Fbt 2 V)) V := by
    intro V hV
    have h := (hasDerivAt_id V).mul ((hasDerivAt_Fbt 2 (by norm_num) hV).pow 2)
    convert h using 1
    first | ring | (norm_num; ring) | norm_num | (simp; ring)
  have hc : ContinuousWithinAt (fun V => V * Fbt 2 V ^ 2) (Ici 0) 0 :=
    continuousWithinAt_id.mul ((continuousWithinAt_Fbt 2 (by norm_num)).pow 2)
  have hl : Tendsto (fun V => V * Fbt 2 V ^ 2) atTop (𝓝 0) := by
    have hb : Tendsto (fun V => Fbt (1 + 2) V * Fbt 2 0) atTop (𝓝 0) := by
      have h := (tendsto_Fbt_atTop (1 + 2) (by norm_num)).mul_const (Fbt 2 0)
      simpa using h
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [eventually_ge_atTop 0] with V hV
      exact mul_nonneg hV (pow_nonneg (hF0 V hV) 2)
    · filter_upwards [eventually_ge_atTop 0] with V hV
      have h1 := pow_mul_Fbt_le 1 2 (by norm_num) hV
      have h2 := Fbt_le 2 (by norm_num) hV
      have h3 := hF0 V hV
      have h4 := Fbt_nonneg (1 + 2) hV
      rw [pow_one] at h1
      calc V * Fbt 2 V ^ 2 = (V * Fbt 2 V) * Fbt 2 V := by ring
        _ ≤ Fbt (1 + 2) V * Fbt 2 0 := mul_le_mul h1 h2 h3 h4
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd i3 hl
  rw [integral_sub i1 (i2.const_mul 2), integral_const_mul] at h
  simp only [zero_mul, sub_zero] at h
  unfold Jb
  linarith

/-! ### Averages at the origin -/

theorem tendsto_avg_of_bound {g : ℝ → ℝ} {g0 K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ ε, 0 < ε → IntegrableOn g (Ioc 0 ε)) (hb : ∀ V, 0 < V → |g V - g0| ≤ K * V ^ 2) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ V in Ioc (0 : ℝ) ε, g V) (𝓝[>] 0) (𝓝 g0) := by
  have hgK : Tendsto (fun ε : ℝ => K * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := (((continuous_pow 2).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul K
    simpa using h
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖ε⁻¹ * (∫ V in Ioc (0 : ℝ) ε, g V) - g0‖ ≤ K * ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have hIc : IntegrableOn (fun _ : ℝ => g0) (Ioc 0 ε) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    have hC : ∫ V in Ioc (0 : ℝ) ε, g0 = ε * g0 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hε0.le, sub_zero, smul_eq_mul]
    have hsub : ∫ V in Ioc (0 : ℝ) ε, (g V - g0) = (∫ V in Ioc (0 : ℝ) ε, g V) - ε * g0 := by
      rw [integral_sub (hg ε hε0) hIc, hC]
    have hle : ∀ V ∈ Ioc (0 : ℝ) ε, ‖g V - g0‖ ≤ K * ε ^ 2 := by
      intro V hV
      rw [Real.norm_eq_abs]
      calc |g V - g0| ≤ K * V ^ 2 := hb V hV.1
        _ ≤ K * ε ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.1.le hV.2 2) hK
    have hg' : IntegrableOn (fun _ : ℝ => K * ε ^ 2) (Ioc 0 ε) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    have h := norm_integral_le_of_norm_le hg' (ae_restrict_of_forall_mem measurableSet_Ioc hle)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hε0.le, sub_zero, smul_eq_mul, hsub] at h
    have e : ε⁻¹ * (∫ V in Ioc (0 : ℝ) ε, g V) - g0 = ε⁻¹ * ((∫ V in Ioc (0 : ℝ) ε, g V) - ε * g0) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
    rw [e, norm_mul, Real.norm_eq_abs ε⁻¹, abs_of_pos (inv_pos.mpr hε0)]
    calc ε⁻¹ * ‖(∫ V in Ioc (0 : ℝ) ε, g V) - ε * g0‖ ≤ ε⁻¹ * (ε * (K * ε ^ 2)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hε0.le)
      _ = K * ε ^ 2 := by
          rw [show ε⁻¹ * (ε * (K * ε ^ 2)) = (ε⁻¹ * ε) * (K * ε ^ 2) by ring, inv_mul_cancel₀ hε0.ne', one_mul]
  have h := (squeeze_zero_norm' key hgK).add_const g0
  simpa using h

theorem tendsto_avg_Fbt2 :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ V in Ioc (0 : ℝ) ε, Fbt 2 V) (𝓝[>] 0) (𝓝 (Fbt 2 0)) := by
  have hpi := Real.pi_pos
  refine tendsto_avg_of_bound (K := 1 / (4 * π)) (by positivity) (fun ε _ => ?_) (fun V hV => ?_)
  · have h := (integrableOn_pow_mul_Fbt 0 2 (by norm_num)).mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) ε ⊆ Ioi 0)
    refine h.congr_fun (fun V _ => ?_) measurableSet_Ioc
    simp
  · have h1 := Gb2_le hV
    have h0 := Gb2_nonneg hV.le
    unfold Gb2 at h1 h0
    rw [abs_sub_comm, abs_of_nonneg h0]
    calc Fbt 2 0 - Fbt 2 V ≤ V ^ 2 / (4 * π) := h1
      _ = 1 / (4 * π) * V ^ 2 := by ring

theorem tendsto_avg_Fbt2_sq :
    Tendsto (fun ε : ℝ => ε⁻¹ * ∫ V in Ioc (0 : ℝ) ε, Fbt 2 V ^ 2) (𝓝[>] 0) (𝓝 (Fbt 2 0 ^ 2)) := by
  have hpi := Real.pi_pos
  have hF0 : 0 ≤ Fbt 2 0 := Fbt_nonneg 2 le_rfl
  refine tendsto_avg_of_bound (K := 2 * Fbt 2 0 / (4 * π)) (by positivity) (fun ε _ => ?_) (fun V hV => ?_)
  · have hb : IntegrableOn (fun V => Fbt 2 0 * (V ^ 0 * Fbt 2 V)) (Ioi 0) :=
      (integrableOn_pow_mul_Fbt 0 2 (by norm_num)).const_mul _
    refine Integrable.mono' (hb.mono_set Ioc_subset_Ioi_self) ?_ ?_
    · exact (((continuousOn_Fbt 2 (by norm_num)).pow 2).mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun V hV => ?_)
      have hV0 : (0 : ℝ) ≤ V := le_of_lt hV.1
      have a1 := Fbt_nonneg 2 hV0
      have a2 := Fbt_le 2 (by norm_num) hV0
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg a1 2), pow_zero, one_mul]
      nlinarith
  · have h1 := Gb2_le hV
    have h0 := Gb2_nonneg hV.le
    unfold Gb2 at h1 h0
    have a1 := Fbt_nonneg 2 hV.le
    have e : Fbt 2 V ^ 2 - Fbt 2 0 ^ 2 = -((Fbt 2 0 - Fbt 2 V) * (Fbt 2 0 + Fbt 2 V)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    have h2 : Fbt 2 0 + Fbt 2 V ≤ 2 * Fbt 2 0 := by linarith
    calc (Fbt 2 0 - Fbt 2 V) * (Fbt 2 0 + Fbt 2 V) ≤ V ^ 2 / (4 * π) * (2 * Fbt 2 0) :=
          mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = 2 * Fbt 2 0 / (4 * π) * V ^ 2 := by ring

/-! ### The triple-soft theorem -/

/-- The expansion at `0` of `X R²`. -/
noncomputable def Atri (ρ α cz β : ℝ) : Polynomial ℝ :=
  Polynomial.C (ρ * α) * Polynomial.X ^ 2 * (Polynomial.C cz + Polynomial.C β * Polynomial.X ^ 3) ^ 2

/-- The leading part. -/
noncomputable def ETri (ρ s τ α cz β ε : ℝ) : ℝ :=
  ρ * α * (2 * τ * (cz * (ε⁻¹ * Fbt 3 0) - cz * Fbt 2 0 + β * ((ε ^ 4)⁻¹ * (Fbt 6 0 / 4)))
      + τ ^ 2 * (2 * Jb 3 2 * ε⁻¹ - Fbt 2 0 ^ 2))
    + ρ * s * (β ^ 2 * ((ε ^ 6)⁻¹ * Fbt 6 0) - 2 * β * τ * ((ε ^ 3)⁻¹ * (Fbt 2 0 * Fbt 3 0 - Jb 3 2)) + τ ^ 2 * Tb)

theorem abs_cut_Sb_Gb2_sq {ε : ℝ} (hε : 0 < ε) :
    |∫ V in Ioc (0 : ℝ) ε, Sb V * Gb2 V ^ 2| ≤ 1 / (32 * π ^ 3) * (ε ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ)) := by
  have hpi := Real.pi_pos
  have hg : IntegrableOn (fun V : ℝ => 1 / (32 * π ^ 3) * V ^ 3) (Ioc 0 ε) := (integrableOn_Ioc_pow 3 ε).const_mul _
  have hle : ∀ V ∈ Ioc (0 : ℝ) ε, ‖Sb V * Gb2 V ^ 2‖ ≤ 1 / (32 * π ^ 3) * V ^ 3 := by
    intro V hV
    have hV0 : 0 < V := hV.1
    have hS := Sb_le hV0
    have hS0 := (Sb_pos hV0).le
    have hG0 := Gb2_nonneg hV0.le
    have hG1 := Gb2_le hV0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hS0 (pow_nonneg hG0 2))]
    calc Sb V * Gb2 V ^ 2 ≤ 1 / (2 * π * V) * (V ^ 2 / (4 * π)) ^ 2 :=
          mul_le_mul hS (pow_le_pow_left₀ hG0 hG1 2) (pow_nonneg hG0 2) (by positivity)
      _ = 1 / (32 * π ^ 3) * V ^ 3 := by field_simp; ring
  have h := norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioc hle)
  rw [integral_const_mul, integral_Ioc_pow_eq 3 hε.le] at h
  rw [← Real.norm_eq_abs]
  exact h

theorem triple_soft_tendsto {X R HX KR : ℝ → ℝ → ℝ} {α cz β : ℝ → ℝ} {ρ s τ C c : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hPP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPP (fun y => X ε y * R ε y ^ 2) (Atri ρ (α ε) (cz ε) (β ε)) 0)
    (hXz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → X ε Z⁻¹ = ρ * Z ^ 2 * (α ε + s * ε * Sb (ε * Z) + HX ε Z))
    (hRz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → R ε Z⁻¹ = cz ε + β ε * Z ^ 3 + τ * Fbt 2 (ε * Z) + KR ε Z)
    (hcz : ∀ᶠ ε in 𝓝[>] (0 : ℝ), cz ε = -τ * Fbt 2 0)
    (hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |HX ε Z| ≤ C * Real.exp (-(c * Z)))
    (hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Z, 1 ≤ Z → |KR ε Z| ≤ C * Real.exp (-(c * Z)))
    (hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |α ε| ≤ C ∧ |β ε| ≤ C)
    (hβ : Tendsto β (𝓝[>] 0) (𝓝 0))
    (hKl : ∀ Z, 1 ≤ Z → Tendsto (fun ε => KR ε Z) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (fun ε => ∫ y in Ioi (1 : ℝ), X ε y * R ε y ^ 2 * y ^ ((1 : ℤ) - 1)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => Mstar (fun y => X ε y * R ε y ^ 2) 1 - ETri ρ s τ (α ε) (cz ε) (β ε) ε
      - polZero (Atri ρ (α ε) (cz ε) (β ε)) 1) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨F0, hF0⟩ : ∃ F : ℝ, F = Fbt 2 0 := ⟨_, rfl⟩
  have hF00 : 0 ≤ F0 := by rw [hF0]; exact Fbt_nonneg 2 le_rfl
  -- the pieces of the bottom integrand
  let Bz : ℝ → ℝ → ℝ := fun ε u => (X ε u⁻¹ * R ε u⁻¹ ^ 2 - (Atri ρ (α ε) (cz ε) (β ε)).eval u⁻¹⁻¹)
    * u⁻¹ ^ ((1 : ℤ) - 1) * (u ^ 2)⁻¹
  let E1 : ℝ → ℝ → ℝ := fun ε u => ρ * α ε * (2 * τ) * (cz ε * (u ^ 0 * Fbt 2 (ε * u)) + β ε * (u ^ 3 * Fbt 2 (ε * u)))
  let E2 : ℝ → ℝ → ℝ := fun ε u => ρ * α ε * τ ^ 2 * (u ^ 0 * Fbt 2 (ε * u) ^ 2)
  let E3 : ℝ → ℝ → ℝ := fun ε u => ρ * s * ε * (β ε ^ 2 * (u ^ (5 + 1) * Sb (ε * u))
    - 2 * β ε * τ * (u ^ (2 + 1) * (Sb (ε * u) * Gb2 (ε * u))) + τ ^ 2 * (u ^ 0 * (Sb (ε * u) * Gb2 (ε * u) ^ 2)))
  let Rz : ℝ → ℝ → ℝ := fun ε u => Bz ε u - (E1 ε u + E2 ε u + E3 ε u)
  have hRest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → Rz ε u
      = ρ * α ε * (2 * (cz ε + β ε * u ^ 3 + τ * Fbt 2 (ε * u)) * KR ε u + KR ε u ^ 2)
        + ρ * s * ε * Sb (ε * u) * (2 * (cz ε + β ε * u ^ 3 + τ * Fbt 2 (ε * u)) * KR ε u + KR ε u ^ 2)
        + ρ * HX ε u * (cz ε + β ε * u ^ 3 + τ * Fbt 2 (ε * u) + KR ε u) ^ 2 := by
    filter_upwards [hXz, hRz, hcz] with ε hx hr hc' u hu
    have hu0 : 0 < u := by linarith
    have hX := hx u hu
    have hR := hr u hu
    show (X ε u⁻¹ * R ε u⁻¹ ^ 2 - (Atri ρ (α ε) (cz ε) (β ε)).eval u⁻¹⁻¹) * u⁻¹ ^ ((1 : ℤ) - 1) * (u ^ 2)⁻¹
        - (ρ * α ε * (2 * τ) * (cz ε * (u ^ 0 * Fbt 2 (ε * u)) + β ε * (u ^ 3 * Fbt 2 (ε * u)))
          + ρ * α ε * τ ^ 2 * (u ^ 0 * Fbt 2 (ε * u) ^ 2)
          + ρ * s * ε * (β ε ^ 2 * (u ^ (5 + 1) * Sb (ε * u))
            - 2 * β ε * τ * (u ^ (2 + 1) * (Sb (ε * u) * Gb2 (ε * u))) + τ ^ 2 * (u ^ 0 * (Sb (ε * u) * Gb2 (ε * u) ^ 2))))
        = _
    rw [hX, hR, inv_inv, show (1 : ℤ) - 1 = 0 by norm_num, zpow_zero]
    unfold Atri Gb2
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add]
    have hu2 : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hu0.ne')
    rw [hc']
    linear_combination (ρ * (α ε + s * ε * Sb (ε * u) + HX ε u)
      * (-τ * Fbt 2 0 + β ε * u ^ 3 + τ * Fbt 2 (ε * u) + KR ε u) ^ 2
      - ρ * α ε * (-τ * Fbt 2 0 + β ε * u ^ 3) ^ 2) * hu2
  -- bounds of the rest
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * |τ| * F0 + C := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → |cz ε + β ε * u ^ 3 + τ * Fbt 2 (ε * u)| ≤ B * u ^ 3 := by
    filter_upwards [hcz, hbd, hev] with ε hc' hb hε u hu
    have hu0 : 0 < u := by linarith
    have hεu : 0 ≤ ε * u := (mul_pos hε.1 hu0).le
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have hF := abs_Fbt_le 2 (by norm_num) hεu
    rw [← hF0] at hF
    rw [hc']
    have a1 := abs_add_le (-τ * Fbt 2 0 + β ε * u ^ 3) (τ * Fbt 2 (ε * u))
    have a2 := abs_add_le (-τ * Fbt 2 0) (β ε * u ^ 3)
    have a3 : |-τ * Fbt 2 0| = |τ| * F0 := by rw [abs_mul, abs_neg, abs_of_nonneg (Fbt_nonneg 2 le_rfl), hF0]
    have a4 : |β ε * u ^ 3| ≤ C * u ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 3)]
      exact mul_le_mul_of_nonneg_right hb.2 (by positivity)
    have a5 : |τ * Fbt 2 (ε * u)| ≤ |τ| * F0 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
    have a6 : |τ| * F0 ≤ |τ| * F0 * u ^ 3 := le_mul_of_one_le_right (by positivity) hu3
    rw [hB]
    nlinarith
  obtain ⟨Kr, hKr⟩ : ∃ K : ℝ, K = |ρ| * C * (2 * B + C) * C + |ρ| * |s| / (2 * π) * ((2 * B + C) * C)
      + |ρ| * C * (B + C) ^ 2 := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hRbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u, 1 ≤ u → |Rz ε u| ≤ Kr * (u ^ 6 * Real.exp (-(c * u))) := by
    filter_upwards [hRest, hP, hH, hK, hbd, hev] with ε hR hp hh hk hb hε u hu
    have hu0 : 0 < u := by linarith
    have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu
    have hu36 : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hu (by norm_num)
    have hE := Real.exp_pos (-(c * u))
    have hE1 : Real.exp (-(c * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpu := hp u hu
    have hKu := hk u hu
    have hHu := hh u hu
    have hK1 : |KR ε u| ≤ C := le_trans hKu (mul_le_of_le_one_right hC hE1)
    have hεS : ε ^ (2 - 1) * Sb (ε * u) ≤ 1 / (2 * π) := eps_Sb_le (le_refl 2) hε.1 hε.2.le hu
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hεS
    have hεS0 : 0 ≤ ε * Sb (ε * u) := mul_nonneg hε.1.le (Sb_pos (mul_pos hε.1 hu0)).le
    rw [hR u hu]
    set P := cz ε + β ε * u ^ 3 + τ * Fbt 2 (ε * u) with hPdef
    -- the common factor `2 P K + K²`
    have hQ : |2 * P * KR ε u + KR ε u ^ 2| ≤ (2 * B + C) * C * (u ^ 3 * Real.exp (-(c * u))) := by
      have b1 : |2 * P * KR ε u| ≤ 2 * (B * u ^ 3) * (C * Real.exp (-(c * u))) := by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpu (by norm_num)) hKu (abs_nonneg _) (by positivity)
      have b2 : |KR ε u ^ 2| ≤ C * (C * Real.exp (-(c * u))) := by
        rw [abs_pow, sq]
        exact mul_le_mul hK1 hKu (abs_nonneg _) hC
      have b3 : C * (C * Real.exp (-(c * u))) ≤ C * C * (u ^ 3 * Real.exp (-(c * u))) := by
        have := mul_le_mul_of_nonneg_left hu3 (by positivity : (0 : ℝ) ≤ C * C * Real.exp (-(c * u)))
        nlinarith
      have := abs_add_le (2 * P * KR ε u) (KR ε u ^ 2)
      nlinarith
    have hS2 : |(P + KR ε u) ^ 2| ≤ (B + C) ^ 2 * u ^ 6 := by
      have c1 : |P + KR ε u| ≤ (B + C) * u ^ 3 := by
        have := abs_add_le P (KR ε u)
        have : C ≤ C * u ^ 3 := le_mul_of_one_le_right hC hu3
        nlinarith
      rw [abs_pow]
      calc |P + KR ε u| ^ 2 ≤ ((B + C) * u ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) c1 2
        _ = (B + C) ^ 2 * u ^ 6 := by ring
    have t1 : |ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2)| ≤ |ρ| * C * ((2 * B + C) * C * (u ^ 6 * Real.exp (-(c * u)))) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)) (le_trans hQ ?_) (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu36 hE.le) (by positivity)
    have t2 : |ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2)|
        ≤ |ρ| * |s| / (2 * π) * ((2 * B + C) * C * (u ^ 6 * Real.exp (-(c * u)))) := by
      rw [show ρ * s * ε * Sb (ε * u) = (ρ * s) * (ε * Sb (ε * u)) by ring, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg hεS0]
      have := le_trans hQ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu36 hE.le) (by positivity))
      calc |ρ| * |s| * (ε * Sb (ε * u)) * |2 * P * KR ε u + KR ε u ^ 2|
          ≤ |ρ| * |s| * (1 / (2 * π)) * ((2 * B + C) * C * (u ^ 6 * Real.exp (-(c * u)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hεS (by positivity)) this (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have t3 : |ρ * HX ε u * (P + KR ε u) ^ 2| ≤ |ρ| * C * (B + C) ^ 2 * (u ^ 6 * Real.exp (-(c * u))) := by
      rw [abs_mul, abs_mul]
      calc |ρ| * |HX ε u| * |(P + KR ε u) ^ 2| ≤ |ρ| * (C * Real.exp (-(c * u))) * ((B + C) ^ 2 * u ^ 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hHu (abs_nonneg _)) hS2 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have := abs_add_le (ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2) + ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2))
      (ρ * HX ε u * (P + KR ε u) ^ 2)
    have := abs_add_le (ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2)) (ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2))
    rw [hKr]
    linarith
  have hKint : IntegrableOn (fun u : ℝ => Kr * (u ^ 6 * Real.exp (-(c * u)))) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_neg hc 6).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul Kr
  have hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (Rz ε) (Ioi 1) := by
    filter_upwards [hPP, hev] with ε hpp hε
    have hε0 : 0 < ε := hε.1
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Ioi 1) :=
      continuousOn_inv₀.mono (fun u hu => (lt_trans one_pos hu).ne')
    have hmaps : MapsTo (fun u : ℝ => u⁻¹) (Ioi 1) (Ioi 0) :=
      fun u hu => Set.mem_Ioi.mpr (inv_pos.mpr (lt_trans one_pos hu))
    have hF : ContinuousOn (fun u => X ε u⁻¹ * R ε u⁻¹ ^ 2) (Ioi 1) := hpp.1.comp hinv hmaps
    have hA : ContinuousOn (fun u : ℝ => (Atri ρ (α ε) (cz ε) (β ε)).eval u⁻¹⁻¹) (Ioi 1) :=
      (Polynomial.continuous _).comp_continuousOn (hinv.inv₀ (fun u hu => inv_ne_zero (lt_trans one_pos hu).ne'))
    have hz : ContinuousOn (fun u : ℝ => u⁻¹ ^ ((1 : ℤ) - 1)) (Ioi 1) :=
      ((continuousOn_zpow₀ ((1 : ℤ) - 1)).comp hinv (fun u hu => (inv_pos.mpr (lt_trans one_pos hu)).ne'))
    have hu2 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi 1) :=
      ((continuous_pow 2).continuousOn).inv₀ (fun u hu => pow_ne_zero 2 (lt_trans one_pos hu).ne')
    have hεu : MapsTo (fun u : ℝ => ε * u) (Ioi 1) (Ioi 0) :=
      fun u hu => Set.mem_Ioi.mpr (mul_pos hε0 (lt_trans one_pos hu))
    have hSc : ContinuousOn (fun u : ℝ => Sb (ε * u)) (Ioi 1) :=
      continuousOn_Sb.comp (continuousOn_const.mul continuousOn_id) hεu
    have hFc : ContinuousOn (fun u : ℝ => Fbt 2 (ε * u)) (Ioi 1) :=
      (continuousOn_Fbt 2 (by norm_num)).comp (continuousOn_const.mul continuousOn_id) hεu
    have hGc : ContinuousOn (fun u : ℝ => Gb2 (ε * u)) (Ioi 1) :=
      continuousOn_Gb2.comp (continuousOn_const.mul continuousOn_id) hεu
    have hp' : ∀ n : ℕ, ContinuousOn (fun u : ℝ => u ^ n) (Ioi 1) := fun n => (continuous_pow n).continuousOn
    exact (((hF.sub hA).mul hz).mul hu2).sub
      (((continuousOn_const.mul ((continuousOn_const.mul ((hp' 0).mul hFc)).add
        (continuousOn_const.mul ((hp' 3).mul hFc)))).add
        (continuousOn_const.mul ((hp' 0).mul (hFc.pow 2)))).add
        (continuousOn_const.mul (((continuousOn_const.mul ((hp' (5 + 1)).mul hSc)).sub
          (continuousOn_const.mul ((hp' (2 + 1)).mul (hSc.mul hGc)))).add
          (continuousOn_const.mul ((hp' 0).mul (hSc.mul (hGc.pow 2)))))))
  have hRint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (Rz ε) (Ioi 1) := by
    filter_upwards [hcont, hRbd] with ε hcε hbε
    refine Integrable.mono' hKint (hcε.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
    rw [Real.norm_eq_abs]
    exact hbε u (le_of_lt hu)
  -- the rest tends to `0`
  have hrest : Tendsto (fun ε => ∫ u in Ioi (1 : ℝ), Rz ε u) (𝓝[>] 0) (𝓝 0) := by
    have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (Rz ε) (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hcont] with ε hcε
      exact hcε.aestronglyMeasurable measurableSet_Ioi
    have hbd2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))),
        ‖Rz ε u‖ ≤ Kr * (u ^ 6 * Real.exp (-(c * u))) := by
      filter_upwards [hRbd] with ε hbε
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => by rw [Real.norm_eq_abs]; exact hbε u (le_of_lt hu))
    have hlim : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), Tendsto (fun ε => Rz ε u) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
      have hu1 : 1 ≤ u := le_of_lt hu
      have hu0 : 0 < u := by linarith
      -- `P + K → 0`
      have hFt : Tendsto (fun ε => Fbt 2 (ε * u)) (𝓝[>] 0) (𝓝 (Fbt 2 0)) := by
        have h1 : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝[≥] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h := ((continuous_mul_right u).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
            simpa using h
          · filter_upwards [self_mem_nhdsWithin] with ε hε
            exact Set.mem_Ici.mpr (mul_pos hε hu0).le
        exact (continuousWithinAt_Fbt 2 (by norm_num)).tendsto.comp h1
      have hPK : Tendsto (fun ε => -τ * Fbt 2 0 + β ε * u ^ 3 + τ * Fbt 2 (ε * u) + KR ε u) (𝓝[>] 0) (𝓝 0) := by
        have h := (((tendsto_const_nhds (x := -τ * Fbt 2 0)).add (hβ.mul_const (u ^ 3))).add
          (hFt.const_mul τ)).add (hKl u hu1)
        have e : -τ * Fbt 2 0 + 0 * u ^ 3 + τ * Fbt 2 0 + 0 = 0 := by ring
        rwa [e] at h
      obtain ⟨Ca, hCa⟩ : ∃ K : ℝ, K = (|ρ| * C + |ρ| * |s| / (2 * π)) * (2 * B * u ^ 3 + C) := ⟨_, rfl⟩
      have hg : Tendsto (fun ε => Ca * |KR ε u| + |ρ| * C
          * (-τ * Fbt 2 0 + β ε * u ^ 3 + τ * Fbt 2 (ε * u) + KR ε u) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := ((hKl u hu1).abs.const_mul Ca).add ((hPK.pow 2).const_mul (|ρ| * C))
        simpa using h
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hRest, hP, hH, hK, hbd, hev, hcz] with ε hR hp hh hk hb hε hc'
      have hpu := hp u hu1
      have hHu := hh u hu1
      have hKu := hk u hu1
      have hE1 : Real.exp (-(c * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hK1 : |KR ε u| ≤ C := le_trans hKu (mul_le_of_le_one_right hC hE1)
      have hH1 : |HX ε u| ≤ C := le_trans hHu (mul_le_of_le_one_right hC hE1)
      have hεS : ε ^ (2 - 1) * Sb (ε * u) ≤ 1 / (2 * π) := eps_Sb_le (le_refl 2) hε.1 hε.2.le hu1
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one] at hεS
      have hεS0 : 0 ≤ ε * Sb (ε * u) := mul_nonneg hε.1.le (Sb_pos (mul_pos hε.1 hu0)).le
      rw [Real.norm_eq_abs, hR u hu1]
      rw [hc'] at hpu ⊢
      set P := -τ * Fbt 2 0 + β ε * u ^ 3 + τ * Fbt 2 (ε * u) with hPdef
      have hQ : |2 * P * KR ε u + KR ε u ^ 2| ≤ (2 * B * u ^ 3 + C) * |KR ε u| := by
        have b1 : |2 * P * KR ε u| ≤ 2 * (B * u ^ 3) * |KR ε u| := by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpu (by norm_num)) (abs_nonneg _)
        have b2 : |KR ε u ^ 2| ≤ C * |KR ε u| := by
          rw [abs_pow, sq]
          exact mul_le_mul_of_nonneg_right hK1 (abs_nonneg _)
        have := abs_add_le (2 * P * KR ε u) (KR ε u ^ 2)
        nlinarith
      have t1 : |ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2)| ≤ |ρ| * C * ((2 * B * u ^ 3 + C) * |KR ε u|) := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)) hQ (abs_nonneg _) (by positivity)
      have t2 : |ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2)|
          ≤ |ρ| * |s| / (2 * π) * ((2 * B * u ^ 3 + C) * |KR ε u|) := by
        rw [show ρ * s * ε * Sb (ε * u) = (ρ * s) * (ε * Sb (ε * u)) by ring, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hεS0]
        calc |ρ| * |s| * (ε * Sb (ε * u)) * |2 * P * KR ε u + KR ε u ^ 2|
            ≤ |ρ| * |s| * (1 / (2 * π)) * ((2 * B * u ^ 3 + C) * |KR ε u|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hεS (by positivity)) hQ (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have t3 : |ρ * HX ε u * (P + KR ε u) ^ 2| ≤ |ρ| * C * (P + KR ε u) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH1 (abs_nonneg _)) (sq_nonneg _)
      have := abs_add_le (ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2) + ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2))
        (ρ * HX ε u * (P + KR ε u) ^ 2)
      have := abs_add_le (ρ * α ε * (2 * P * KR ε u + KR ε u ^ 2)) (ρ * s * ε * Sb (ε * u) * (2 * P * KR ε u + KR ε u ^ 2))
      rw [hCa]
      nlinarith
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd2 hKint hlim
    simpa using h
  -- the explicit pieces
  have iF2 : IntegrableOn (fun V : ℝ => V ^ 0 * Fbt 2 V ^ 2) (Ioi 0) := by
    have h := integral_Fbt2_sq
    have hb : IntegrableOn (fun V => Fbt 2 0 * (V ^ 0 * Fbt 2 V)) (Ioi 0) :=
      (integrableOn_pow_mul_Fbt 0 2 (by norm_num)).const_mul _
    refine Integrable.mono' hb ?_ (ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_))
    · exact (((continuous_pow 0).continuousOn).mul ((continuousOn_Fbt 2 (by norm_num)).pow 2)).aestronglyMeasurable
        measurableSet_Ioi
    · have hV0 : (0 : ℝ) ≤ V := le_of_lt hV
      have a1 := Fbt_nonneg 2 hV0
      have a2 := Fbt_le 2 (by norm_num) hV0
      rw [Real.norm_eq_abs, pow_zero, one_mul, one_mul, abs_of_nonneg (pow_nonneg a1 2)]
      nlinarith
  have iSG : IntegrableOn (fun V : ℝ => V ^ 0 * (Sb V * Gb2 V ^ 2)) (Ioi 0) := by
    refine integrableOn_Sb_Gb2_sq.congr_fun (fun V _ => ?_) measurableSet_Ioi
    ring
  have iSG3 : IntegrableOn (fun V : ℝ => V ^ (2 + 1) * (Sb V * Gb2 V)) (Ioi 0) := by
    refine (integrableOn_Sb_pow_Gb2 2).congr_fun (fun V _ => ?_) measurableSet_Ioi
    ring
  have vF2 : ∫ V in Ioi (0 : ℝ), V ^ 0 * Fbt 2 V ^ 2 = 2 * Jb 3 2 := by
    rw [← integral_Fbt2_sq]
    refine setIntegral_congr_fun measurableSet_Ioi (fun V _ => ?_)
    ring
  have vSG : ∫ V in Ioi (0 : ℝ), V ^ 0 * (Sb V * Gb2 V ^ 2) = Tb := by
    unfold Tb
    refine setIntegral_congr_fun measurableSet_Ioi (fun V _ => ?_)
    ring
  have vSG3 : ∫ V in Ioi (0 : ℝ), V ^ (2 + 1) * (Sb V * Gb2 V) = Fbt 2 0 * Fbt 3 0 - Jb 3 2 := by
    rw [← integral_Sb_pow3_Gb2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun V _ => ?_)
    ring
  have hEint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun u => E1 ε u + E2 ε u + E3 ε u) (Ioi 1) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have j1 := integrableOn_piece_F 0 2 (by norm_num) hε0
    have j2 := integrableOn_piece_F 3 2 (by norm_num) hε0
    have j3 := integrableOn_Ioi_one_scale (G := fun V => Fbt 2 V ^ 2) 0 hε0 (iF2.mono_set (Ioi_subset_Ioi hε0.le))
    have j4 := integrableOn_piece_S (5 + 1) hε0
    have j5 := integrableOn_Ioi_one_scale (G := fun V => Sb V * Gb2 V) (2 + 1) hε0 (iSG3.mono_set (Ioi_subset_Ioi hε0.le))
    have j6 := integrableOn_Ioi_one_scale (G := fun V => Sb V * Gb2 V ^ 2) 0 hε0 (iSG.mono_set (Ioi_subset_Ioi hε0.le))
    have k1 : IntegrableOn (E1 ε) (Ioi 1) := ((j1.const_mul (cz ε)).add (j2.const_mul (β ε))).const_mul _
    have k2 : IntegrableOn (E2 ε) (Ioi 1) := j3.const_mul _
    have k3 : IntegrableOn (E3 ε) (Ioi 1) :=
      ((((j4.const_mul (β ε ^ 2)).sub (j5.const_mul (2 * β ε * τ))).add (j6.const_mul (τ ^ 2)))).const_mul _
    exact (k1.add k2).add k3
  have hEeq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u) - ETri ρ s τ (α ε) (cz ε) (β ε) ε
      = -(ρ * α ε * (2 * τ) * cz ε * ((ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V) - Fbt 2 0)
        + ρ * α ε * (2 * τ) * β ε * ((ε ^ (3 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V))
        + ρ * α ε * τ ^ 2 * ((ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V ^ 2) - Fbt 2 0 ^ 2)
        + ρ * s * β ε ^ 2 * (ε * (ε ^ (5 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1))
        - ρ * s * (2 * β ε * τ) * (ε * (ε ^ (2 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V)))
        + ρ * s * τ ^ 2 * (ε * (ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * (Sb V * Gb2 V ^ 2)))) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεne : ε ≠ 0 := hε0.ne'
    have j1 := integrableOn_piece_F 0 2 (by norm_num) hε0
    have j2 := integrableOn_piece_F 3 2 (by norm_num) hε0
    have j3 := integrableOn_Ioi_one_scale (G := fun V => Fbt 2 V ^ 2) 0 hε0 (iF2.mono_set (Ioi_subset_Ioi hε0.le))
    have j4 := integrableOn_piece_S (5 + 1) hε0
    have j5 := integrableOn_Ioi_one_scale (G := fun V => Sb V * Gb2 V) (2 + 1) hε0 (iSG3.mono_set (Ioi_subset_Ioi hε0.le))
    have j6 := integrableOn_Ioi_one_scale (G := fun V => Sb V * Gb2 V ^ 2) 0 hε0 (iSG.mono_set (Ioi_subset_Ioi hε0.le))
    have k1 : IntegrableOn (E1 ε) (Ioi 1) := ((j1.const_mul (cz ε)).add (j2.const_mul (β ε))).const_mul _
    have k2 : IntegrableOn (E2 ε) (Ioi 1) := j3.const_mul _
    have k3 : IntegrableOn (E3 ε) (Ioi 1) :=
      ((((j4.const_mul (β ε ^ 2)).sub (j5.const_mul (2 * β ε * τ))).add (j6.const_mul (τ ^ 2)))).const_mul _
    have k12 : IntegrableOn (fun u => E1 ε u + E2 ε u) (Ioi 1) := k1.add k2
    rw [integral_add k12 k3, integral_add k1 k2]
    have j1' : IntegrableOn (fun u : ℝ => cz ε * (u ^ 0 * Fbt 2 (ε * u))) (Ioi 1) := j1.const_mul _
    have j2' : IntegrableOn (fun u : ℝ => β ε * (u ^ 3 * Fbt 2 (ε * u))) (Ioi 1) := j2.const_mul _
    have l1 : ∫ u in Ioi (1 : ℝ), E1 ε u = ρ * α ε * (2 * τ) * (cz ε * ((ε ^ (0 + 1))⁻¹ * (Fbt (0 + 1 + 2) 0
        / ((0 : ℕ) + 1 : ℝ) - (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V))) + β ε * ((ε ^ (3 + 1))⁻¹ * (Fbt (3 + 1 + 2) 0 / ((3 : ℕ) + 1 : ℝ) - (∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V)))) := by
      show ∫ u in Ioi (1 : ℝ), ρ * α ε * (2 * τ) * (cz ε * (u ^ 0 * Fbt 2 (ε * u)) + β ε * (u ^ 3 * Fbt 2 (ε * u))) = _
      rw [integral_const_mul, integral_add j1' j2', integral_const_mul, integral_const_mul,
        integral_piece_F 0 2 (by norm_num) hε0, integral_piece_F 3 2 (by norm_num) hε0]
    have l2 : ∫ u in Ioi (1 : ℝ), E2 ε u = ρ * α ε * τ ^ 2 * ((ε ^ (0 + 1))⁻¹ * (2 * Jb 3 2 - (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V ^ 2))) := by
      show ∫ u in Ioi (1 : ℝ), ρ * α ε * τ ^ 2 * (u ^ 0 * Fbt 2 (ε * u) ^ 2) = _
      rw [integral_const_mul, integral_Ioi_one_scale (fun V => Fbt 2 V ^ 2) 0 hε0, integral_Ioi_eq_sub hε0.le iF2, vF2]
    have j4' : IntegrableOn (fun u : ℝ => β ε ^ 2 * (u ^ (5 + 1) * Sb (ε * u))) (Ioi 1) := j4.const_mul _
    have j5' : IntegrableOn (fun u : ℝ => 2 * β ε * τ * (u ^ (2 + 1) * (Sb (ε * u) * Gb2 (ε * u)))) (Ioi 1) :=
      j5.const_mul _
    have j6' : IntegrableOn (fun u : ℝ => τ ^ 2 * (u ^ 0 * (Sb (ε * u) * Gb2 (ε * u) ^ 2))) (Ioi 1) := j6.const_mul _
    have l3 : ∫ u in Ioi (1 : ℝ), E3 ε u = ρ * s * ε * (β ε ^ 2 * ((ε ^ (5 + 1 + 1))⁻¹ * (Fbt (5 + 1) 0 - (∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1)))
        - 2 * β ε * τ * ((ε ^ (2 + 1 + 1))⁻¹ * ((Fbt 2 0 * Fbt 3 0 - Jb 3 2) - (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V))))
        + τ ^ 2 * ((ε ^ (0 + 1))⁻¹ * (Tb - (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * (Sb V * Gb2 V ^ 2))))) := by
      show ∫ u in Ioi (1 : ℝ), ρ * s * ε * (β ε ^ 2 * (u ^ (5 + 1) * Sb (ε * u))
          - 2 * β ε * τ * (u ^ (2 + 1) * (Sb (ε * u) * Gb2 (ε * u))) + τ ^ 2 * (u ^ 0 * (Sb (ε * u) * Gb2 (ε * u) ^ 2))) = _
      rw [integral_const_mul, integral_add (j4'.sub j5') j6', integral_sub j4' j5', integral_const_mul,
        integral_const_mul, integral_const_mul, integral_piece_S (5 + 1) hε0,
        integral_Ioi_one_scale (fun V => Sb V * Gb2 V) (2 + 1) hε0, integral_Ioi_eq_sub hε0.le iSG3, vSG3,
        integral_Ioi_one_scale (fun V => Sb V * Gb2 V ^ 2) 0 hε0, integral_Ioi_eq_sub hε0.le iSG, vSG]
    rw [l1, l2, l3]
    unfold ETri
    rw [show (0 + 1 + 2 : ℕ) = 3 from rfl, show (3 + 1 + 2 : ℕ) = 6 from rfl, show (5 + 1 : ℕ) = 6 from rfl]
    push_cast
    field_simp
    ring
  -- the cut-offs vanish
  have bdmul : ∀ (k x : ℝ → ℝ) (K : ℝ), (∀ᶠ ε in 𝓝[>] (0 : ℝ), |k ε| ≤ K) → Tendsto x (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun ε => k ε * x ε) (𝓝[>] 0) (𝓝 0) := by
    intro k x K hk hx
    have hg := hx.abs.const_mul K
    rw [abs_zero, mul_zero] at hg
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hk] with ε hkε
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hkε (abs_nonneg _)
  have hczb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |cz ε| ≤ |τ| * F0 := by
    filter_upwards [hcz] with ε hc'
    rw [hc', abs_mul, abs_neg, abs_of_nonneg (Fbt_nonneg 2 le_rfl), hF0]
  have hα : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |α ε| ≤ C := by
    filter_upwards [hbd] with ε hb
    exact hb.1
  have hpow4 : Tendsto (fun ε : ℝ => ε ^ (3 + 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow (3 + 1)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have a1 : Tendsto (fun ε => (ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V) - Fbt 2 0) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_avg_Fbt2.sub_const (Fbt 2 0)
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    simp only [pow_zero, one_mul, zero_add, pow_one]
  have a3 : Tendsto (fun ε => (ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V ^ 2) - Fbt 2 0 ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_avg_Fbt2_sq.sub_const (Fbt 2 0 ^ 2)
    rw [sub_self] at h
    refine h.congr' (Eventually.of_forall (fun ε => ?_))
    simp only [pow_zero, one_mul, zero_add, pow_one]
  -- cut-off 1
  have k1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * α ε * (2 * τ) * cz ε| ≤ |ρ| * C * (2 * |τ|) * (|τ| * F0) := by
    filter_upwards [hα, hczb] with ε h1 h2
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    have := abs_nonneg ρ
    have := abs_nonneg τ
    calc |ρ| * |α ε| * (2 * |τ|) * |cz ε| ≤ |ρ| * C * (2 * |τ|) * (|τ| * F0) := by gcongr
  have t1 : Tendsto (fun ε => ρ * α ε * (2 * τ) * cz ε * ((ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V) - Fbt 2 0)) (𝓝[>] 0) (𝓝 0) :=
    bdmul (fun ε => ρ * α ε * (2 * τ) * cz ε) _ _ k1 a1
  -- cut-off 3
  have k3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * α ε * τ ^ 2| ≤ |ρ| * C * τ ^ 2 := by
    filter_upwards [hα] with ε h1
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    have := abs_nonneg ρ
    calc |ρ| * |α ε| * τ ^ 2 ≤ |ρ| * C * τ ^ 2 := by gcongr
  have t3 : Tendsto (fun ε => ρ * α ε * τ ^ 2 * ((ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * Fbt 2 V ^ 2) - Fbt 2 0 ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    bdmul (fun ε => ρ * α ε * τ ^ 2) _ _ k3 a3
  -- cut-off 2
  have y2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(ε ^ (3 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V)| ≤ F0 / ((3 : ℕ) + 1 : ℝ) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have hb := abs_integral_Ioc_pow_le 3 hε0 hF00 (F := Fbt 2)
      (fun V hV _ => by rw [hF0]; exact abs_Fbt_le 2 (by norm_num) hV.le)
    have hpos : 0 < ε ^ (3 + 1) := pow_pos hε0 _
    rw [abs_mul, abs_inv, abs_of_pos hpos]
    calc (ε ^ (3 + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V)| ≤ (ε ^ (3 + 1))⁻¹ * (F0 * (ε ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
      _ = ((ε ^ (3 + 1))⁻¹ * ε ^ (3 + 1)) * (F0 / ((3 : ℕ) + 1 : ℝ)) := by ring
      _ = F0 / ((3 : ℕ) + 1 : ℝ) := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
  have k2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * α ε * (2 * τ)| ≤ |ρ| * C * (2 * |τ|) := by
    filter_upwards [hα] with ε h1
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    have := abs_nonneg ρ
    have := abs_nonneg τ
    calc |ρ| * |α ε| * (2 * |τ|) ≤ |ρ| * C * (2 * |τ|) := by gcongr
  have t2 : Tendsto (fun ε => ρ * α ε * (2 * τ) * β ε * ((ε ^ (3 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := bdmul (fun ε => (ε ^ (3 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 3 * Fbt 2 V)) β _ y2 hβ
    have h2 := bdmul (fun ε => ρ * α ε * (2 * τ)) _ _ k2 h1
    refine h2.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  -- cut-off 4
  have y4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * (ε ^ (5 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1)| ≤ 1 / (2 * π) / ((5 : ℕ) + 1 : ℝ) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have hb := abs_integral_Ioc_Sb_le 5 hε0 zero_le_one (F := fun _ => 1) (fun V _ _ => by simp)
    have hpos : 0 < ε ^ (5 + 1 + 1) := pow_pos hε0 _
    rw [abs_mul, abs_mul, abs_of_pos hε0, abs_inv, abs_of_pos hpos]
    calc ε * (ε ^ (5 + 1 + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1)|
        ≤ ε * (ε ^ (5 + 1 + 1))⁻¹ * (1 / (2 * π) * (ε ^ (5 + 1) / ((5 : ℕ) + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (ε * ε ^ (5 + 1)) * (ε ^ (5 + 1 + 1))⁻¹ * (1 / (2 * π) / ((5 : ℕ) + 1 : ℝ)) := by ring
      _ = 1 / (2 * π) / ((5 : ℕ) + 1 : ℝ) := by
          rw [show ε * ε ^ (5 + 1) = ε ^ (5 + 1 + 1) by ring, mul_inv_cancel₀ hpos.ne', one_mul]
  have k4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * s * β ε| ≤ |ρ| * |s| * C := by
    filter_upwards [hbd] with ε hb
    have h2 := hb.2
    rw [abs_mul, abs_mul]
    have := abs_nonneg ρ
    have := abs_nonneg s
    calc |ρ| * |s| * |β ε| ≤ |ρ| * |s| * C := by gcongr
  have t4 : Tendsto (fun ε => ρ * s * β ε ^ 2 * (ε * (ε ^ (5 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := bdmul (fun ε => ε * (ε ^ (5 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (5 + 1) * Sb V * 1)) β _ y4 hβ
    have h2 := bdmul (fun ε => ρ * s * β ε) _ _ k4 h1
    refine h2.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  -- cut-off 5
  have y5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * (ε ^ (2 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V))| ≤ 1 / (4 * π) / (2 * π) / ((2 : ℕ) + 1 : ℝ) := by
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have hG : ∀ V, 0 < V → V ≤ ε → |Gb2 V| ≤ ε ^ 2 / (4 * π) := by
      intro V hV hVe
      rw [abs_of_nonneg (Gb2_nonneg hV.le)]
      calc Gb2 V ≤ V ^ 2 / (4 * π) := Gb2_le hV
        _ ≤ ε ^ 2 / (4 * π) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hV.le hVe 2) (by positivity)
    have hb := abs_integral_Ioc_Sb_le 2 hε0 (by positivity) (F := Gb2) hG
    have e5 : (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V)) = ∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * Sb V * Gb2 V :=
      setIntegral_congr_fun measurableSet_Ioc (fun V _ => by ring)
    rw [← e5] at hb
    have hpos : 0 < ε ^ (2 + 1 + 1) := pow_pos hε0 _
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε.2.le
    have hM : (0 : ℝ) ≤ 1 / (4 * π) / (2 * π) / ((2 : ℕ) + 1 : ℝ) := by positivity
    rw [abs_mul, abs_mul, abs_of_pos hε0, abs_inv, abs_of_pos hpos]
    calc ε * (ε ^ (2 + 1 + 1))⁻¹ * |(∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V))|
        ≤ ε * (ε ^ (2 + 1 + 1))⁻¹ * (ε ^ 2 / (4 * π) / (2 * π) * (ε ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (ε * ε ^ (2 + 1)) * (ε ^ (2 + 1 + 1))⁻¹ * (1 / (4 * π) / (2 * π) / ((2 : ℕ) + 1 : ℝ) * ε ^ 2) := by
          ring
      _ = 1 / (4 * π) / (2 * π) / ((2 : ℕ) + 1 : ℝ) * ε ^ 2 := by
          rw [show ε * ε ^ (2 + 1) = ε ^ (2 + 1 + 1) by ring, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ 1 / (4 * π) / (2 * π) / ((2 : ℕ) + 1 : ℝ) := mul_le_of_le_one_right hM hε2
  have k5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * s * (2 * τ)| ≤ |ρ * s * (2 * τ)| :=
    Eventually.of_forall (fun _ => le_rfl)
  have t5 : Tendsto (fun ε => ρ * s * (2 * β ε * τ) * (ε * (ε ^ (2 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V)))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := bdmul (fun ε => ε * (ε ^ (2 + 1 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ (2 + 1) * (Sb V * Gb2 V))) β _ y5 hβ
    have h2 := bdmul (fun _ => ρ * s * (2 * τ)) _ _ k5 h1
    refine h2.congr' (Eventually.of_forall (fun ε => ?_))
    beta_reduce
    ring
  -- cut-off 6
  have x6 : Tendsto (fun ε => ε * (ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * (Sb V * Gb2 V ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have hg := (hpow4.div_const ((3 : ℕ) + 1 : ℝ)).const_mul (1 / (32 * π ^ 3))
    rw [zero_div, mul_zero] at hg
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hev] with ε hε
    have hε0 : 0 < ε := hε.1
    have e6 : (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * (Sb V * Gb2 V ^ 2)) = ∫ V in Ioc (0 : ℝ) ε, Sb V * Gb2 V ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioc (fun V _ => by ring)
    have hb := abs_cut_Sb_Gb2_sq hε0
    rw [← e6] at hb
    have e : ε * (ε ^ (0 + 1))⁻¹ = 1 := by rw [zero_add, pow_one, mul_inv_cancel₀ hε0.ne']
    rw [Real.norm_eq_abs, e, one_mul]
    exact hb
  have k6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ρ * s * τ ^ 2| ≤ |ρ * s * τ ^ 2| :=
    Eventually.of_forall (fun _ => le_rfl)
  have t6 : Tendsto (fun ε => ρ * s * τ ^ 2 * (ε * (ε ^ (0 + 1))⁻¹ * (∫ V in Ioc (0 : ℝ) ε, V ^ 0 * (Sb V * Gb2 V ^ 2)))) (𝓝[>] 0) (𝓝 0) :=
    bdmul (fun _ => ρ * s * τ ^ 2) _ _ k6 x6
  have hcut : Tendsto (fun ε => (∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u) - ETri ρ s τ (α ε) (cz ε) (β ε) ε)
      (𝓝[>] 0) (𝓝 0) := by
    have h := (((((t1.add t2).add t3).add t4).sub t5).add t6).neg
    rw [show -((0 : ℝ) + 0 + 0 + 0 - 0 + 0) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [hEeq] with ε he
    rw [he]
  -- assembly
  have hdecomp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Mstar (fun y => X ε y * R ε y ^ 2) 1 - ETri ρ s τ (α ε) (cz ε) (β ε) ε
      - polZero (Atri ρ (α ε) (cz ε) (β ε)) 1
      = (∫ y in Ioi (1 : ℝ), X ε y * R ε y ^ 2 * y ^ ((1 : ℤ) - 1))
        + ((∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u) - ETri ρ s τ (α ε) (cz ε) (β ε) ε)
        + (∫ u in Ioi (1 : ℝ), Rz ε u) := by
    filter_upwards [hPP, hRint, hEint] with ε hpp hri hei
    rw [hpp.Mstar_eq]
    unfold MsAB
    rw [polInf_zero]
    have htop' : ∫ y in Ioi (1 : ℝ), (X ε y * R ε y ^ 2 - (0 : Polynomial ℝ).eval y) * y ^ ((1 : ℤ) - 1)
        = ∫ y in Ioi (1 : ℝ), X ε y * R ε y ^ 2 * y ^ ((1 : ℤ) - 1) := by
      simp only [Polynomial.eval_zero, sub_zero]
    have hbot : ∫ y in Ioc (0 : ℝ) 1, (X ε y * R ε y ^ 2 - (Atri ρ (α ε) (cz ε) (β ε)).eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        = ∫ u in Ioi (1 : ℝ), Bz ε u := by
      rw [integral_Ioc_inv_gen _ one_pos, inv_one]
      try rfl
    have hsplit : ∫ u in Ioi (1 : ℝ), Bz ε u
        = (∫ u in Ioi (1 : ℝ), E1 ε u + E2 ε u + E3 ε u) + ∫ u in Ioi (1 : ℝ), Rz ε u := by
      rw [← integral_add hei hri]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      show Bz ε u = E1 ε u + E2 ε u + E3 ε u + (Bz ε u - (E1 ε u + E2 ε u + E3 ε u))
      ring
    rw [htop', hbot, hsplit]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hdecomp) ?_
  have h := (htop.add hcut).add hrest
  rw [show (0 : ℝ) + 0 + 0 = 0 by norm_num] at h
  exact h

end Tower.C6
