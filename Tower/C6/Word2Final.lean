import Mathlib
import Tower.C6.Word2Explicit

/-!
# Wave C6-L123: word 2, part 7 — the limit of word 2

The fL side of the anchor, word 2 (design v3).  The five pieces of the `Z`-integral are integrable, so
`M*(F, 0) - Mexp2(ε) = top + (three hard rests) + a₃ε⁻³∫₀^ε V²F̃₃ + ε⁻¹∫₀^ε g₃` (**`Mstar_sub_Mexp2`**) tends to `0`
(**`tendsto_Mstar_rest`**).  With `word2_split` and `tendsto_T1w2`, **`word2_limit`**: for
`W(s) = RI₃(lE₂(1/3-s), lO₃(1-3s), lO₅(1-3s))`,
`W(s) - [M₇/349920 s⁻⁴ - M₇/58320 s⁻³ - M₇/7290 s⁻² + (-J/108 + M₃/25920 + M₇/7776) s⁻¹] → J/18 - M₃/2160 + M₇/180`
with `M₃ = F̃₂(0)`, `M₇ = F̃₆(0)`, `J = J(2,3)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem bracket_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {Ka : ℝ}
    (hKa : |a5w (1 - ε)| ≤ Ka) {Z : ℝ} (hZ : 1 ≤ Z) :
    |cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z|
      ≤ (1 / 2 * |(bernoulli 4 : ℝ) / 4| + Fbt 3 0 + CKY) + Ka / 4 * Z ^ 4 := by
  have hpi := Real.pi_pos
  have hZ0 : 0 < Z := by linarith
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have hcz : |cz5 (1 - ε)| ≤ 1 / 2 * |(bernoulli 4 : ℝ) / 4| := by
    rw [cz5_eq hx0 hx1, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hF0 := Fbt_nonneg 3 (mul_pos hε0 hZ0).le
  have hF1 := Fbt_le 3 (by norm_num) (mul_pos hε0 hZ0).le
  have hK := abs_KY_le hε0 hε1.le hZ
  have he : Real.exp (-(π / 4 * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hC := CKY_nonneg
  have hKY : |KY ε Z| ≤ CKY := le_trans hK (by nlinarith)
  have hZ4 : 0 ≤ Z ^ 4 := by positivity
  have ha4 : |a5w (1 - ε) / 4 * Z ^ 4| ≤ Ka / 4 * Z ^ 4 := by
    rw [abs_mul, abs_div, abs_of_nonneg hZ4, show |(4 : ℝ)| = 4 by norm_num]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKa (by norm_num)) hZ4
  have h1 := abs_sub (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)) (KY ε Z)
  have h2 := abs_sub (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4) (Fbt 3 (ε * Z))
  have h3 := abs_add_le (cz5 (1 - ε)) (a5w (1 - ε) / 4 * Z ^ 4)
  rw [abs_of_nonneg hF0] at h2
  linarith

theorem integrableOn_q2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IntegrableOn (fun Z => -a3w (1 - ε) * Z ^ 2 * KY ε Z) (Ioi 1) := by
  have hpi := Real.pi_pos
  have hg := ((integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 4) 2).mono_set
    (Ioi_subset_Ioi zero_le_one)).const_mul (|a3w (1 - ε)| * CKY)
  have hc : ContinuousOn (fun Z => -a3w (1 - ε) * Z ^ 2 * KY ε Z) (Ioi 1) :=
    (continuousOn_const.mul (continuous_pow 2).continuousOn).mul (continuousOn_KY hε0 hε1.le)
  refine Integrable.mono' hg (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_))
  have hK := abs_KY_le hε0 hε1.le (le_of_lt hZ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
  calc |a3w (1 - ε)| * Z ^ 2 * |KY ε Z| ≤ |a3w (1 - ε)| * Z ^ 2 * (CKY * Real.exp (-(π / 4 * Z))) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by ring

theorem integrableOn_q3b {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IntegrableOn (fun Z => Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z) (Ioi 1) := by
  have hpi := Real.pi_pos
  have hg := ((integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 4) 1).mono_set
    (Ioi_subset_Ioi zero_le_one)).const_mul (ε / (2 * π) * CKY)
  have hS : ContinuousOn (fun Z : ℝ => Sb (ε * Z)) (Ioi 1) :=
    continuousOn_Sb.comp (continuousOn_const.mul continuousOn_id) (fun Z hZ => Set.mem_Ioi.mpr (mul_pos hε0 (lt_trans one_pos hZ)))
  have hc : ContinuousOn (fun Z => Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z) (Ioi 1) :=
    ((continuous_pow 2).continuousOn.mul (continuousOn_const.mul hS)).mul (continuousOn_KY hε0 hε1.le)
  refine Integrable.mono' hg (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_))
  have hZ1 : 1 ≤ Z := le_of_lt hZ
  have hZ0 : 0 < Z := by linarith
  have hεZ : 0 < ε * Z := mul_pos hε0 hZ0
  have hK := abs_KY_le hε0 hε1.le hZ1
  have hS1 := Sb_le hεZ
  have hS0 := (Sb_pos hεZ).le
  have hSS : ε ^ 2 * Sb (ε * Z) ≤ ε / (2 * π) * Z⁻¹ := by
    calc ε ^ 2 * Sb (ε * Z) ≤ ε ^ 2 * (1 / (2 * π * (ε * Z))) := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = ε / (2 * π) * Z⁻¹ := by
          have hεinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε0.ne'
          linear_combination (ε * (2 * π)⁻¹ * Z⁻¹) * hεinv
  have hZi : Z ^ 2 * Z⁻¹ = Z ^ 1 := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hZ0.ne', mul_one, pow_one]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2),
    abs_of_nonneg (mul_nonneg (by positivity) hS0)]
  calc Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * |KY ε Z| ≤ Z ^ 2 * (ε / (2 * π) * Z⁻¹) * (CKY * Real.exp (-(π / 4 * Z))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSS (by positivity)) hK (abs_nonneg _) (by positivity)
    _ = ε / (2 * π) * CKY * ((Z ^ 2 * Z⁻¹) * Real.exp (-(π / 4 * Z))) := by ring
    _ = _ := by rw [hZi]

theorem integrableOn_q4 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {Ka : ℝ} (hKa : |a5w (1 - ε)| ≤ Ka) :
    IntegrableOn (fun Z => -(Z ^ 2 * H3w ε Z * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)
      - KY ε Z))) (Ioi 1) := by
  have hpi := Real.pi_pos
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / 2 * |(bernoulli 4 : ℝ) / 4| + Fbt 3 0 + CKY := ⟨_, rfl⟩
  have h2 := (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 2) 2).mono_set (Ioi_subset_Ioi zero_le_one)
  have h6 := (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 2) 6).mono_set (Ioi_subset_Ioi zero_le_one)
  have hg := (h2.const_mul (C3K * R)).add (h6.const_mul (C3K * (Ka / 4)))
  have hH := (continuousOn_H3w hε0 (by linarith)).mono (Ioi_subset_Ioi zero_le_one)
  have hF : ContinuousOn (fun Z : ℝ => Fbt 3 (ε * Z)) (Ioi 1) :=
    (continuousOn_Fbt 3 (by norm_num)).comp (continuousOn_const.mul continuousOn_id)
      (fun Z hZ => Set.mem_Ioi.mpr (mul_pos hε0 (lt_trans one_pos hZ)))
  have hc : ContinuousOn (fun Z => -(Z ^ 2 * H3w ε Z
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) (Ioi 1) :=
    (((continuous_pow 2).continuousOn.mul hH).mul (((continuousOn_const.add
      (continuousOn_const.mul (continuous_pow 4).continuousOn)).sub hF).sub (continuousOn_KY hε0 hε1.le))).neg
  refine Integrable.mono' hg (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_))
  have hZ1 : 1 ≤ Z := le_of_lt hZ
  have hHb := abs_H3w_le hε0 hε1.le hZ1
  have hb := bracket_bound hε0 hε1 hKa hZ1
  rw [← hR] at hb
  have hC3 := C3K_nonneg
  rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
  show _ ≤ C3K * R * (Z ^ 2 * Real.exp (-(π / 2 * Z))) + C3K * (Ka / 4) * (Z ^ 6 * Real.exp (-(π / 2 * Z)))
  calc Z ^ 2 * |H3w ε Z| * |cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z|
      ≤ Z ^ 2 * (C3K * Real.exp (-(π / 2 * Z))) * (R + Ka / 4 * Z ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hHb (by positivity)) hb (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **`M*(F, 0) - Mexp2(ε)` as a sum of vanishing terms.** -/
theorem Mstar_sub_Mexp2 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {Ka : ℝ} (hKa : |a5w (1 - ε)| ≤ Ka) :
    Mstar (fun z => lO 3 (1 - ε) z * rp (lO 5 (1 - ε)) z) 0 - Mexp2 ε
      = (∫ y in Ioi 1, lO 3 (1 - ε) y * rp (lO 5 (1 - ε)) y * y⁻¹)
        + (∫ Z in Ioi 1, -a3w (1 - ε) * Z ^ 2 * KY ε Z)
        + (∫ Z in Ioi 1, Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z)
        + (∫ Z in Ioi 1, -(Z ^ 2 * H3w ε Z * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)
            - KY ε Z)))
        + a3w (1 - ε) * ε⁻¹ ^ 3 * (∫ V in Ioc (0 : ℝ) ε, V ^ 2 * Fbt 3 V)
        + ε⁻¹ * ∫ V in Ioc (0 : ℝ) ε, g3w ε V := by
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have i1 : IntegrableOn (fun Z => -a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z))) (Ioi 1) :=
    (integrableOn_q1 hε0).const_mul _
  have i2 := integrableOn_q2 hε0 hε1
  have i3 : IntegrableOn (fun Z => -(Z ^ 2 * (ε ^ 2 * Sb (ε * Z))
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)))) (Ioi 1) := (integrableOn_q3 hε0).neg
  have i3b := integrableOn_q3b hε0 hε1
  have i4 := integrableOn_q4 hε0 hε1 hKa
  have i12 : IntegrableOn (fun Z => -a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z)) + -a3w (1 - ε) * Z ^ 2 * KY ε Z)
      (Ioi 1) := i1.add i2
  have i123 : IntegrableOn (fun Z => -a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z)) + -a3w (1 - ε) * Z ^ 2 * KY ε Z
      + -(Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)))) (Ioi 1) :=
    i12.add i3
  have i1234 : IntegrableOn (fun Z => -a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z)) + -a3w (1 - ε) * Z ^ 2 * KY ε Z
      + -(Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)))
      + Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z) (Ioi 1) := i123.add i3b
  have hZI : ∫ Z in Ioi (1 : ℝ), (lO 3 (1 - ε) Z⁻¹ * rp (lO 5 (1 - ε)) Z⁻¹
        - a3w (1 - ε) * Z ^ 3 * (a5w (1 - ε) / 4 * Z ^ 4 + cz5 (1 - ε))) * Z⁻¹
      = ∫ Z in Ioi (1 : ℝ), (-a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z)) + -a3w (1 - ε) * Z ^ 2 * KY ε Z
        + -(Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)))
        + Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z
        + -(Z ^ 2 * H3w ε Z * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    rw [w2_integrand hε0 hε1.le (le_of_lt hZ)]
    unfold H3w
    ring
  have hq1 : ∫ Z in Ioi (1 : ℝ), -a3w (1 - ε) * (Z ^ 2 * Fbt 3 (ε * Z))
      = -a3w (1 - ε) * (ε⁻¹ ^ 3 * ((Fbt 6 0 / 3) - ∫ V in Ioc (0 : ℝ) ε, V ^ 2 * Fbt 3 V)) := by
    rw [integral_const_mul, integral_q1 hε0, integral_Ioi_eps (integrableOn_pow_mul_Fbt 2 3 (by norm_num)) hε0.le,
      integral_pow_mul_Fbt 2 3 (by norm_num)]
    norm_num
  have hq3 : ∫ Z in Ioi (1 : ℝ), -(Z ^ 2 * (ε ^ 2 * Sb (ε * Z))
        * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)))
      = -(ε⁻¹ * ((cz5 (1 - ε) * Fbt 2 0 + a5w (1 - ε) / 4 * ε⁻¹ ^ 4 * Fbt 6 0 - Jb 2 3)
          - ∫ V in Ioc (0 : ℝ) ε, g3w ε V)) := by
    rw [integral_neg, integral_q3 hε0, integral_Ioi_eps (integrableOn_g3w ε) hε0.le, integral_g3w]
  rw [Mstar_w2 hx0 hx1, hZI, integral_add i1234 i4, integral_add i123 i3b, integral_add i12 i3,
    integral_add i1 i2, hq1, hq3]
  unfold Mexp2
  ring

theorem tendsto_a5w_bound : ∃ Ka, ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), |a5w (1 - ε)| ≤ Ka := by
  obtain ⟨Ka, hKa⟩ : ∃ K, ∀ x ∈ Icc (1 / 2 : ℝ) 1, ‖a5w x‖ ≤ K := by
    have hcont : ContinuousOn a5w (Icc (1 / 2 : ℝ) 1) := by
      unfold a5w
      exact (continuous_const.mul ((continuous_bernoulliFun' 5).div_const _)).continuousOn
    exact isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨Ka, fun ε hε => ?_⟩
  have := hKa (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rwa [Real.norm_eq_abs] at this

/-- **`M*(F, 0) - Mexp2(ε) → 0`**. -/
theorem tendsto_Mstar_rest :
    Tendsto (fun ε : ℝ => Mstar (fun z => lO 3 (1 - ε) z * rp (lO 5 (1 - ε)) z) 0 - Mexp2 ε) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨Ka, hKa⟩ := tendsto_a5w_bound
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  -- the top part, in ε
  have hTop : Tendsto (fun ε : ℝ => ∫ y in Ioi 1, lO 3 (1 - ε) y * rp (lO 5 (1 - ε)) y * y⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun ε : ℝ => ε / 3) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := ((continuous_id.div_const (3 : ℝ)).tendsto 0)
        simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Set.mem_Ioi.mpr (div_pos (show (0 : ℝ) < ε from hε) (by norm_num))
    have h := tendsto_top_w2.comp hm
    refine h.congr (fun ε => ?_)
    show (∫ y in Ioi 1, lO 3 (1 - 3 * (ε / 3)) y * rp (lO 5 (1 - 3 * (ε / 3))) y * y⁻¹)
      = ∫ y in Ioi 1, lO 3 (1 - ε) y * rp (lO 5 (1 - ε)) y * y⁻¹
    rw [show 3 * (ε / 3) = ε by ring]
  -- the small parts
  have hs1 : Tendsto (fun ε : ℝ => a3w (1 - ε) * ε⁻¹ ^ 3 * (∫ V in Ioc (0 : ℝ) ε, V ^ 2 * Fbt 3 V))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => |a3w (1 - ε)| * (Fbt 3 0 / 3)) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_a3w_one_sub.abs.mul_const (Fbt 3 0 / 3)
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with ε hε
    have hb := abs_small1 hε.1
    have hinv : ε⁻¹ ^ 3 * ε ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hε.1.ne', one_pow]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by have := hε.1; positivity : (0 : ℝ) ≤ ε⁻¹ ^ 3)]
    calc |a3w (1 - ε)| * ε⁻¹ ^ 3 * |∫ V in Ioc (0 : ℝ) ε, V ^ 2 * Fbt 3 V|
        ≤ |a3w (1 - ε)| * ε⁻¹ ^ 3 * (Fbt 3 0 * (ε ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left hb (by have := hε.1; positivity)
      _ = |a3w (1 - ε)| * (Fbt 3 0 / 3) * (ε⁻¹ ^ 3 * ε ^ 3) := by ring
      _ = _ := by rw [hinv, mul_one]
  have hs3 : Tendsto (fun ε : ℝ => ε⁻¹ * ∫ V in Ioc (0 : ℝ) ε, g3w ε V) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 : Tendsto (fun ε : ℝ => ((1 / 2 * |(bernoulli 4 : ℝ) / 4|) + Fbt 3 0) * (ε / (4 * π))
        + Ka / 4 * (ε / (12 * π))) (𝓝[>] 0) (𝓝 0) := by
      have h := ((hid.div_const (4 * π)).const_mul ((1 / 2 * |(bernoulli 4 : ℝ) / 4|) + Fbt 3 0)).add
        ((hid.div_const (12 * π)).const_mul (Ka / 4))
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with ε hε
    have hε0 := hε.1
    have hx0 : 0 < 1 - ε := by linarith [hε.2]
    have hx1 : 1 - ε < 1 := by linarith [hε.1]
    have hb := abs_small3 hε0
    have hcz : |cz5 (1 - ε)| ≤ 1 / 2 * |(bernoulli 4 : ℝ) / 4| := by
      rw [cz5_eq hx0 hx1, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hε.1, hε.2]
    have ha : |a5w (1 - ε) / 4 * ε⁻¹ ^ 4| * ε ^ 6 = |a5w (1 - ε)| / 4 * ε ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε⁻¹ ^ 4), show |(4 : ℝ)| = 4 by norm_num]
      have hinv : ε⁻¹ ^ 4 * ε ^ 4 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hε0.ne', one_pow]
      linear_combination (|a5w (1 - ε)| / 4 * ε ^ 2) * hinv
    have hεi : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε0.ne'
    have hF0 := Fbt_nonneg 3 (le_refl (0 : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε0.le)]
    calc ε⁻¹ * |∫ V in Ioc (0 : ℝ) ε, g3w ε V|
        ≤ ε⁻¹ * ((|cz5 (1 - ε)| + Fbt 3 0) * (ε ^ 2 / (4 * π))
          + |a5w (1 - ε) / 4 * ε⁻¹ ^ 4| * (ε ^ 6 / (12 * π))) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hε0.le)
      _ = (|cz5 (1 - ε)| + Fbt 3 0) * (ε / (4 * π)) * (ε⁻¹ * ε)
          + (|a5w (1 - ε) / 4 * ε⁻¹ ^ 4| * ε ^ 6) * (ε⁻¹ / (12 * π)) := by ring
      _ = (|cz5 (1 - ε)| + Fbt 3 0) * (ε / (4 * π)) * (ε⁻¹ * ε)
          + |a5w (1 - ε)| / 4 * (ε / (12 * π)) * (ε⁻¹ * ε) := by
          rw [ha]
          ring
      _ ≤ _ := by
          rw [hεi, mul_one, mul_one]
          have h4 : 0 ≤ ε / (4 * π) := by positivity
          have h12 : 0 ≤ ε / (12 * π) := by positivity
          have hKa' := hKa ε hε
          nlinarith
  have hsum := ((((hTop.add tendsto_P2).add tendsto_P3b).add tendsto_P4).add hs1).add hs3
  simp only [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with ε hε
  exact (Mstar_sub_Mexp2 hε.1 hε.2 (hKa ε hε)).symm


theorem bernoulliFun_two_poly' (x : ℝ) : bernoulliFun 2 x = x ^ 2 - x + 1 / 6 := by
  have c0 : Nat.choose 2 0 = 1 := by decide
  have c1 : Nat.choose 2 1 = 2 := by decide
  have c2 : Nat.choose 2 2 = 1 := by decide
  first
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero,
        bernoulli_one, bernoulli_two_q, c0, c1, c2]; ring1)
    | (norm_num [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero,
        bernoulli_one, bernoulli_two_q, c0, c1, c2]; done)
    | (simp [bernoulliFun, Polynomial.bernoulli_def, Finset.sum_range_succ, Finset.sum_range_zero, bernoulli_zero,
        bernoulli_one, bernoulli_two_q, c0, c1, c2]; push_cast; ring1)

/-- The singular part of word 2 (per unit word): `M₃ = F̃₂(0)`, `M₇ = F̃₆(0)`, `J = J(2,3)`. -/
noncomputable def Sing2 (s : ℝ) : ℝ :=
  Fbt 6 0 / 349920 * s⁻¹ ^ 4 - Fbt 6 0 / 58320 * s⁻¹ ^ 3 - Fbt 6 0 / 7290 * s⁻¹ ^ 2
    + (-Jb 2 3 / 108 + Fbt 2 0 / 25920 + Fbt 6 0 / 7776) * s⁻¹

/-- The constant term of word 2 (per unit word). -/
noncomputable def c2w : ℝ := Jb 2 3 / 18 - Fbt 2 0 / 2160 + Fbt 6 0 / 180

/-- The polynomial remainder of word 2. -/
noncomputable def P2w (s : ℝ) : ℝ :=
  s * (60480 * Jb 2 3 + 1512 * Fbt 2 0 * s + 252 * Fbt 2 0 - 11088 * Fbt 6 0 * s - 1176 * Fbt 6 0
    + 2834352 * s ^ 9 - 2834352 * s ^ 8 + 446148 * s ^ 7 + 437400 * s ^ 6 - 197802 * s ^ 5 + 28026 * s ^ 4
    - 2538 * s ^ 3 + 738 * s ^ 2 - 129 * s + 7) / 362880

theorem word2_poly {s : ℝ} (hs : 0 < s) (hs1 : s < 1 / 3) :
    -cE2 (1 / 3 - s) * Mexp2 (3 * s) - Sing2 s - c2w = P2w s := by
  have hx0 : 0 < 1 - 3 * s := by linarith
  have hx1 : 1 - 3 * s < 1 := by linarith
  have hs0 : s ≠ 0 := hs.ne'
  have e2 : ((-1 : ℝ) ^ (2 / 2)) = -1 := by norm_num
  have e3 : ((-1 : ℝ) ^ ((3 - 1) / 2)) = -1 := by norm_num
  have e5 : ((-1 : ℝ) ^ ((5 - 1) / 2)) = 1 := by norm_num
  have n2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have n3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have n5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have hb4 : ((bernoulli 4 : ℚ) : ℝ) = -1 / 30 := by rw [bernoulli_four_q]; norm_num
  unfold Mexp2 cE2 Sing2 c2w P2w a3w a5w
  rw [cz5_eq hx0 hx1, bernoulliFun_two_poly', bernoulliFun_three_poly, bernoulliFun_five_poly, hb4]
  simp only [e2, e3, e5, n2, n3, n5]
  field_simp
  ring

/-- **The limit of word 2.** -/
theorem word2_limit :
    Tendsto (fun s : ℝ => RI3 (lE 2 (1 / 3 - s)) (lO 3 (1 - 3 * s)) (lO 5 (1 - 3 * s)) - Sing2 s)
      (𝓝[>] 0) (𝓝 c2w) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 3
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (show (0 : ℝ) < s from hs))
  have hR := tendsto_Mstar_rest.comp h3
  have hcE : Tendsto (fun s : ℝ => cE2 (1 / 3 - s)) (𝓝[>] 0) (𝓝 (cE2 (1 / 3 - 0))) := by
    have hc : Continuous (fun s : ℝ => cE2 (1 / 3 - s)) := by
      unfold cE2
      exact continuous_const.mul (((continuous_bernoulliFun' 2).comp
        (by fun_prop : Continuous fun s : ℝ => 1 / 3 - s)).div_const _)
    exact (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hP : Tendsto P2w (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous P2w := by unfold P2w; fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have e : P2w 0 = 0 := by unfold P2w; ring
    rwa [e] at h
  have hsum := (tendsto_T1w2.sub (hcE.mul hR)).add hP
  rw [mul_zero, sub_zero, add_zero] at hsum
  have hfin : Tendsto (fun s : ℝ => RI3 (lE 2 (1 / 3 - s)) (lO 3 (1 - 3 * s)) (lO 5 (1 - 3 * s)) - Sing2 s - c2w)
      (𝓝[>] 0) (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [hev] with s hs
    have hs0 := hs.1
    have ht0 : 0 < 1 / 3 - s := by linarith [hs.2]
    have ht1 : 1 / 3 - s < 1 := by linarith [hs.1]
    have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
    have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
    have hW := word2_split ht0 ht1 hx0 hx1
    have hpoly := word2_poly hs0 (by linarith [hs.2])
    have hW' : RI3 (lE 2 (1 / 3 - s)) (lO 3 (1 - 3 * s)) (lO 5 (1 - 3 * s))
        = T1w2 s - cE2 (1 / 3 - s) * Mstar (fun z => lO 3 (1 - 3 * s) z * rp (lO 5 (1 - 3 * s)) z) 0 := hW
    show T1w2 s - cE2 (1 / 3 - s) * (Mstar (fun z => lO 3 (1 - 3 * s) z * rp (lO 5 (1 - 3 * s)) z) 0
      - Mexp2 (3 * s)) + P2w s = _
    rw [hW']
    linear_combination (-1 : ℝ) * hpoly
  have h := hfin.add_const c2w
  simp only [zero_add, sub_add_cancel] at h
  exact h

end Tower.C6
