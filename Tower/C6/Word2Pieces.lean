import Mathlib
import Tower.C6.Word2Zframe
import Tower.C6.AnchorBern

/-!
# Wave C6-L121: word 2, part 5 — the hard rests vanish

The fL side of the anchor, word 2 (design v3, A3/A4).  With `H₃(ε,Z) = hTp₃(ε,Z) - hT₃(1-ε,Z)` (`H3w`) and
`K_Y(ε,Z) = ∫_Z^∞ u³ H₅(ε,u) du`:

* **`abs_KY_le`**: `|K_Y(ε,Z)| ≤ C e^{-πZ/4}` (`Z ≥ 1`, `0 < ε ≤ 1/2`); `K_Y` and `H₃` are continuous in `Z`
  (through `K_Y = c₅ + a₅Z⁴/4 - rp(lO₅)(1/Z) - F̃₃(εZ)` and `lO3_inv`); `H₃(ε,Z) → 0` as `ε → 0`;
* the three hard-rest pieces of the `Z`-integral of word 2,
  `∫₁^∞ -a₃Z²K_Y`, `∫₁^∞ Z²ε²S(εZ)K_Y` and `∫₁^∞ -Z²H₃(c₅ + a₅Z⁴/4 - F̃₃(εZ) - K_Y)`,
  are integrable and tend to `0` as `ε → 0⁺` (**`tendsto_P2`**, **`tendsto_P3b`**, **`tendsto_P4`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `H₃(ε, Z) = hTp₃(ε, Z) - hT₃(1-ε, Z)`. -/
noncomputable def H3w (ε Z : ℝ) : ℝ := hTp 3 ε Z - hT 3 (1 - ε) Z

/-- The tower constant of the `H₅` bound. -/
noncomputable def C5K : ℝ := 2 ^ (5 - 1) * (hT 5 1 (1 / 2) + hT 5 (1 / 2) (1 / 2))

/-- The tower constant of the `H₃` bound. -/
noncomputable def C3K : ℝ := 2 ^ (3 - 1) * (hT 3 1 (1 / 2) + hT 3 (1 / 2) (1 / 2))

/-- The constant of the `K_Y` bound. -/
noncomputable def CKY : ℝ := C5K * ((2 / (π / 2)) ^ 3 * (Nat.factorial 3 : ℝ)) * (4 / π)

theorem C5K_nonneg : 0 ≤ C5K := by
  unfold C5K
  have := hT_nonneg 5 one_pos (1 / 2)
  have := hT_nonneg 5 (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
  positivity

theorem C3K_nonneg : 0 ≤ C3K := by
  unfold C3K
  have := hT_nonneg 3 one_pos (1 / 2)
  have := hT_nonneg 3 (by norm_num : (0 : ℝ) < 1 / 2) (1 / 2)
  positivity

theorem CKY_nonneg : 0 ≤ CKY := by
  unfold CKY
  have := C5K_nonneg
  have := Real.pi_pos
  positivity

/-- **`|K_Y(ε, Z)| ≤ C e^{-πZ/4}`**. -/
theorem abs_KY_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    |KY ε Z| ≤ CKY * Real.exp (-(π / 4 * Z)) := by
  have hpi := Real.pi_pos
  have hc : -(π / 4) < 0 := by linarith
  have hC5 := C5K_nonneg
  have hg : IntegrableOn (fun u : ℝ => C5K * ((2 / (π / 2)) ^ 3 * (Nat.factorial 3 : ℝ))
      * Real.exp (-(π / 4) * u)) (Ioi Z) :=
    (integrableOn_exp_mul_Ioi hc Z).const_mul _
  unfold KY
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    have hu1 : 1 ≤ u := le_trans hZ (le_of_lt hu)
    have hu0 : 0 ≤ u := by linarith
    have hb := abs_H_le 5 hε0 hε1 hu1
    have hpe := pow_mul_exp_neg_le 3 (by positivity : (0 : ℝ) < π / 2) hu0
    have he : Real.exp (-(π / 2 / 2 * u)) = Real.exp (-(π / 4) * u) := by
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0 3)]
    calc u ^ 3 * |hTp 5 ε u - hT 5 (1 - ε) u| ≤ u ^ 3 * (C5K * Real.exp (-(π / 2 * u))) := by
          unfold C5K
          exact mul_le_mul_of_nonneg_left hb (pow_nonneg hu0 3)
      _ = C5K * (u ^ 3 * Real.exp (-(π / 2 * u))) := by ring
      _ ≤ C5K * ((2 / (π / 2)) ^ 3 * (Nat.factorial 3 : ℝ) * Real.exp (-(π / 2 / 2 * u))) :=
          mul_le_mul_of_nonneg_left hpe hC5
      _ = C5K * ((2 / (π / 2)) ^ 3 * (Nat.factorial 3 : ℝ)) * Real.exp (-(π / 4) * u) := by
          rw [he]
          ring
  · rw [integral_const_mul, integral_exp_mul_Ioi hc Z, neg_div_neg_eq]
    unfold CKY
    have e : Real.exp (-(π / 4) * Z) = Real.exp (-(π / 4 * Z)) := by
      congr 1
      ring
    rw [e]
    ring

theorem KY_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    KY ε Z = cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - rp (lO 5 (1 - ε)) Z⁻¹ - Fbt 3 (ε * Z) := by
  have h1 := rp_lO5_inv hε0 (by linarith) hZ
  have h2 := IY_split hε0 hε1 hZ
  linarith

theorem continuousOn_KY {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ContinuousOn (KY ε) (Ioi 1) := by
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have h5 := (isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1).continuousOn
  have hrp : ContinuousOn (rp (lO 5 (1 - ε))) (Ioi 0) :=
    fun y hy => (hasDerivAt_rp h5 hy).continuousAt.continuousWithinAt
  have hrpi : ContinuousOn (fun Z : ℝ => rp (lO 5 (1 - ε)) Z⁻¹) (Ioi 1) :=
    hrp.comp (continuousOn_inv₀.mono (fun Z hZ => (ne_of_gt (lt_trans one_pos hZ) : Z ≠ 0)))
      (fun Z hZ => Set.mem_Ioi.mpr (inv_pos.mpr (lt_trans one_pos hZ)))
  have hF : ContinuousOn (fun Z : ℝ => Fbt 3 (ε * Z)) (Ioi 1) :=
    (continuousOn_Fbt 3 (by norm_num)).comp (continuousOn_const.mul continuousOn_id)
      (fun Z hZ => Set.mem_Ioi.mpr (mul_pos hε0 (lt_trans one_pos hZ)))
  have hc : ContinuousOn (fun Z : ℝ => cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - rp (lO 5 (1 - ε)) Z⁻¹
      - Fbt 3 (ε * Z)) (Ioi 1) :=
    ((continuousOn_const.add (continuousOn_const.mul (continuous_pow 4).continuousOn)).sub hrpi).sub hF
  exact hc.congr (fun Z hZ => KY_eq hε0 hε1 (le_of_lt hZ))

theorem H3w_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    H3w ε Z = (a3w (1 - ε) * Z ^ 3 - lO 3 (1 - ε) Z⁻¹) * (Z ^ 3)⁻¹ - ε ^ 2 * Sb (ε * Z) := by
  have h := lO3_inv hε0 hε1 hZ
  have hinv : Z ^ 3 * (Z ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hZ 3).ne'
  unfold H3w
  rw [h]
  linear_combination (-(ε ^ 2 * Sb (ε * Z) + (hTp 3 ε Z - hT 3 (1 - ε) Z))) * hinv

theorem continuousOn_H3w {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : ContinuousOn (H3w ε) (Ioi 0) := by
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have h3 := (isPP_lO (k := 3) (by norm_num) (by decide) hx0 hx1).continuousOn
  have hl : ContinuousOn (fun Z : ℝ => lO 3 (1 - ε) Z⁻¹) (Ioi 0) :=
    h3.comp (continuousOn_inv₀.mono (fun Z hZ => (ne_of_gt hZ : Z ≠ 0))) (fun Z hZ => Set.mem_Ioi.mpr (inv_pos.mpr hZ))
  have hS : ContinuousOn (fun Z : ℝ => Sb (ε * Z)) (Ioi 0) :=
    continuousOn_Sb.comp (continuousOn_const.mul continuousOn_id) (fun Z hZ => Set.mem_Ioi.mpr (mul_pos hε0 hZ))
  have hi3 : ContinuousOn (fun Z : ℝ => (Z ^ 3)⁻¹) (Ioi 0) :=
    ((continuous_pow 3).continuousOn).inv₀ (fun Z hZ => (pow_pos hZ 3).ne')
  have hc : ContinuousOn (fun Z : ℝ => (a3w (1 - ε) * Z ^ 3 - lO 3 (1 - ε) Z⁻¹) * (Z ^ 3)⁻¹
      - ε ^ 2 * Sb (ε * Z)) (Ioi 0) :=
    (((continuousOn_const.mul (continuous_pow 3).continuousOn).sub hl).mul hi3).sub (continuousOn_const.mul hS)
  exact hc.congr (fun Z hZ => H3w_eq hε0 hε1 hZ)

theorem abs_H3w_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    |H3w ε Z| ≤ C3K * Real.exp (-(π / 2 * Z)) := by
  unfold H3w C3K
  exact abs_H_le 3 hε0 hε1 hZ

theorem tendsto_H3w {Z : ℝ} (hZ : 0 < Z) : Tendsto (fun ε => H3w ε Z) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_hTp 3 hZ).sub (tendsto_hT_one_sub 3 hZ)
  rw [sub_self] at h
  exact h

theorem tendsto_a3w_one_sub : Tendsto (fun ε : ℝ => a3w (1 - ε)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ => a3w (1 - ε)) := by
    unfold a3w
    exact continuous_const.mul (((continuous_bernoulliFun' 3).comp
      (by fun_prop : Continuous fun ε : ℝ => 1 - ε)).div_const _)
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have e : a3w (1 - 0) = 0 := by
    unfold a3w
    rw [sub_zero, bernoulliFun_three_poly]
    norm_num
  rwa [e] at h

/-- The second piece: `-a₃ Z² K_Y`. -/
theorem tendsto_P2 :
    Tendsto (fun ε : ℝ => ∫ Z in Ioi 1, -a3w (1 - ε) * Z ^ 2 * KY ε Z) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hint : IntegrableOn (fun Z : ℝ => Z ^ 2 * Real.exp (-(π / 4 * Z))) (Ioi 1) :=
    (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 4) 2).mono_set (Ioi_subset_Ioi zero_le_one)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ Z in Ioi (1 : ℝ), Z ^ 2 * Real.exp (-(π / 4 * Z)) := ⟨_, rfl⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have h1 : Tendsto (fun ε : ℝ => |a3w (1 - ε)| * CKY * I) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_a3w_one_sub.abs.mul_const CKY).mul_const I
    simpa using h
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hev] with ε hε
  have hg : IntegrableOn (fun Z : ℝ => |a3w (1 - ε)| * CKY * (Z ^ 2 * Real.exp (-(π / 4 * Z)))) (Ioi 1) :=
    hint.const_mul _
  calc ‖∫ Z in Ioi 1, -a3w (1 - ε) * Z ^ 2 * KY ε Z‖
      ≤ ∫ Z in Ioi (1 : ℝ), |a3w (1 - ε)| * CKY * (Z ^ 2 * Real.exp (-(π / 4 * Z))) := by
        refine norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_))
        have hZ1 : 1 ≤ Z := le_of_lt hZ
        have hK := abs_KY_le hε.1 hε.2.le hZ1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
        calc |a3w (1 - ε)| * Z ^ 2 * |KY ε Z| ≤ |a3w (1 - ε)| * Z ^ 2 * (CKY * Real.exp (-(π / 4 * Z))) :=
              mul_le_mul_of_nonneg_left hK (by positivity)
          _ = _ := by ring
    _ = |a3w (1 - ε)| * CKY * I := by rw [integral_const_mul, ← hI]

/-- The `K_Y` part of the third piece: `Z² ε² S(εZ) K_Y`. -/
theorem tendsto_P3b :
    Tendsto (fun ε : ℝ => ∫ Z in Ioi 1, Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hint : IntegrableOn (fun Z : ℝ => Z ^ 1 * Real.exp (-(π / 4 * Z))) (Ioi 1) :=
    (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 4) 1).mono_set (Ioi_subset_Ioi zero_le_one)
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ Z in Ioi (1 : ℝ), Z ^ 1 * Real.exp (-(π / 4 * Z)) := ⟨_, rfl⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have h1 : Tendsto (fun ε : ℝ => ε / (2 * π) * CKY * I) (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).div_const (2 * π)).mul_const CKY
    have h2 := h.mul_const I
    simpa using h2
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hev] with ε hε
  have hg : IntegrableOn (fun Z : ℝ => ε / (2 * π) * CKY * (Z ^ 1 * Real.exp (-(π / 4 * Z)))) (Ioi 1) :=
    hint.const_mul _
  calc ‖∫ Z in Ioi 1, Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * KY ε Z‖
      ≤ ∫ Z in Ioi (1 : ℝ), ε / (2 * π) * CKY * (Z ^ 1 * Real.exp (-(π / 4 * Z))) := by
        refine norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_))
        have hZ1 : 1 ≤ Z := le_of_lt hZ
        have hZ0 : 0 < Z := by linarith
        have hεZ : 0 < ε * Z := mul_pos hε.1 hZ0
        have hK := abs_KY_le hε.1 hε.2.le hZ1
        have hS := Sb_le hεZ
        have hS0 := (Sb_pos hεZ).le
        have hSS : ε ^ 2 * Sb (ε * Z) ≤ ε / (2 * π) * Z⁻¹ := by
          calc ε ^ 2 * Sb (ε * Z) ≤ ε ^ 2 * (1 / (2 * π * (ε * Z))) :=
                mul_le_mul_of_nonneg_left hS (by positivity)
            _ = ε / (2 * π) * Z⁻¹ := by
                have hεinv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.1.ne'
                linear_combination (ε * (2 * π)⁻¹ * Z⁻¹) * hεinv
        have hZi : Z ^ 2 * Z⁻¹ = Z ^ 1 := by
          rw [pow_two, mul_assoc, mul_inv_cancel₀ hZ0.ne', mul_one, pow_one]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2),
          abs_of_nonneg (mul_nonneg (by positivity) hS0)]
        calc Z ^ 2 * (ε ^ 2 * Sb (ε * Z)) * |KY ε Z|
            ≤ Z ^ 2 * (ε / (2 * π) * Z⁻¹) * (CKY * Real.exp (-(π / 4 * Z))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hSS (by positivity)) hK (abs_nonneg _)
                (by have := hε.1; positivity)
          _ = ε / (2 * π) * CKY * ((Z ^ 2 * Z⁻¹) * Real.exp (-(π / 4 * Z))) := by ring
          _ = _ := by rw [hZi]
    _ = ε / (2 * π) * CKY * I := by rw [integral_const_mul, ← hI]

/-- The fourth piece: `-Z² H₃ (c₅ + a₅Z⁴/4 - F̃₃(εZ) - K_Y)`. -/
theorem tendsto_P4 :
    Tendsto (fun ε : ℝ => ∫ Z in Ioi 1,
      -(Z ^ 2 * H3w ε Z * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  obtain ⟨Ka, hKa⟩ : ∃ K, ∀ x ∈ Icc (1 / 2 : ℝ) 1, ‖a5w x‖ ≤ K := by
    have hcont : ContinuousOn a5w (Icc (1 / 2 : ℝ) 1) := by
      unfold a5w
      exact (continuous_const.mul ((continuous_bernoulliFun' 5).div_const _)).continuousOn
    exact isCompact_Icc.exists_bound_of_continuousOn hcont
  set Kc : ℝ := 1 / 2 * |(bernoulli 4 : ℝ) / 4| with hKc
  set R : ℝ := Kc + Fbt 3 0 + CKY with hR
  have hKa0 : 0 ≤ Ka := le_trans (norm_nonneg _) (hKa 1 ⟨by norm_num, le_rfl⟩)
  have hR0 : 0 ≤ R := by
    rw [hR, hKc]
    have := Fbt_nonneg 3 (le_refl (0 : ℝ))
    have := CKY_nonneg
    positivity
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  -- the uniform bound of the bracket
  have hbr : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∀ Z : ℝ, 1 ≤ Z →
      |cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z| ≤ R + Ka / 4 * Z ^ 4 := by
    intro ε hε Z hZ
    have hZ0 : 0 < Z := by linarith
    have hx0 : 0 < 1 - ε := by linarith [hε.2]
    have hx1 : 1 - ε < 1 := by linarith [hε.1]
    have hcz : |cz5 (1 - ε)| ≤ Kc := by
      rw [cz5_eq hx0 hx1, abs_mul, hKc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [hε.1, hε.2]
    have ha : |a5w (1 - ε)| ≤ Ka := by
      have := hKa (1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
      rwa [Real.norm_eq_abs] at this
    have hF0 := Fbt_nonneg 3 (mul_pos hε.1 hZ0).le
    have hF1 := Fbt_le 3 (by norm_num) (mul_pos hε.1 hZ0).le
    have hK := abs_KY_le hε.1 hε.2.le hZ
    have he : Real.exp (-(π / 4 * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hKY : |KY ε Z| ≤ CKY := le_trans hK (by have := CKY_nonneg; nlinarith)
    have hZ4 : 0 ≤ Z ^ 4 := by positivity
    have ha4 : |a5w (1 - ε) / 4 * Z ^ 4| ≤ Ka / 4 * Z ^ 4 := by
      rw [abs_mul, abs_div, abs_of_nonneg hZ4, show |(4 : ℝ)| = 4 by norm_num]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hZ4
    calc |cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z|
        ≤ |cz5 (1 - ε)| + |a5w (1 - ε) / 4 * Z ^ 4| + |Fbt 3 (ε * Z)| + |KY ε Z| := by
          have h1 := abs_sub (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z)) (KY ε Z)
          have h2 := abs_sub (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4) (Fbt 3 (ε * Z))
          have h3 := abs_add_le (cz5 (1 - ε)) (a5w (1 - ε) / 4 * Z ^ 4)
          linarith
      _ ≤ Kc + Ka / 4 * Z ^ 4 + Fbt 3 0 + CKY := by
          rw [abs_of_nonneg hF0]
          linarith
      _ = R + Ka / 4 * Z ^ 4 := by rw [hR]; ring
  have hbint : Integrable (fun Z : ℝ => C3K * R * (Z ^ 2 * Real.exp (-(π / 2 * Z)))
      + C3K * (Ka / 4) * (Z ^ 6 * Real.exp (-(π / 2 * Z)))) (volume.restrict (Ioi 1)) := by
    have h2 := (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 2) 2).mono_set
      (Ioi_subset_Ioi zero_le_one)
    have h6 := (integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 2) 6).mono_set
      (Ioi_subset_Ioi zero_le_one)
    exact (h2.const_mul (C3K * R)).add (h6.const_mul (C3K * (Ka / 4)))
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun Z => -(Z ^ 2 * H3w ε Z
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) (volume.restrict (Ioi 1)) := by
    filter_upwards [hev] with ε hε
    have hH := (continuousOn_H3w hε.1 (by linarith [hε.2])).mono (Ioi_subset_Ioi zero_le_one)
    have hK := continuousOn_KY hε.1 hε.2.le
    have hF : ContinuousOn (fun Z : ℝ => Fbt 3 (ε * Z)) (Ioi 1) :=
      (continuousOn_Fbt 3 (by norm_num)).comp (continuousOn_const.mul continuousOn_id)
        (fun Z hZ => Set.mem_Ioi.mpr (mul_pos hε.1 (lt_trans one_pos hZ)))
    have hc : ContinuousOn (fun Z => -(Z ^ 2 * H3w ε Z
        * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) (Ioi 1) :=
      (((continuous_pow 2).continuousOn.mul hH).mul (((continuousOn_const.add
        (continuousOn_const.mul (continuous_pow 4).continuousOn)).sub hF).sub hK)).neg
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hbnd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ Z ∂(volume.restrict (Ioi 1)), ‖-(Z ^ 2 * H3w ε Z
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))‖
      ≤ C3K * R * (Z ^ 2 * Real.exp (-(π / 2 * Z))) + C3K * (Ka / 4) * (Z ^ 6 * Real.exp (-(π / 2 * Z))) := by
    filter_upwards [hev] with ε hε
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_)
    have hZ1 : 1 ≤ Z := le_of_lt hZ
    have hH := abs_H3w_le hε.1 hε.2.le hZ1
    have hb := hbr ε hε Z hZ1
    have hC3 := C3K_nonneg
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
    calc Z ^ 2 * |H3w ε Z| * |cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z|
        ≤ Z ^ 2 * (C3K * Real.exp (-(π / 2 * Z))) * (R + Ka / 4 * Z ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlim : ∀ᵐ Z ∂(volume.restrict (Ioi 1)), Tendsto (fun ε : ℝ => -(Z ^ 2 * H3w ε Z
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z))) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_)
    have hZ1 : 1 ≤ Z := le_of_lt hZ
    have hZ0 : 0 < Z := by linarith
    have h1 : Tendsto (fun ε : ℝ => Z ^ 2 * |H3w ε Z| * (R + Ka / 4 * Z ^ 4)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((tendsto_H3w hZ0).abs.const_mul (Z ^ 2)).mul_const (R + Ka / 4 * Z ^ 4)
      simpa using h
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with ε hε
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
    exact mul_le_mul_of_nonneg_left (hbr ε hε Z hZ1) (by positivity)
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 1))
    (fun Z : ℝ => C3K * R * (Z ^ 2 * Real.exp (-(π / 2 * Z))) + C3K * (Ka / 4) * (Z ^ 6 * Real.exp (-(π / 2 * Z))))
    hmeas hbnd hbint hlim
  rw [integral_zero] at hD
  exact hD

end Tower.C6
