import Mathlib
import Tower.C6.RIoneEven

/-!
# Wave C6-L131: the jump of `RI₁(lE₄)` at the cusp

For `0 < ε < 1`, with the σ-forms of `lE₄(1-ε)` (`lE_soft`) and of `lE₄(0)` (`lE_four_zero_rem`) and `y = 1/Z` on `(0,1]`,
`RI₁(lE₄(1-ε)) - RI₁(lE₄(0)) = ∫₁^∞ (lE₄(1-ε) - lE₄(0)) - (B₄(1-ε)/4 + 1/120)/3 + ∫₁^∞ Z² Q_ε(Z) dZ`,
`Q_ε = 2 lc₄(0,·) - hT₄(1-ε,·) - ε³ S(ε·) - hTp₄(ε,·)` (**`RI1_lE4_jump_formula`**).  As `ε → 0⁺` the first pieces tend to `0`
(dominated convergence; `hT₄(1-ε) → hT₄(1) = lc₄(0)`, `hTp₄(ε) → hT₄(1)`) and the Bose piece is `∫_ε^∞ V² S = F̃₂(ε) → F̃₂(0)`
(**`tendsto_RI1_jump`**).  The left side does not depend on `ε` (`RI1_lE_const`), so **`RI1_lE4_jump`**:
`RI₁(lE₄(x)) - RI₁(lE₄(0)) = -F̃₂(0) = -M₃` for every `x ∈ (0,1)`, and `M₃ = 2ζ(3)/(2π)³` (**`Fbt_two_zero`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem lc_one_eq_zero (k : ℕ) (y : ℝ) : lc k 1 y = lc k 0 y := by
  unfold lc
  refine tsum_congr (fun p => ?_)
  have h : Real.cos (2 * π * ((p.1 : ℝ) + 1) * 1) = 1 := by
    rw [mul_one, show 2 * π * ((p.1 : ℝ) + 1) = ((p.1 + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi _
  rw [h, mul_zero, Real.cos_zero]

theorem lE_one_eq_zero (k : ℕ) (y : ℝ) : lE k 1 y = lE k 0 y := by
  unfold lE
  rw [lc_one_eq_zero]

theorem lc_zero_eq_hT_one (k : ℕ) (Z : ℝ) : lc k 0 Z = hT k 1 Z := by
  rw [hT_one_eq]
  unfold lc ew
  refine tsum_congr (fun p => ?_)
  rw [mul_zero, Real.cos_zero, mul_one]

theorem Fbt_two_zero : Fbt 2 0 = (2 : ℝ) / (2 * π) ^ 3 * zr 3 := by
  have h := mellin_Sb 2 (by norm_num)
  unfold Fbt
  rw [h]
  norm_num

theorem integral_Sb_scale_two {ε : ℝ} (hε0 : 0 < ε) :
    ∫ u in Ioi (1 : ℝ), u ^ 2 * (ε ^ 3 * Sb (ε * u)) = Fbt 2 ε := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ => v ^ 2 * Sb v) 1 hε0
  have e : ∀ u : ℝ, u ^ 2 * (ε ^ 3 * Sb (ε * u)) = ε * ((ε * u) ^ 2 * Sb (ε * u)) := fun u => by ring
  simp_rw [e]
  rw [integral_const_mul, h, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]
  rfl

theorem integrableOn_Sb_scale_two {ε : ℝ} (hε0 : 0 < ε) :
    IntegrableOn (fun u => u ^ 2 * (ε ^ 3 * Sb (ε * u))) (Ioi 1) := by
  have h0 : IntegrableOn (fun v : ℝ => v ^ 2 * Sb v) (Ioi (ε * 1)) :=
    integrableOn_pow_mul_Sb_Ioi 2 (by simpa using hε0)
  have h : IntegrableOn (fun u : ℝ => (ε * u) ^ 2 * Sb (ε * u)) (Ioi 1) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => v ^ 2 * Sb v) 1 hε0).mpr h0
  have h2 : Integrable (fun u : ℝ => ε * ((ε * u) ^ 2 * Sb (ε * u))) (volume.restrict (Ioi (1 : ℝ))) :=
    Integrable.const_mul h ε
  refine IntegrableOn.congr_fun h2 (fun u _ => ?_) measurableSet_Ioi
  ring

/-! ### Continuity of the towers on `[1, ∞)` -/

theorem continuousOn_hT_Ici (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : ContinuousOn (fun Z => hT k x Z) (Ici 1) := by
  unfold hT
  refine continuousOn_tsum (fun p => (by fun_prop : Continuous fun Z : ℝ => ((p.2 : ℝ) + x) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z))).continuousOn)
    (summable_hT_term k hx0 hx1 one_pos) (fun p Z hZ => ?_)
  have hZ1 : (1 : ℝ) ≤ Z := hZ
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ ((p.2 : ℝ) + x) ^ (k - 1) := pow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
  have : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by have := Real.pi_pos; positivity
  nlinarith

theorem continuousOn_hTp_Ici (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ContinuousOn (fun Z => hTp k x Z) (Ici 1) := by
  unfold hTp
  refine continuousOn_tsum (fun p => (by fun_prop : Continuous fun Z : ℝ => ((p.2 : ℝ) + 1 + x) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) * Z))).continuousOn)
    (summable_hTp_term k hx0 hx1 one_pos) (fun p Z hZ => ?_)
  have hZ1 : (1 : ℝ) ≤ Z := hZ
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ ((p.2 : ℝ) + 1 + x) ^ (k - 1) := pow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
  have : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1 + x) := by have := Real.pi_pos; positivity
  nlinarith

/-! ### The tower difference `Z² (2 lc₄(0,·) - hT₄(1-ε,·) - hTp₄(ε,·))` -/

theorem continuousOn_tower_diff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ContinuousOn (fun Z => Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) (Ici 1) := by
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε ≤ 1 := by linarith
  have hl : ContinuousOn (fun Z => lc 4 0 Z) (Ici 1) :=
    (continuousOn_lc (k := 4) (by norm_num) 0).mono (Ici_subset_Ioi.mpr one_pos)
  exact (continuous_pow 2).continuousOn.mul (((continuousOn_const.mul hl).sub
    (continuousOn_hT_Ici 4 hx0 hx1)).sub (continuousOn_hTp_Ici 4 hε0 (by linarith)))

theorem tower_diff_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ1 : 1 ≤ Z) :
    ‖Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)‖
      ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * (Z ^ 2 * Real.exp (-(π / 2 * Z))) := by
  have hpi := Real.pi_pos
  have hZ0 : 0 < Z := by linarith
  have hC10 : 0 ≤ hT 4 1 (1 / 2) := hT_nonneg 4 one_pos _
  have hC20 : 0 ≤ hT 4 (1 / 2) (1 / 2) := hT_nonneg 4 (by norm_num) _
  have hA := hT_le 4 (x := 1) one_pos le_rfl hZ1
  have hB := hT_le 4 (x := 1 / 2) (by norm_num) (by norm_num) hZ1
  have h8 : (2 : ℝ) ^ (4 - 1) = 8 := by norm_num
  have h1' := hT_one_sub_le 4 hε0.le hε1 hZ0
  have h2' := hTp_le 4 hε0.le (by linarith) hZ0
  rw [h8] at h1' h2'
  have hn1 := hT_nonneg 4 (by linarith : (0 : ℝ) < 1 - ε) Z
  have hn2 := hTp_nonneg 4 hε0.le Z
  have hn3 := hT_nonneg 4 one_pos Z
  have hE : 0 ≤ Real.exp (-(π / 2 * Z)) := (Real.exp_pos _).le
  have e1 : Real.exp (-(π * 1 * Z)) ≤ Real.exp (-(π / 2 * Z)) := Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (-(π * (1 / 2) * Z)) = Real.exp (-(π / 2 * Z)) := by congr 1; ring
  rw [e2] at hB
  have pA := mul_le_mul_of_nonneg_left e1 hC10
  have q1 := mul_nonneg hC10 hE
  have q2 := mul_nonneg hC20 hE
  have hq : |2 * hT 4 1 Z - hT 4 (1 - ε) Z - hTp 4 ε Z|
      ≤ 10 * hT 4 1 (1 / 2) * Real.exp (-(π / 2 * Z)) + 8 * hT 4 (1 / 2) (1 / 2) * Real.exp (-(π / 2 * Z)) := by
    rw [abs_le]
    constructor <;> linarith
  rw [lc_zero_eq_hT_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 2)]
  calc Z ^ 2 * |2 * hT 4 1 Z - hT 4 (1 - ε) Z - hTp 4 ε Z|
      ≤ Z ^ 2 * (10 * hT 4 1 (1 / 2) * Real.exp (-(π / 2 * Z))
        + 8 * hT 4 (1 / 2) (1 / 2) * Real.exp (-(π / 2 * Z))) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * (Z ^ 2 * Real.exp (-(π / 2 * Z))) := by ring

theorem integrable_tower_dom :
    Integrable (fun Z : ℝ => (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * (Z ^ 2 * Real.exp (-(π / 2 * Z))))
      (volume.restrict (Ioi (1 : ℝ))) := by
  have hc : (0 : ℝ) < π / 2 := by have := Real.pi_pos; positivity
  have h0 : Integrable (fun Z : ℝ => Z ^ 2 * Real.exp (-(π / 2 * Z))) (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_pow_mul_exp_neg hc 2).mono_set (Ioi_subset_Ioi zero_le_one)
  exact h0.const_mul _

theorem integrableOn_tower_diff {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IntegrableOn (fun Z => Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) (Ioi 1) :=
  Integrable.mono' integrable_tower_dom
    (((continuousOn_tower_diff hε0 hε1).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => tower_diff_bound hε0 hε1 (le_of_lt hZ)))

/-! ### The formula -/

theorem RI1_lE4_jump_formula {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    RI1 (lE 4 (1 - ε)) - RI1 (lE 4 0)
      = (∫ y in Ioi 1, (lE 4 (1 - ε) y - lE 4 0 y)) - (bernoulliFun 4 (1 - ε) / 4 - (-1 / 120)) / 3
        + ∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - ε ^ 3 * Sb (ε * Z) - hTp 4 ε Z) := by
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have hf : IsPP (lE 4 (1 - ε)) (Polynomial.C (bernoulliFun 4 (1 - ε) / 4) * Polynomial.X ^ 4)
      (Polynomial.C (-1 / 120)) := by
    have h := isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1
    rw [bernoulli_four_div] at h
    convert h using 3
    norm_num
  have hf0 := isPP_lE_four_zero
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (bernoulliFun 4 (1 - ε) / 4) (k := 4) (by norm_num)
  obtain ⟨d0, d1⟩ := coeff_CX_pow_zero_one (-1 / 120 : ℝ) (k := 4) (by norm_num)
  rw [RI1_eq hf c0 c1, RI1_eq hf0 d0 d1]
  unfold czero cinf
  rw [intA_CXpow (bernoulliFun 4 (1 - ε) / 4) (m := 4) (by norm_num), intA_CXpow (-1 / 120 : ℝ) (m := 4) (by norm_num)]
  -- the top halves
  have hT1 : (∫ t in Ioi 1, rinf (lE 4 (1 - ε)) (Polynomial.C (-1 / 120)) t)
      - (∫ t in Ioi 1, rinf (lE 4 0) (Polynomial.C (-1 / 120)) t)
      = ∫ y in Ioi 1, (lE 4 (1 - ε) y - lE 4 0 y) := by
    rw [← integral_sub hf.integrableOn_rinf hf0.integrableOn_rinf]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [rinf]
    ring
  -- the bottom halves
  have hB1 : (∫ t in (0 : ℝ)..1, rzero (lE 4 (1 - ε)) (Polynomial.C (bernoulliFun 4 (1 - ε) / 4) * Polynomial.X ^ 4) t)
      - (∫ t in (0 : ℝ)..1, rzero (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4) t)
      = ∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - ε ^ 3 * Sb (ε * Z) - hTp 4 ε Z) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_sub hf.integrableOn_rzero hf0.integrableOn_rzero,
      integral_Ioc_inv_gen _ one_pos, inv_one]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have hune : u ≠ 0 := hu0.ne'
    have hs := lE_soft (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hε0 hε1 (inv_pos.mpr hu0)
    have hz := lE_four_zero_rem (inv_pos.mpr hu0)
    rw [one_div, inv_inv] at hs
    rw [inv_inv] at hz
    have hz' : lE 4 0 u⁻¹ = (-1 / 120) * u ^ 4 - 2 * u ^ 4 * lc 4 0 u := by linarith
    simp only [rzero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_inv]
    have e1 : ((-1 : ℝ)) ^ (4 / 2) = 1 := by norm_num
    have e2 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have e3 : ε ^ (4 - 1) = ε ^ 3 := by norm_num
    rw [hs, hz', e1, e2, e3]
    field_simp
    ring
  have hev : ∀ c : ℝ, (Polynomial.C c * Polynomial.X ^ (4 - 1)).eval 1 = c := by intro c; simp
  have hIB : ∀ c : ℝ, (intB (Polynomial.C c)).eval 1 = c := by intro c; rw [intB_C]; simp
  rw [hev, hev, hIB]
  try simp only [Nat.cast_ofNat]
  linear_combination hT1 + hB1

/-! ### The limit -/

theorem tendsto_RI1_jump :
    Tendsto (fun ε : ℝ => (∫ y in Ioi 1, (lE 4 (1 - ε) y - lE 4 0 y)) - (bernoulliFun 4 (1 - ε) / 4 - (-1 / 120)) / 3
        + ∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - ε ^ 3 * Sb (ε * Z) - hTp 4 ε Z))
      (𝓝[>] 0) (𝓝 (-Fbt 2 0)) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have h1 : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => 1 - ε) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  -- (a) the top difference
  have ha : Tendsto (fun ε : ℝ => ∫ y in Ioi 1, (lE 4 (1 - ε) y - lE 4 0 y)) (𝓝[>] 0) (𝓝 0) := by
    have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun y => lE 4 (1 - ε) y - lE 4 0 y)
        (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hev] with ε hε
      have hx0 : 0 < 1 - ε := by linarith [hε.2]
      have hx1 : 1 - ε < 1 := by linarith [hε.1]
      have hc1 : ContinuousOn (lE 4 (1 - ε)) (Ioi 0) :=
        (isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1).continuousOn
      have hc2 : ContinuousOn (lE 4 0) (Ioi 0) := isPP_lE_four_zero.continuousOn
      exact ((hc1.sub hc2).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
        ‖lE 4 (1 - ε) y - lE 4 0 y‖ ≤ 4 * lcA 4 * Real.exp (-(π * y)) := by
      filter_upwards [hev] with ε hε
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy1 : 1 ≤ y := le_of_lt hy
      obtain ⟨b1l, b1u⟩ := abs_le.mp (abs_lc_le 4 (1 - ε) hy1)
      obtain ⟨b2l, b2u⟩ := abs_le.mp (abs_lc_le 4 0 hy1)
      have hd : lE 4 (1 - ε) y - lE 4 0 y = 2 * (lc 4 0 y - lc 4 (1 - ε) y) := by unfold lE; ring
      rw [Real.norm_eq_abs, hd, abs_le]
      constructor <;> linarith
    have hint : Integrable (fun y : ℝ => 4 * lcA 4 * Real.exp (-(π * y))) (volume.restrict (Ioi (1 : ℝ))) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-π * y)) (volume.restrict (Ioi (1 : ℝ))) :=
        exp_neg_integrableOn_Ioi 1 hpi
      refine (h0.const_mul (4 * lcA 4)).congr (ae_of_all _ (fun y => ?_))
      simp only [neg_mul]
    have hlim : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))),
        Tendsto (fun ε => lE 4 (1 - ε) y - lE 4 0 y) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : (0 : ℝ) < y := lt_trans one_pos hy
      have hc := ((continuous_lE_x 4 (by norm_num) hy0).tendsto 1).comp h1
      have h := hc.sub_const (lE 4 0 y)
      rw [lE_one_eq_zero, sub_self] at h
      exact h
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hlim
    simpa using h
  -- (b) the polynomial
  have hb : Tendsto (fun ε : ℝ => (bernoulliFun 4 (1 - ε) / 4 - (-1 / 120)) / 3) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => (bernoulliFun 4 (1 - ε) / 4 - (-1 / 120)) / 3) :=
      ((((continuous_bernoulliFun' 4).comp (by fun_prop : Continuous fun ε : ℝ => 1 - ε)).div_const 4).sub
        continuous_const).div_const 3
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have e : (bernoulliFun 4 (1 - 0) / 4 - (-1 / 120)) / 3 = (0 : ℝ) := by
      rw [sub_zero, bernoulliFun_four_poly]
      norm_num
    rwa [e] at h
  -- (c) the towers
  have hc : Tendsto (fun ε : ℝ => ∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z))
      (𝓝[>] 0) (𝓝 0) := by
    have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
        (fun Z => Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hev] with ε hε
      exact ((continuousOn_tower_diff hε.1 hε.2.le).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi
    have hbd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ Z ∂(volume.restrict (Ioi (1 : ℝ))),
        ‖Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)‖
          ≤ (10 * hT 4 1 (1 / 2) + 8 * hT 4 (1 / 2) (1 / 2)) * (Z ^ 2 * Real.exp (-(π / 2 * Z))) := by
      filter_upwards [hev] with ε hε
      exact ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => tower_diff_bound hε.1 hε.2.le (le_of_lt hZ))
    have hlim : ∀ᵐ Z ∂(volume.restrict (Ioi (1 : ℝ))),
        Tendsto (fun ε => Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) (𝓝[>] 0) (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_)
      have hZ0 : (0 : ℝ) < Z := lt_trans one_pos hZ
      have h := (((tendsto_const_nhds (x := 2 * lc 4 0 Z)).sub (tendsto_hT_one_sub 4 hZ0)).sub
        (tendsto_hTp 4 hZ0)).const_mul (Z ^ 2)
      have e0 : Z ^ 2 * (2 * lc 4 0 Z - hT 4 1 Z - hT 4 1 Z) = 0 := by rw [lc_zero_eq_hT_one]; ring
      rw [e0] at h
      exact h
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd integrable_tower_dom hlim
    simpa using h
  -- (d) the Bose piece
  have hd : Tendsto (fun ε : ℝ => Fbt 2 ε) (𝓝[>] 0) (𝓝 (Fbt 2 0)) :=
    (continuousWithinAt_Fbt 2 (by norm_num)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hsum := (ha.sub hb).add (hc.sub hd)
  rw [show (0 : ℝ) - 0 + (0 - Fbt 2 0) = -Fbt 2 0 by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with ε hε
  have hε0 := hε.1
  have iS := integrableOn_Sb_scale_two hε0
  have iT := integrableOn_tower_diff hε0 hε.2.le
  have e : ∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - ε ^ 3 * Sb (ε * Z) - hTp 4 ε Z)
      = (∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) - Fbt 2 ε := by
    rw [← integral_Sb_scale_two hε0, ← integral_sub iT iS]
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
    ring
  show (∫ y in Ioi 1, (lE 4 (1 - ε) y - lE 4 0 y)) - (bernoulliFun 4 (1 - ε) / 4 - (-1 / 120)) / 3
      + ((∫ Z in Ioi 1, Z ^ 2 * (2 * lc 4 0 Z - hT 4 (1 - ε) Z - hTp 4 ε Z)) - Fbt 2 ε) = _
  rw [e]

/-- **`RI₁(lE₄(x)) - RI₁(lE₄(0)) = -M₃`**. -/
theorem RI1_lE4_jump {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : RI1 (lE 4 x) - RI1 (lE 4 0) = -Fbt 2 0 := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  have hconst : Tendsto (fun _ : ℝ => RI1 (lE 4 x) - RI1 (lE 4 0)) (𝓝[>] 0) (𝓝 (-Fbt 2 0)) := by
    refine tendsto_RI1_jump.congr' ?_
    filter_upwards [hev] with ε hε
    have hx0' : 0 < 1 - ε := by linarith [hε.2]
    have hx1' : 1 - ε < 1 := by linarith [hε.1]
    rw [RI1_lE_const (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0' hx1' hx0 hx1, RI1_lE4_jump_formula hε.1 hε.2]
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- **`RI₁(lE₄(x)) = RI₁(lE₄(0)) - 2ζ(3)/(2π)³`** for `x ∈ (0,1)`. -/
theorem RI1_lE4_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    RI1 (lE 4 x) = RI1 (lE 4 0) - (2 : ℝ) / (2 * π) ^ 3 * zr 3 := by
  have h := RI1_lE4_jump hx0 hx1
  rw [Fbt_two_zero] at h
  linarith

end Tower.C6
