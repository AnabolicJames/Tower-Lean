import Mathlib
import Tower.C6.PairGroupsC

/-!
# Wave C6-L148: the pair group `(D3, S2) + O5s`

The eight words of `f_L` with the soft letters `X = D₃ = lO₃(3t)`, `S = S₂ = lE₂(3t)` and a hard `f ∈ {lO₅(t), lO₅(2t)}` all carry
`-110592`.  One shuffle per `f` and additivity give (**`GDS_eq`**)
`GDS = -110592 [RI₁(X) RI₂(S, O5s) + RI₃(O5s, S, X)]`, `O5s = lO₅(t) + lO₅(2t)`, a hard letter that vanishes at `t = 1/3`
(`lO₅(1 - x) = -lO₅(x)`), with leading coefficient `aO₅(t) + aO₅(2t) = s q₅(s)` (`aO5_sum_eq`).

* `RI₃(O5s, S, X) = M*(rp(S rp X) · O5s, 1)` is a composite single-soft word: `comp_soft_tendsto` and the pair Mellin
  `pm_S2D3` (weight `μ = ε`, compensated by the factor `s` of the coefficient) give **`piece_R3`**.
* `RI₂(S, O5s) = M*((S - B₂/2) rp O5s, 1) + (B₂/2) M*(rp O5s, 1)`; the second term tends to `0` (`tendsto_MsAB`), the first is
  expanded by `single_soft_tendsto'`: `rp O5s = (a/4) y⁻⁴ + RI₁(O5s) + …` with `RI₁(O5s) = 3s B₄/4` exactly (`RI1_O5s`).  The
  constant term meets `M*(lE₂(1-3s), 1)`, which grows only like `log s`: **`abs_Mstar_S2_one_le`** (`|M*(lE₂(1-ε),1)| ≤ K + Fbt₀(ε)`,
  Z-frame) and **`tendsto_mul_Fbt_zero`** (`ε Fbt₀(ε) → 0`, dominated convergence) kill it.  The `y⁻⁴` term meets
  `M*(lE₂(1-ε), -3) = C₅ ε⁻⁴ + O(1)` (L127): **`piece_R2`**.

Hence (**`tendsto_GDS`**) `GDS(1/3 - s) - EDS(s) → 0` with `EDS` explicit; its constant term is `-16/3 ζ(3)/π³ + 112/5 ζ(7)/π⁷`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### The hard letter `O5s` -/

/-- The leading coefficient of `lO₅(x)` at `0`. -/
noncomputable def aO5 (x : ℝ) : ℝ := (-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 x / ((5 : ℕ) : ℝ))

/-- The hard letter `lO₅(t) + lO₅(2t)`. -/
noncomputable def O5s (t : ℝ) : ℝ → ℝ := fun y => lO 5 t y + lO 5 (2 * t) y

/-- Its leading coefficient at `t = 1/3 - s`. -/
noncomputable def aO5s (s : ℝ) : ℝ := aO5 (1 / 3 - s) + aO5 (2 * (1 / 3 - s))

/-- The quotient `aO5s(s)/s`. -/
noncomputable def q5 (s : ℝ) : ℝ := -33 / 5 * s ^ 4 + 5 / 2 * s ^ 3 + s ^ 2 - 2 / 9 * s - 13 / 270

theorem aO5_sum_eq (s : ℝ) : aO5s s = s * q5 s := by
  unfold aO5s aO5 q5
  rw [bernoulliFun_five_poly, bernoulliFun_five_poly, show ((-1 : ℝ)) ^ ((5 - 1) / 2) = 1 by norm_num]
  push_cast
  ring

theorem aO5_third : aO5 (1 / 3) + aO5 (2 * (1 / 3)) = 0 := by
  unfold aO5
  rw [bernoulliFun_five_poly, bernoulliFun_five_poly]
  norm_num

theorem ls_one_sub (k : ℕ) (x y : ℝ) : ls k (1 - x) y = -ls k x y := by
  unfold ls
  rw [← tsum_neg]
  refine tsum_congr (fun p => ?_)
  rw [show 2 * π * ((p.1 : ℝ) + 1) * (1 - x) = ((p.1 + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * ((p.1 : ℝ) + 1) * x by
    push_cast; ring, Real.sin_nat_mul_two_pi_sub]
  ring

theorem lO_one_sub (k : ℕ) (x y : ℝ) : lO k (1 - x) y = -lO k x y := by
  unfold lO
  rw [ls_one_sub]
  ring

theorem O5s_third (y : ℝ) : O5s (1 / 3) y = 0 := by
  unfold O5s
  rw [show (2 : ℝ) * (1 / 3) = 1 - 1 / 3 by norm_num, lO_one_sub]
  ring

theorem O5s_third_fun : O5s (1 / 3) = fun _ => (0 : ℝ) := funext O5s_third

theorem isLetter_O5s {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : IsLetter (O5s t) :=
  (isLetter_lO (k := 5) (by norm_num) (by decide) ht0 (by linarith)).add
    (isLetter_lO (k := 5) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith))

theorem isPPc_O5s {t : ℝ} (ht : t ∈ Icc (1 / 6 : ℝ) (5 / 6)) (h2t : 2 * t ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    IsPPc (O5s t) (Polynomial.C (aO5 t + aO5 (2 * t)) * Polynomial.X ^ 5) (Polynomial.C 0)
      (KLet 5 (1 / 6) + KLet 5 (1 / 6)) (π * (1 / 6) / 2) := by
  have h1 := isPPc_lO (k := 5) (by norm_num) (by decide) (δ := 1 / 6) (by norm_num) ht.1 (by linarith [ht.2])
  have h2 := isPPc_lO (k := 5) (by norm_num) (by decide) (δ := 1 / 6) (by norm_num) h2t.1 (by linarith [h2t.2])
  have h := h1.add h2
  have eA : Polynomial.C ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 t / ((5 : ℕ) : ℝ))) * Polynomial.X ^ 5
      + Polynomial.C ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ))) * Polynomial.X ^ 5
      = Polynomial.C (aO5 t + aO5 (2 * t)) * Polynomial.X ^ 5 := by
    unfold aO5
    rw [Polynomial.C_add]
    ring
  have eB : Polynomial.C (0 : ℝ) + Polynomial.C 0 = Polynomial.C 0 := by
    rw [← Polynomial.C_add, add_zero]
  rw [eA, eB] at h
  exact h

/-- The constant `B₄/4`. -/
noncomputable def cB5 : ℝ := (bernoulli (5 - 1) : ℝ) / ((5 - 1 : ℕ) : ℝ)

/-- `RI₁(O5s(t)) = (1 - 3t) B₄/4` (`RI1_lO` twice). -/
theorem RI1_O5s {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) : RI1 (O5s t) = (1 - 3 * t) * cB5 := by
  have h1 := isPP_lO (k := 5) (by norm_num) (by decide) ht0 (by linarith)
  have h2 := isPP_lO (k := 5) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith)
  obtain ⟨a0, a1⟩ := coeff_CX_pow_zero_one ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 t / ((5 : ℕ) : ℝ))) (k := 5)
    (by norm_num)
  obtain ⟨b0, b1⟩ := coeff_CX_pow_zero_one ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 (2 * t) / ((5 : ℕ) : ℝ)))
    (k := 5) (by norm_num)
  have h := h1.add h2
  have e : RI1 (O5s t) = Mstar (O5s t) 1 :=
    RI1_eq_Mstar h (by rw [Polynomial.coeff_add, a0, b0, add_zero]) (by rw [Polynomial.coeff_add, a1, b1, add_zero])
  have e1 : RI1 (lO 5 t) = Mstar (lO 5 t) 1 := RI1_eq_Mstar h1 a0 a1
  have e2 : RI1 (lO 5 (2 * t)) = Mstar (lO 5 (2 * t)) 1 := RI1_eq_Mstar h2 b0 b1
  have eadd : Mstar (O5s t) 1 = Mstar (lO 5 t) 1 + Mstar (lO 5 (2 * t)) 1 := Mstar_add ⟨_, _, h1⟩ ⟨_, _, h2⟩ 1
  rw [e, eadd, ← e1, ← e2, RI1_lO (k := 5) (by norm_num) (by decide) ht0 (by linarith),
    RI1_lO (k := 5) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith)]
  unfold cB5
  ring

/-! ### The logarithmic growth of `M*(lE₂(1-ε), 1)` -/

/-- **`ε Fbt₀(ε) → 0`** (dominated convergence against `v Sb(v)`). -/
theorem tendsto_mul_Fbt_zero : Tendsto (fun ε => ε * Fbt 0 ε) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hSb0 : ∀ v : ℝ, 0 < v → 0 ≤ Sb v := fun v hv => by
    unfold Sb
    have h1 : 1 < Real.exp (2 * π * v) := Real.one_lt_exp_iff.mpr (by positivity)
    have h2 : 0 < Real.exp (2 * π * v) - 1 := by linarith
    positivity
  have hmeas : AEStronglyMeasurable Sb (volume.restrict (Ioi (0 : ℝ))) :=
    continuousOn_Sb.aestronglyMeasurable measurableSet_Ioi
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Fbt 0 ε
      = ∫ v in Ioi (0 : ℝ), (Ioi ε).indicator (fun v => ε * Sb v) v := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi hε0.le), Fbt,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v _ => ?_)
    simp only [pow_zero, one_mul]
  have hFm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun v => (Ioi ε).indicator (fun v => ε * Sb v) v)
      (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall (fun ε => (hmeas.const_mul ε).indicator measurableSet_Ioi)
  have hFb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖(Ioi ε).indicator (fun v => ε * Sb v) v‖ ≤ v ^ 1 * Sb v := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv0 : (0 : ℝ) < v := hv
    by_cases h : v ∈ Ioi ε
    · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε0.le (hSb0 v hv0)), pow_one]
      exact mul_le_mul_of_nonneg_right (le_of_lt h) (hSb0 v hv0)
    · rw [Set.indicator_of_notMem h, norm_zero, pow_one]
      exact mul_nonneg hv0.le (hSb0 v hv0)
  have hFl : ∀ᵐ v ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun ε => (Ioi ε).indicator (fun v => ε * Sb v) v) (𝓝[>] 0) (𝓝 0) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv0 : (0 : ℝ) < v := hv
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Sb v = (Ioi ε).indicator (fun v => ε * Sb v) v := by
      filter_upwards [Ioo_mem_nhdsGT hv0] with ε hε
      exact (Set.indicator_of_mem (Set.mem_Ioi.mpr hε.2) (fun v : ℝ => ε * Sb v)).symm
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h := hid.mul_const (Sb v)
    rw [zero_mul] at h
    exact h.congr' hev
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := 𝓝[>] (0 : ℝ)) (F := fun ε v => (Ioi ε).indicator (fun v => ε * Sb v) v) (f := fun _ => (0 : ℝ))
    (fun v => v ^ 1 * Sb v) hFm hFb (integrableOn_pow_mul_Sb 1 le_rfl) hFl
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hEq] with ε h
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- **The log bound**: `|M*(lE₂(1-ε), 1)| ≤ K + Fbt₀(ε)` (Z-frame on `(0, 1]`, exponential decay on `[1, ∞)`). -/
theorem abs_Mstar_S2_one_le : ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    |Mstar (lE 2 (1 - ε)) 1| ≤ K + Fbt 0 ε := by
  have hpi := Real.pi_pos
  obtain ⟨CH, hCH⟩ : ∃ C : ℝ, C = 2 * hT 2 (1 / 2) (1 / 2) + 2 * hT 2 1 (1 / 2) := ⟨_, rfl⟩
  have hc2 : 0 < π / 2 := by positivity
  have hI1 : IntegrableOn (fun y : ℝ => 2 * lcA 2 * (y ^ 0 * Real.exp (-(π * y)))) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_neg hpi 0).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  have hI2 : IntegrableOn (fun u : ℝ => CH * (u ^ 0 * Real.exp (-(π / 2 * u)))) (Ioi 1) :=
    ((integrableOn_pow_mul_exp_neg hc2 0).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  refine ⟨(∫ y in Ioi (1 : ℝ), 2 * lcA 2 * (y ^ 0 * Real.exp (-(π * y))))
    + (∫ u in Ioi (1 : ℝ), CH * (u ^ 0 * Real.exp (-(π / 2 * u)))) + 1 / 12 + 1 / 12, fun ε hε0 hε1 => ?_⟩
  have hε1' : ε < 1 := by linarith
  have hpp := S2_pp hε0 hε1'
  -- the top half
  have hT1 : |∫ y in Ioi (1 : ℝ), (lE 2 (1 - ε) y - (Polynomial.C ((bernoulli 2 : ℝ) / 2)).eval y) * y ^ ((1 : ℤ) - 1)|
      ≤ ∫ y in Ioi (1 : ℝ), 2 * lcA 2 * (y ^ 0 * Real.exp (-(π * y))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hI1 (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_))
    have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
    show ‖(lE 2 (1 - ε) y - (Polynomial.C ((bernoulli 2 : ℝ) / 2)).eval y) * y ^ ((1 : ℤ) - 1)‖
      ≤ 2 * lcA 2 * (y ^ 0 * Real.exp (-(π * y)))
    have e : (lE 2 (1 - ε) y - (Polynomial.C ((bernoulli 2 : ℝ) / 2)).eval y) * y ^ ((1 : ℤ) - 1)
        = -2 * lc 2 (1 - ε) y := by
      rw [Polynomial.eval_C, show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero, mul_one]
      unfold lE
      push_cast
      ring
    rw [e, Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, pow_zero, one_mul]
    have h := abs_lc_le 2 (1 - ε) hy1
    nlinarith
  -- the bottom half in the Z-frame
  have hHi : IntegrableOn (fun u => u ^ 0 * HS2 ε u) (Ioi 1) :=
    integrableOn_tail_of_bound 0 hc2 (continuousOn_HS2 hε0 hε1) (fun u hu => abs_HS2_le hε0 hε1 hu)
  have hSi := integrableOn_Sb_scale_gen 0 hε0 (Z := 1) one_pos
  have hB : ∫ y in Ioc (0 : ℝ) 1, (lE 2 (1 - ε) y
        - (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2).eval y⁻¹) * y ^ ((1 : ℤ) - 1)
      = Fbt 0 ε - ∫ u in Ioi (1 : ℝ), u ^ 0 * HS2 ε u := by
    rw [integral_Ioc_inv_gen _ one_pos, inv_one]
    have e : ∫ u in Ioi (1 : ℝ), (lE 2 (1 - ε) u⁻¹
          - (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2).eval u⁻¹⁻¹) * u⁻¹ ^ ((1 : ℤ) - 1)
          * (u ^ 2)⁻¹
        = ∫ u in Ioi (1 : ℝ), (u ^ 0 * (ε ^ (0 + 1) * Sb (ε * u)) - u ^ 0 * HS2 ε u) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
      have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu
      have hu2 : u ^ 2 ≠ 0 := by positivity
      rw [S2_z hε0 hε1' hu0]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_inv,
        show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero, mul_one, pow_zero, one_mul, zero_add, pow_one,
        show (2 : ℕ) - 1 = 1 from rfl]
      field_simp
      ring
    rw [e, integral_sub hSi hHi, integral_Sb_scale_gen 0 hε0 1, mul_one]
  have hT2 : |∫ u in Ioi (1 : ℝ), u ^ 0 * HS2 ε u| ≤ ∫ u in Ioi (1 : ℝ), CH * (u ^ 0 * Real.exp (-(π / 2 * u))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hI2 (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
    have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
    show ‖u ^ 0 * HS2 ε u‖ ≤ CH * (u ^ 0 * Real.exp (-(π / 2 * u)))
    rw [Real.norm_eq_abs, pow_zero, one_mul, one_mul, hCH]
    exact abs_HS2_le hε0 hε1 hu1
  -- the polar parts
  have hP1 : polInf (Polynomial.C ((bernoulli 2 : ℝ) / 2)) 1 = 1 / 12 := by
    have e : (Polynomial.C ((bernoulli 2 : ℝ) / 2)) = Polynomial.C ((bernoulli 2 : ℝ) / 2) * Polynomial.X ^ 0 := by
      rw [pow_zero, mul_one]
    rw [e, polInf_CX, if_neg (by norm_num), bernoulli_two]
    norm_num
  have hP2 : polZero (Polynomial.C ((-1) * (bernoulliFun 2 (1 - ε) / 2)) * Polynomial.X ^ 2) 1
      = bernoulliFun 2 (1 - ε) / 2 := by
    rw [polZero_CX, if_neg (by norm_num)]
    norm_num
  have hb2 : |bernoulliFun 2 (1 - ε) / 2| ≤ 1 / 12 := by
    rw [bernoulliFun_two_poly']
    rw [abs_le]
    have hq := mul_pos hε0 (show (0 : ℝ) < 1 - ε by linarith)
    constructor <;> nlinarith [sq_nonneg (ε - 1 / 2)]
  have hF0 := Fbt_nonneg 0 hε0.le
  rw [hpp.Mstar_eq]
  unfold MsAB
  rw [hB, hP1, hP2]
  have a1 := abs_le.mp hT1
  have a2 := abs_le.mp hT2
  have a3 := abs_le.mp hb2
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem tendsto_mul_Mstar_S2_one : Tendsto (fun ε => ε * Mstar (lE 2 (1 - ε)) 1) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := abs_Mstar_S2_one_le
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlin := hid.mul_const |K|
  rw [zero_mul] at hlin
  have hb := hlin.add tendsto_mul_Fbt_zero
  rw [add_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε.1]
  have h1 := mul_le_mul_of_nonneg_left (hK ε hε.1 hε.2.le) hε.1.le
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self K) hε.1.le
  nlinarith

/-! ### The group -/

/-- The eight words `(S, X, f)`, `(S, f, X)`, `(X, S, f)`, `(f, S, X)`, `f ∈ {lO₅(t), lO₅(2t)}`. -/
noncomputable def GDS (t : ℝ) : ℝ :=
  -110592 * RI3 (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 t) - 110592 * RI3 (lE 2 (3 * t)) (lO 3 (3 * t)) (lO 5 (2 * t))
  - 110592 * RI3 (lE 2 (3 * t)) (lO 5 t) (lO 3 (3 * t)) - 110592 * RI3 (lE 2 (3 * t)) (lO 5 (2 * t)) (lO 3 (3 * t))
  - 110592 * RI3 (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 t) - 110592 * RI3 (lO 3 (3 * t)) (lE 2 (3 * t)) (lO 5 (2 * t))
  - 110592 * RI3 (lO 5 t) (lE 2 (3 * t)) (lO 3 (3 * t)) - 110592 * RI3 (lO 5 (2 * t)) (lE 2 (3 * t)) (lO 3 (3 * t))

/-- The leading term of `M*(lE₂(1 - 3s), -3)`. -/
noncomputable def LeadS3 (s : ℝ) : ℝ :=
  -((-1) ^ (2 / 2) * (((3 + 2 - 1).factorial : ℝ) / (2 * π) ^ (3 + 2 - 1 + 1) * zr (3 + 2 - 1 + 1))
    * (3 * s) ^ (-((3 + 1 : ℕ) : ℤ)))

/-- The explicit leading function. -/
noncomputable def EDS (s : ℝ) : ℝ :=
  -110592 * ((1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
      * (aO5s s / (((5 : ℕ) : ℝ) - 1) * LeadS3 s)
    + aO5s s / (1 - ((5 : ℕ) : ℝ)) * PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aO3 (1 - 3 * s))
        ((3 * s - 1 / 2) / 12) (3 * s) 2 4 1 4)

theorem GDS_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    GDS t = -110592 * (RI1 (lO 3 (3 * t)) * RI2 (lE 2 (3 * t)) (O5s t)
      + RI3 (O5s t) (lE 2 (3 * t)) (lO 3 (3 * t))) := by
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have hS := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 3 * t) (by linarith) (by linarith)
  have h1 := isLetter_lO (k := 5) (by norm_num) (by decide) (x := t) ht0 (by linarith)
  have h2 := isLetter_lO (k := 5) (by norm_num) (by decide) (x := 2 * t) (by linarith) (by linarith)
  have s1 := RI3_shuffle hX hS h1
  have s2 := RI3_shuffle hX hS h2
  have e2 : RI2 (lE 2 (3 * t)) (O5s t) = RI2 (lE 2 (3 * t)) (lO 5 t) + RI2 (lE 2 (3 * t)) (lO 5 (2 * t)) := by
    unfold O5s
    exact RI2_add_right hS h1 h2
  have e3 : RI3 (O5s t) (lE 2 (3 * t)) (lO 3 (3 * t))
      = RI3 (lO 5 t) (lE 2 (3 * t)) (lO 3 (3 * t)) + RI3 (lO 5 (2 * t)) (lE 2 (3 * t)) (lO 3 (3 * t)) := by
    unfold O5s
    exact RI3_add_left h1 h2 hS hX
  rw [e2, e3]
  unfold GDS
  linear_combination 110592 * s1 + 110592 * s2

theorem tendsto_coeff_CXC {a c : ℝ → ℝ} {a0 c0 : ℝ} {l : Filter ℝ} (ha : Tendsto a l (𝓝 a0))
    (hc : Tendsto c l (𝓝 c0)) (m j : ℕ) :
    Tendsto (fun s => (Polynomial.C (a s) * Polynomial.X ^ m + Polynomial.C (c s)).coeff j) l
      (𝓝 ((Polynomial.C a0 * Polynomial.X ^ m + Polynomial.C c0).coeff j)) := by
  have h := tendsto_coeff_two ha hc m 0 j
  simpa only [pow_zero, mul_one] using h

set_option maxHeartbeats 1000000 in
/-- **The soft-first piece** `RI₂(S₂, O5s)`. -/
theorem piece_R2 : Tendsto (fun s => RI2 (lE 2 (1 - 3 * s)) (O5s (1 / 3 - s))
    - aO5s s / (((5 : ℕ) : ℝ) - 1) * LeadS3 s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := ht.const_mul 2
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  -- the hard letter O5s and its limit
  have hO : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (O5s (1 / 3 - s)) (Polynomial.C (aO5s s) * Polynomial.X ^ 5)
      (Polynomial.C 0) (KLet 5 (1 / 6) + KLet 5 (1 / 6)) (π * (1 / 6) / 2) := by
    filter_upwards [ht1, h2t1] with s hs h2s
    exact isPPc_O5s hs h2s
  have hO0 := isPPc_O5s ht0 h2t0
  rw [aO5_third] at hO0
  have hKO : 0 ≤ KLet 5 (1 / 6) + KLet 5 (1 / 6) := hO0.2.1
  obtain ⟨-, -, F1l, -⟩ := fam_lO (k := 5) (by norm_num) (by decide) ht ht1 ht0
  obtain ⟨-, -, F2l, -⟩ := fam_lO (k := 5) (by norm_num) (by decide) h2t h2t1 h2t0
  have hOlim : ∀ y, 0 < y → Tendsto (fun s => O5s (1 / 3 - s) y) (𝓝[>] 0) (𝓝 (O5s (1 / 3) y)) :=
    fun y hy => (F1l y hy).add (F2l y hy)
  have hqe : q5 = fun s : ℝ => -33 / 5 * s ^ 4 + 5 / 2 * s ^ 3 + s ^ 2 - 2 / 9 * s - 13 / 270 := rfl
  have hqc : Continuous q5 := by
    rw [hqe]
    fun_prop
  have haO : Tendsto aO5s (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s * q5 s) (𝓝 0) (𝓝 (0 * q5 0)) := (continuous_id.mul hqc).tendsto 0
    rw [zero_mul] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr (fun s => ?_)
    exact (aO5_sum_eq s).symm
  have ha4 : Tendsto (fun s => aO5s s / (((5 : ℕ) : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := haO.div_const ((((5 : ℕ) : ℝ) - 1))
    rwa [zero_div] at h
  -- the constant of rp O5s is exact
  have hcz_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ), czH (O5s (1 / 3 - s)) (aO5s s) 0 5 = 3 * s * cB5 := by
    filter_upwards [hev, hO] with s hs hOs
    obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (aO5s s) (k := 5) (by norm_num)
    have e1 := RI1_eq hOs.isPP c0 c1
    unfold czH
    rw [← e1, RI1_O5s (by linarith [hs.2]) (by linarith [hs.1])]
    ring
  have hcz : Tendsto (fun s => czH (O5s (1 / 3 - s)) (aO5s s) 0 5) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => 3 * s * cB5) (𝓝 0) (𝓝 (3 * 0 * cB5)) :=
      (by fun_prop : Continuous fun s : ℝ => 3 * s * cB5).tendsto 0
    rw [mul_zero, zero_mul] at h
    refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hcz_eq] with s hs
    exact hs.symm
  -- the uniform primitive P = rp O5s
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => rp (O5s (1 / 3 - s)) y)
      (Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
        + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5))
      (Polynomial.C (-0) * Polynomial.X ^ 1)
      (KLet 5 (1 / 6) + KLet 5 (1 / 6) + (KLet 5 (1 / 6) + KLet 5 (1 / 6)) / (π * (1 / 6) / 2)) (π * (1 / 6) / 2) := by
    filter_upwards [hO] with s hs
    exact isPPc_rp_letter (k := 5) (by norm_num) hs
  have hKP : 0 ≤ KLet 5 (1 / 6) + KLet 5 (1 / 6) + (KLet 5 (1 / 6) + KLet 5 (1 / 6)) / (π * (1 / 6) / 2) :=
    add_nonneg hKO (div_nonneg hKO hκ.le)
  have hPlim : ∀ y, 0 < y → Tendsto (fun s => rp (O5s (1 / 3 - s)) y) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := tendsto_rp (N := 5) hKO hκ hO hO0 hOlim (tendsto_coeff_one haO 5) (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
      (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩))
      ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩ hy
    rw [O5s_third_fun, rp_zero_fun hy] at h
    exact h
  have hNA : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
      + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5)).natDegree ≤ 4 :=
    Eventually.of_forall (fun s => (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)) (by rw [Polynomial.natDegree_C]; norm_num)))
  have hNB : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Polynomial.C (-(0 : ℝ)) * Polynomial.X ^ 1).natDegree ≤ 4 :=
    Eventually.of_forall (fun s => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num))
  -- M*(P, 1) → 0
  have hMP : Tendsto (fun s => Mstar (fun y => rp (O5s (1 / 3 - s)) y) 1) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_MsAB (N := 4) hKP hκ hP (F0 := fun _ => (0 : ℝ))
      (A0 := Polynomial.C 0 * Polynomial.X ^ (5 - 1) + Polynomial.C 0) (B0 := Polynomial.C (-0) * Polynomial.X ^ 1)
      hPlim (fun j => tendsto_coeff_CXC ha4 hcz (5 - 1) j) (fun j => tendsto_const_nhds) hNA hNB
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)) (by rw [Polynomial.natDegree_C]; norm_num)))
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)) 1
    rw [show (Polynomial.C (0 : ℝ) * Polynomial.X ^ (5 - 1) + Polynomial.C 0 : Polynomial ℝ) = 0 by simp,
      show (Polynomial.C (-(0 : ℝ)) * Polynomial.X ^ 1 : Polynomial ℝ) = 0 by simp, MsAB_zero] at h
    refine h.congr' ?_
    filter_upwards [hP] with s hs
    have e := (hs.isPP.Mstar_eq 1).symm
    rwa [show (Polynomial.C (-(0 : ℝ)) * Polynomial.X ^ 1 : Polynomial ℝ) = 0 by simp] at e
  -- the soft letter minus its constant
  have hb2 : (Polynomial.C ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
      + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))) = (0 : Polynomial ℝ) := by
    rw [← Polynomial.C_add, add_neg_cancel, Polynomial.C_0]
  have hXpp : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
      (Polynomial.C (aE2 (1 - 3 * s)) * Polynomial.X ^ 2 + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))) 0 := by
    filter_upwards [hev] with s hs
    have h := (isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 - 3 * s) (by linarith [hs.2])
      (by linarith [hs.1])).add (isPP_const (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))))
    rw [hb2] at h
    exact h
  have hXeq : ∀ x y : ℝ, lE 2 x y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) = -2 * lc 2 x y := by
    intro x y
    unfold lE
    ring
  set P2 : ℝ := ((2 + 1).factorial : ℝ) / (2 * π) ^ (2 + 1) * W2 (2 + 1) with hP2
  have hP20 : 0 ≤ P2 := by rw [hP2]; have := W2_nonneg (2 + 1); positivity
  have hL2 : 0 ≤ lcA 2 := lcA_nonneg 2
  have hXPlim : ∀ y, 0 < y → Tendsto (fun s => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
      * (rp (O5s (1 / 3 - s)) y
        - (Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
          + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5)).eval y⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have hlin : Tendsto (fun s : ℝ => 1 - 3 * s) (𝓝 0) (𝓝 1) := by
      have h := (by fun_prop : Continuous fun s : ℝ => 1 - 3 * s).tendsto 0
      rwa [show (1 : ℝ) - 3 * 0 = 1 by norm_num] at h
    have hXc := ((((continuous_lE_x 2 (by norm_num) hy).tendsto 1).comp hlin).add_const
      (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hev' : Tendsto (fun s => (Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
        + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5)).eval y⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have h := (ha4.mul_const (y⁻¹ ^ (5 - 1))).add hcz
      rw [zero_mul, zero_add] at h
      refine h.congr (fun s => ?_)
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
    have h := hXc.mul ((hPlim y hy).sub hev')
    rw [sub_zero, mul_zero] at h
    exact h
  have hS := single_soft_tendsto' (X := fun s y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))
    (P := fun s y => rp (O5s (1 / 3 - s)) y)
    (AX := fun s => Polynomial.C (aE2 (1 - 3 * s)) * Polynomial.X ^ 2
      + Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))))
    (AP := fun s => Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
      + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5))
    (BP := fun _ => Polynomial.C (-0) * Polynomial.X ^ 1) (N := 4) (k := 2 + 1)
    (CX := 2 * (P2 + lcA 2)) (c := π) (CA := 2) (CB := 0) hpi hκ hKP
    (mul_nonneg zero_le_two (add_nonneg hP20 hL2)) zero_le_two le_rfl hXpp
    (Eventually.of_forall (fun s y hy0 _ => by
      have h1 := abs_lc_le_hT 2 (1 - 3 * s) hy0
      have h2 := hT_one_le_poly 2 (by norm_num) hy0
      rw [← hP2] at h2
      have hU : 0 ≤ y⁻¹ ^ (2 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
      show |lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))| ≤ 2 * (P2 + lcA 2) * y⁻¹ ^ (2 + 1)
      rw [hXeq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith))
    (Eventually.of_forall (fun s y hy => by
      have h1 := abs_lc_le 2 (1 - 3 * s) hy
      have hE := (Real.exp_pos (-(π * y))).le
      show |lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))| ≤ 2 * (P2 + lcA 2) * Real.exp (-(π * y))
      rw [hXeq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      nlinarith))
    hXPlim hP hNA hNB
    (by
      filter_upwards [ev_abs_le_of_tendsto ha4, ev_abs_le_of_tendsto hcz] with s h1 h2
      refine (sum_abs_coeff_two_le _ _ _ _).trans ?_
      rw [abs_zero] at h1 h2
      linarith)
    (Eventually.of_forall (fun s => (sum_abs_coeff_one_le _ _ _).trans (by simp)))
    1
  -- the leading Mellin term of the soft letter
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := tendsto_three_mul_nhdsGT
  have hM : Tendsto (fun s : ℝ => Mstar (lE 2 (1 - 3 * s)) (-((3 : ℕ) : ℤ))
      + (-1) ^ (2 / 2) * (((3 + 2 - 1).factorial : ℝ) / (2 * π) ^ (3 + 2 - 1 + 1) * zr (3 + 2 - 1 + 1))
        * (3 * s) ^ (-((3 + 1 : ℕ) : ℤ))) (𝓝[>] 0)
      (𝓝 (-((-1) ^ (2 / 2)) * (((3 + 2 - 1).factorial : ℝ) / (2 * π) ^ (3 + 2 - 1 + 1) * zr (3 + 2 - 1 + 1))
        * (2 * zr (3 + 1)))) :=
    (tendsto_Mstar_lE_soft (l := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (r := 3) (by norm_num)).comp h3
  have hT2 := ha4.mul hM
  rw [zero_mul] at hT2
  -- the constant term: czH · M*(lE₂, 1) = cB₅ · (3s M*(lE₂(1-3s), 1)) → 0
  have hT3 : Tendsto (fun s => czH (O5s (1 / 3 - s)) (aO5s s) 0 5 * Mstar (lE 2 (1 - 3 * s)) 1) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_mul_Mstar_S2_one.comp h3).const_mul cB5
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hcz_eq] with s hs
    show cB5 * (3 * s * Mstar (lE 2 (1 - 3 * s)) 1)
      = czH (O5s (1 / 3 - s)) (aO5s s) 0 5 * Mstar (lE 2 (1 - 3 * s)) 1
    rw [hs]
    ring
  have hT4 := hMP.const_mul ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))
  rw [mul_zero] at hT4
  have hsum := ((hS.add hT2).add hT3).add hT4
  rw [show (0 : ℝ) + 0 + 0 + 0 = 0 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hP, hXpp] with s hs hPs hXs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hS2 := isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 - 3 * s) hx0 hx1
  have hPs' := hPs.isPP
  have eR : RI2 (lE 2 (1 - 3 * s)) (O5s (1 / 3 - s))
      = Mstar (fun y => lE 2 (1 - 3 * s) y * rp (O5s (1 / 3 - s)) y) 1 :=
    RI2_eq_Mstar' (isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) hx0 hx1)
      (isLetter_O5s hs0 (by linarith [hs.1]))
  have eSplit : Mstar (fun y => lE 2 (1 - 3 * s) y * rp (O5s (1 / 3 - s)) y) 1
      = Mstar (fun y => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) * rp (O5s (1 / 3 - s)) y) 1
        + (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * Mstar (fun y => rp (O5s (1 / 3 - s)) y) 1 := by
    have hXP := hXs.mul hPs'
    have e : (fun y => lE 2 (1 - 3 * s) y * rp (O5s (1 / 3 - s)) y)
        = (fun y => (lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) * rp (O5s (1 / 3 - s)) y
          + (bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ) * rp (O5s (1 / 3 - s)) y) :=
      funext (fun y => by ring)
    rw [e, Mstar_add ⟨_, _, hXP⟩ ⟨_, _, hPs'.const_mul ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))⟩,
      Mstar_const_mul ⟨_, _, hPs'⟩]
  have eSum : ∑ j ∈ Finset.range (4 + 1), (Polynomial.C (aO5s s / (((5 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (5 - 1)
        + Polynomial.C (czH (O5s (1 / 3 - s)) (aO5s s) 0 5)).coeff j
        * Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - (j : ℤ))
      = aO5s s / (((5 : ℕ) : ℝ) - 1)
          * Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - ((5 - 1 : ℕ) : ℤ))
        + czH (O5s (1 / 3 - s)) (aO5s s) 0 5
          * Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - ((0 : ℕ) : ℤ)) :=
    sum_coeff_two _ _ (by norm_num) (fun j => Mstar (fun y => lE 2 (1 - 3 * s) y
      + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) (1 - (j : ℤ)))
  have eMX : ∀ w : ℤ, Mstar (fun y => lE 2 (1 - 3 * s) y + -((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) w
      = Mstar (lE 2 (1 - 3 * s)) w := fun w => by
    rw [Mstar_add ⟨_, _, hS2⟩ ⟨_, _, isPP_const (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)))⟩, Mstar_const, add_zero]
  have ew1 : Mstar (lE 2 (1 - 3 * s)) (1 - ((5 - 1 : ℕ) : ℤ)) = Mstar (lE 2 (1 - 3 * s)) (-((3 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have ew2 : Mstar (lE 2 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)) = Mstar (lE 2 (1 - 3 * s)) 1 :=
    congrArg _ (by norm_num)
  rw [eR, eSplit]
  beta_reduce
  rw [eSum, eMX, eMX, ew1, ew2]
  unfold LeadS3
  ring

set_option maxHeartbeats 1000000 in
/-- **The hard-first piece** `RI₃(O5s, S₂, D₃)`. -/
theorem piece_R3 : Tendsto (fun s => RI3 (O5s (1 / 3 - s)) (lE 2 (1 - 3 * s)) (lO 3 (1 - 3 * s))
    - aO5s s / (1 - ((5 : ℕ) : ℝ)) * PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aO3 (1 - 3 * s))
        ((3 * s - 1 / 2) / 12) (3 * s) 2 4 1 4) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hD, hDc, hD0, -, hD1, hDlim⟩ := D3s_data
  obtain ⟨hS, hSc, hS0, hS1⟩ := S2s_data
  have hKD : 0 ≤ 2 * (P3c + lcA 3) := by have := P3c_nonneg; have := lcA_nonneg 3; positivity
  have hKS := KS2_nonneg
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => lE 2 (1 - 3 * s)) (Y := fun s => lO 3 (1 - 3 * s))
    (AX := fun s => Polynomial.C ((-1) * (bernoulliFun 2 (1 - 3 * s) / 2)) * Polynomial.X ^ 2)
    (BX := fun _ => Polynomial.C ((bernoulli 2 : ℝ) / 2))
    (AY := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3)
    hpi hKS hKD hS hSc hD hDc hS0 hS1 hD0 hD1 hDlim
  have hKF : 0 ≤ KS2 * (2 * (P3c + lcA 3) + 2 * (P3c + lcA 3) / π) :=
    mul_nonneg hKS (add_nonneg hKD (div_nonneg hKD hpi.le))
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have hK5 : 0 ≤ KLet 5 (1 / 6) + KLet 5 (1 / 6) := (isPPc_O5s ht0 h2t0).2.1
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (O5s (1 / 3 - s)) (Polynomial.C (aO5s s) * Polynomial.X ^ 5)
      (Polynomial.C 0) (KLet 5 (1 / 6) + KLet 5 (1 / 6)) (π * (1 / 6) / 2) := by
    filter_upwards [hev] with s hs
    exact isPPc_O5s ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hqe : q5 = fun s : ℝ => -33 / 5 * s ^ 4 + 5 / 2 * s ^ 3 + s ^ 2 - 2 / 9 * s - 13 / 270 := rfl
  have hqcont : Continuous q5 := by
    rw [hqe]
    fun_prop
  have hqc : Tendsto q5 (𝓝[>] 0) (𝓝 (q5 0)) := (hqcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨Ca, hCa⟩ : ∃ C : ℝ, C = |q5 0| + 1 := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hab : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aO5s s| ≤ Ca ∧ |(0 : ℝ)| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto hqc, hev] with s h hs
    refine ⟨?_, by rw [abs_zero]; exact hCa0⟩
    rw [aO5_sum_eq, abs_mul, abs_of_pos hs.1, hCa]
    have h1 : s ≤ 1 := by linarith [hs.2]
    have h2 := abs_nonneg (q5 s)
    have h3 : s * |q5 s| ≤ |q5 s| := mul_le_of_le_one_left h2 h1
    linarith
  have hcomp := comp_soft_tendsto (F := fun s y => lE 2 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y)
    (P := fun s => O5s (1 / 3 - s)) (a := aO5s) (b := fun _ => 0) (k := 5)
    (by norm_num) hpi hKF hK5 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  have hpm := tendsto_comp_three pm_S2D3
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |q5 s / (3 * (1 - ((5 : ℕ) : ℝ)))| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto hqc] with s h
    rw [abs_div, show |(3 : ℝ) * (1 - ((5 : ℕ) : ℝ))| = 12 by norm_num, hCa]
    have h2 := abs_nonneg (q5 s)
    have h3 := abs_nonneg (q5 0)
    linarith
  have h2 := ev_bdd_mul_tendsto_zero hb hpm
  have h3 := hcomp.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hRI := RI3_hard_first (isLetter_O5s hs0 (by linarith [hs.1])) (isLetter_lE (k := 2) (by norm_num)
    (⟨1, rfl⟩ : Even 2) hx0 hx1) (isLetter_lO (k := 3) (by norm_num) (by decide) hx0 hx1)
  have hexp : Mstar (fun y => lE 2 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (2 - ((5 : ℕ) : ℤ))
      = Mstar (fun y => lE 2 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (1 - ((4 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have hq := aO5_sum_eq s
  show _ = RI3 (O5s (1 / 3 - s)) (lE 2 (1 - 3 * s)) (lO 3 (1 - 3 * s))
    - aO5s s / (1 - ((5 : ℕ) : ℝ)) * PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aO3 (1 - 3 * s))
        ((3 * s - 1 / 2) / 12) (3 * s) 2 4 1 4
  rw [hRI]
  linear_combination (-aO5s s / (1 - ((5 : ℕ) : ℝ))) * hexp
    + (-(Mstar (fun y => lE 2 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (1 - ((4 : ℕ) : ℤ))
      - PMlead (-1) (-1) 1 (-1) (bernoulliFun 2 (1 - 3 * s) / 2) (aO3 (1 - 3 * s)) ((3 * s - 1 / 2) / 12)
        (3 * s) 2 4 1 4) / (1 - ((5 : ℕ) : ℝ))) * hq

/-- **The `(D3, S2) + O5s` group at the cusp.** -/
theorem tendsto_GDS : Tendsto (fun s => GDS (1 / 3 - s) - EDS s) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, R = |(1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| + 1 :=
    ⟨_, rfl⟩
  have hRb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| ≤ R0 := by
    filter_upwards [ev_abs_le_of_tendsto tendsto_RI1D3] with s h
    rw [hR0]
    exact h
  have q1 := ev_bdd_mul_tendsto_zero hRb piece_R2
  have h := (q1.add piece_R3).const_mul (-110592)
  rw [add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  rw [GDS_eq hs0 hs1, show 3 * (1 / 3 - s) = 1 - 3 * s by ring,
    RI1_lO (k := 3) (by norm_num) (by decide) hx0 hx1]
  unfold EDS
  ring

end Tower.C6
