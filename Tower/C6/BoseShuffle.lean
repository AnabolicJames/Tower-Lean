import Mathlib
import Tower.C6.BoseBasics

/-!
# Wave C6-L114: Bose tails and the shuffle relation

The fL side of the anchor, step 6 (design v3, A5).  For the Bose kernel `S(v) = 1/(e^{2πv} - 1)` and the tails
`F̃_a(V) = ∫_V^∞ v^a S(v) dv` (`Fbt`, so `F̃_a(0) = M(a+1) = a!/(2π)^{a+1} ζ(a+1)`):

* `S` is antitone on `(0, ∞)`; `v^a S` is integrable on `(u, ∞)` for every `u > 0` and every `a`;
* `F̃_a(V) = F̃_a(0) - ∫_0^V v^a S` (`V ≥ 0`), `F̃_a' = -V^a S` on `(0, ∞)`, `F̃_a` is continuous from the right at `0`
  and tends to `0` at `∞` (all for `a ≥ 1`);
* `V^n F̃_j(V) ≤ F̃_{n+j}(V)` and `F̃_m(V) ≤ (F̃_m(0) + F̃_{m+2}(0))/(1 + V²)`, so `V^n F̃_j` is integrable;
* **`integral_pow_mul_Fbt`**: `∫₀^∞ V^n F̃_j(V) dV = F̃_{n+1+j}(0)/(n+1)` (`j ≥ 1`);
* **`Jb_shuffle`**: with `J(a,b) = ∫₀^∞ V^a S(V) F̃_b(V) dV` (`Jb`), `J(a,b) + J(b,a) = M(a+1) M(b+1)` (`a, b ≥ 1`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem Sb_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) : Sb v ≤ Sb u := by
  unfold Sb
  have h1 : 1 < Real.exp (2 * π * u) := Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity)
  have h2 : Real.exp (2 * π * u) ≤ Real.exp (2 * π * v) :=
    Real.exp_le_exp.mpr (by have := Real.pi_pos; nlinarith)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem integrableOn_pow_mul_Sb_Ioi (a : ℕ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun v => v ^ a * Sb v) (Ioi u) := by
  have hc : 0 < 2 * π := by have := Real.pi_pos; positivity
  have hg : IntegrableOn (fun v : ℝ => (1 + 1 / (2 * π * u)) * (v ^ a * Real.exp (-(2 * π * v)))) (Ioi u) :=
    ((integrableOn_pow_mul_exp_neg hc a).mono_set (Ioi_subset_Ioi hu.le)).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun v => v ^ a * Sb v) (Ioi u) :=
      (continuousOn_pow a).mul (continuousOn_Sb.mono (Ioi_subset_Ioi hu.le))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv' : u < v := hv
    have hv0 : 0 < v := lt_trans hu hv'
    have hS := Sb_le_exp hv0
    have hSp := Sb_pos hv0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hv0.le a) hSp.le)]
    have hinv : 1 / (2 * π * v) ≤ 1 / (2 * π * u) :=
      one_div_le_one_div_of_le (by have := Real.pi_pos; positivity) (by have := Real.pi_pos; nlinarith)
    have hE : 0 ≤ Real.exp (-(2 * π * v)) := (Real.exp_pos _).le
    have hva : 0 ≤ v ^ a := pow_nonneg hv0.le a
    calc v ^ a * Sb v ≤ v ^ a * (Real.exp (-(2 * π * v)) * (1 + 1 / (2 * π * v))) :=
          mul_le_mul_of_nonneg_left hS hva
      _ ≤ v ^ a * (Real.exp (-(2 * π * v)) * (1 + 1 / (2 * π * u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hE) hva
      _ = (1 + 1 / (2 * π * u)) * (v ^ a * Real.exp (-(2 * π * v))) := by ring

theorem intervalIntegrable_pow_mul_Sb (a : ℕ) (ha : 1 ≤ a) {V : ℝ} (hV : 0 ≤ V) :
    IntervalIntegrable (fun v => v ^ a * Sb v) volume 0 V :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hV).mpr
    ((integrableOn_pow_mul_Sb a ha).mono_set Ioc_subset_Ioi_self)

theorem Fbt_eq (a : ℕ) (ha : 1 ≤ a) {V : ℝ} (hV : 0 ≤ V) :
    Fbt a V = Fbt a 0 - ∫ v in (0 : ℝ)..V, v ^ a * Sb v := by
  have hI := integrableOn_pow_mul_Sb a ha
  have h : Fbt a 0 = (∫ v in Ioc (0 : ℝ) V, v ^ a * Sb v) + Fbt a V := by
    unfold Fbt
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hI.mono_set Ioc_subset_Ioi_self)
      (hI.mono_set (Ioi_subset_Ioi hV)), Ioc_union_Ioi_eq_Ioi hV]
  rw [intervalIntegral.integral_of_le hV, h]
  ring

theorem hasDerivAt_Fbt (a : ℕ) (ha : 1 ≤ a) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (Fbt a) (-(V ^ a * Sb V)) V := by
  have hcont : ContinuousOn (fun v => v ^ a * Sb v) (Ioi 0) := (continuousOn_pow a).mul continuousOn_Sb
  have h1 : HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, v ^ a * Sb v) (V ^ a * Sb V) V :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_pow_mul_Sb a ha hV.le)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi V hV) (hcont.continuousAt (Ioi_mem_nhds hV))
  have h2 := h1.const_sub (Fbt a 0)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hV] with x hx
  exact Fbt_eq a ha hx.le

theorem continuousOn_Fbt (a : ℕ) (ha : 1 ≤ a) : ContinuousOn (Fbt a) (Ioi 0) :=
  fun _ hV => (hasDerivAt_Fbt a ha hV).continuousAt.continuousWithinAt

theorem continuousWithinAt_Fbt (a : ℕ) (ha : 1 ≤ a) : ContinuousWithinAt (Fbt a) (Ici 0) 0 := by
  have hP : ContinuousOn (fun x => ∫ v in (0 : ℝ)..x, v ^ a * Sb v) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_pow_mul_Sb a ha zero_le_one)
      left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have h1 : ContinuousWithinAt (fun x => Fbt a 0 - ∫ v in (0 : ℝ)..x, v ^ a * Sb v) (Icc 0 1) 0 :=
    continuousWithinAt_const.sub (hP 0 (left_mem_Icc.mpr zero_le_one))
  have h2 : ContinuousWithinAt (Fbt a) (Icc 0 1) 0 :=
    h1.congr (fun y hy => Fbt_eq a ha hy.1) (Fbt_eq a ha le_rfl)
  exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)

theorem tendsto_Fbt_atTop (a : ℕ) (ha : 1 ≤ a) : Tendsto (Fbt a) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_pow_mul_Sb a ha) tendsto_id
  have h2 : Tendsto (fun x => Fbt a 0 - ∫ v in (0 : ℝ)..id x, v ^ a * Sb v) atTop (𝓝 (Fbt a 0 - Fbt a 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact (Fbt_eq a ha hx).symm

theorem pow_mul_Fbt_le (n j : ℕ) (hj : 1 ≤ j) {V : ℝ} (hV : 0 ≤ V) : V ^ n * Fbt j V ≤ Fbt (n + j) V := by
  unfold Fbt
  rw [← integral_const_mul]
  have hI1 : IntegrableOn (fun v => v ^ j * Sb v) (Ioi V) :=
    (integrableOn_pow_mul_Sb j hj).mono_set (Ioi_subset_Ioi hV)
  have hI2 : IntegrableOn (fun v => v ^ (n + j) * Sb v) (Ioi V) :=
    (integrableOn_pow_mul_Sb (n + j) (by omega)).mono_set (Ioi_subset_Ioi hV)
  refine setIntegral_mono_on (hI1.const_mul _) hI2 measurableSet_Ioi (fun v hv => ?_)
  have hv' : V < v := hv
  have hv0 : 0 < v := lt_of_le_of_lt hV hv'
  have hS := (Sb_pos hv0).le
  have h1 : V ^ n ≤ v ^ n := pow_le_pow_left₀ hV hv'.le n
  calc V ^ n * (v ^ j * Sb v) ≤ v ^ n * (v ^ j * Sb v) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg hv0.le j) hS)
    _ = v ^ (n + j) * Sb v := by ring

theorem Fbt_le_inv_sq (m : ℕ) (hm : 1 ≤ m) {V : ℝ} (hV : 0 ≤ V) :
    Fbt m V ≤ (Fbt m 0 + Fbt (2 + m) 0) * (1 + V ^ 2)⁻¹ := by
  have h1 := pow_mul_Fbt_le 2 m hm hV
  have h2 := Fbt_le (2 + m) (by omega) hV
  have h3 := Fbt_le m hm hV
  have hpos : 0 < 1 + V ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have e : Fbt m V * (1 + V ^ 2) = Fbt m V + V ^ 2 * Fbt m V := by ring
  rw [e]
  linarith

theorem integrableOn_pow_mul_Fbt (n j : ℕ) (hj : 1 ≤ j) :
    IntegrableOn (fun V => V ^ n * Fbt j V) (Ioi 0) := by
  have hg : IntegrableOn (fun V : ℝ => (Fbt (n + j) 0 + Fbt (2 + (n + j)) 0) * (1 + V ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul _
  refine Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun V => V ^ n * Fbt j V) (Ioi 0) :=
      (continuousOn_pow n).mul (continuousOn_Fbt j hj)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_)
    have hV0 : 0 < V := hV
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hV0.le n) (Fbt_nonneg j hV0.le))]
    exact (pow_mul_Fbt_le n j hj hV0.le).trans (Fbt_le_inv_sq (n + j) (by omega) hV0.le)

/-- **Moments of the Bose tails**: `∫₀^∞ V^n F̃_j(V) dV = F̃_{n+1+j}(0)/(n+1)`. -/
theorem integral_pow_mul_Fbt (n j : ℕ) (hj : 1 ≤ j) :
    ∫ V in Ioi (0 : ℝ), V ^ n * Fbt j V = Fbt (n + 1 + j) 0 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun V => V ^ (n + 1) / ((n : ℝ) + 1) * Fbt j V)
      (x ^ n * Fbt j x - x ^ (n + 1 + j) * Sb x / ((n : ℝ) + 1)) x := by
    intro x hx
    have hd : HasDerivAt (fun V : ℝ => V ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
      have h := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
      convert h using 1
      rw [Nat.add_sub_cancel, eq_div_iff hn.ne']
      push_cast
      ring
    have h := hd.mul (hasDerivAt_Fbt j hj hx)
    convert h using 1
    ring
  have hcont : ContinuousWithinAt (fun V => V ^ (n + 1) / ((n : ℝ) + 1) * Fbt j V) (Ici 0) 0 :=
    (((continuous_pow (n + 1)).div_const ((n : ℝ) + 1)).continuousAt.continuousWithinAt).mul
      (continuousWithinAt_Fbt j hj)
  have hlim : Tendsto (fun V => V ^ (n + 1) / ((n : ℝ) + 1) * Fbt j V) atTop (𝓝 0) := by
    have hup : Tendsto (fun V => Fbt (n + 1 + j) V / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_Fbt_atTop (n + 1 + j) (by omega)).div_const ((n : ℝ) + 1)
      rwa [zero_div] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with V hV
      exact mul_nonneg (div_nonneg (pow_nonneg hV _) hn.le) (Fbt_nonneg j hV)
    · filter_upwards [eventually_ge_atTop 0] with V hV
      have h := pow_mul_Fbt_le (n + 1) j hj hV
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h hn.le
  have hI1 := integrableOn_pow_mul_Fbt n j hj
  have hI2 : IntegrableOn (fun x => x ^ (n + 1 + j) * Sb x / ((n : ℝ) + 1)) (Ioi 0) :=
    (integrableOn_pow_mul_Sb (n + 1 + j) (by omega)).div_const _
  have h : ∫ x in Ioi (0 : ℝ), (x ^ n * Fbt j x - x ^ (n + 1 + j) * Sb x / ((n : ℝ) + 1))
      = 0 - (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) * Fbt j 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hI1.sub hI2) hlim
  rw [integral_sub hI1 hI2, integral_div] at h
  have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
  rw [h0, zero_div, zero_mul, sub_zero] at h
  have hF : ∫ x in Ioi (0 : ℝ), x ^ (n + 1 + j) * Sb x = Fbt (n + 1 + j) 0 := rfl
  rw [hF] at h
  linarith

/-- The Bose double integral `J(a,b) = ∫₀^∞ V^a S(V) F̃_b(V) dV`. -/
noncomputable def Jb (a b : ℕ) : ℝ := ∫ V in Ioi (0 : ℝ), V ^ a * Sb V * Fbt b V

theorem integrableOn_Jb (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn (fun V => V ^ a * Sb V * Fbt b V) (Ioi 0) := by
  have hg := (integrableOn_pow_mul_Sb a ha).mul_const (Fbt b 0)
  refine Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun V => V ^ a * Sb V * Fbt b V) (Ioi 0) :=
      ((continuousOn_pow a).mul continuousOn_Sb).mul (continuousOn_Fbt b hb)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun V hV => ?_)
    have hV0 : 0 < V := hV
    have h1 : 0 ≤ V ^ a * Sb V := mul_nonneg (pow_nonneg hV0.le a) (Sb_pos hV0).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (Fbt_nonneg b hV0.le))]
    exact mul_le_mul_of_nonneg_left (Fbt_le b hb hV0.le) h1

/-- **The shuffle relation**: `J(a,b) + J(b,a) = M(a+1) M(b+1)`. -/
theorem Jb_shuffle (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Jb a b + Jb b a = Fbt a 0 * Fbt b 0 := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun V => Fbt a V * Fbt b V)
      (-(x ^ a * Sb x * Fbt b x) - x ^ b * Sb x * Fbt a x) x := by
    intro x hx
    have h := (hasDerivAt_Fbt a ha hx).mul (hasDerivAt_Fbt b hb hx)
    convert h using 1
    ring
  have hcont : ContinuousWithinAt (fun V => Fbt a V * Fbt b V) (Ici 0) 0 :=
    (continuousWithinAt_Fbt a ha).mul (continuousWithinAt_Fbt b hb)
  have hlim : Tendsto (fun V => Fbt a V * Fbt b V) atTop (𝓝 0) := by
    have h := (tendsto_Fbt_atTop a ha).mul (tendsto_Fbt_atTop b hb)
    rwa [mul_zero] at h
  have hI1 : IntegrableOn (fun x => -(x ^ a * Sb x * Fbt b x)) (Ioi 0) := (integrableOn_Jb a b ha hb).neg
  have hI2 := integrableOn_Jb b a hb ha
  have h : ∫ x in Ioi (0 : ℝ), (-(x ^ a * Sb x * Fbt b x) - x ^ b * Sb x * Fbt a x) = 0 - Fbt a 0 * Fbt b 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hI1.sub hI2) hlim
  rw [integral_sub hI1 hI2, integral_neg] at h
  unfold Jb
  linarith

end Tower.C6
