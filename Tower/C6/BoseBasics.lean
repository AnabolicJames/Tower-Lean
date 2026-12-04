import Mathlib
import Tower.C6.RIoneLetter
import Tower.C6.FourierMellin

/-!
# Wave C6-L113: Bose integrals, basics

The fL side of the anchor, step 5 (design v3, A5).  For the Bose kernel `S(Z) = 1/(e^{2πZ} - 1)`:
`S(Z) ≤ e^{-2πZ}(1 + 1/(2πZ))` (**`Sb_le_exp`**), `Z^n S(Z)` is integrable on `(0, ∞)` for `n ≥ 1`
(**`integrableOn_pow_mul_Sb`**), and **`mellin_Sb`**: `∫₀^∞ Z^n S(Z) dZ = n!/(2π)^{n+1} ζ(n+1)` (by `mellin_gen` with the
coefficient `[m = 0]`).  The tails `F̃_a(V) = ∫_V^∞ v^a S(v) dv` (**`Fbt`**) satisfy `0 ≤ F̃_a(V) ≤ F̃_a(0)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem Sb_le_exp {Z : ℝ} (hZ : 0 < Z) : Sb Z ≤ Real.exp (-(2 * π * Z)) * (1 + 1 / (2 * π * Z)) := by
  have ht : 0 < 2 * π * Z := by have := Real.pi_pos; positivity
  set t := 2 * π * Z with htdef
  have hE1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hE : 1 < Real.exp t := by linarith
  have hEp : 0 < Real.exp t := Real.exp_pos t
  have hEm : 0 < Real.exp t - 1 := by linarith
  have hinv : Real.exp (-t) = 1 / Real.exp t := by rw [Real.exp_neg, one_div]
  unfold Sb
  rw [← htdef, hinv, div_le_iff₀ hEm]
  have e : 1 / Real.exp t * (1 + 1 / t) * (Real.exp t - 1) = (Real.exp t - 1) * (t + 1) / (Real.exp t * t) := by
    field_simp
  rw [e, le_div_iff₀ (mul_pos hEp ht)]
  nlinarith

theorem continuousOn_Sb : ContinuousOn Sb (Ioi 0) := by
  have hg : Continuous (fun v : ℝ => Real.exp (2 * π * v) - 1) := by fun_prop
  have hne : ∀ v ∈ Ioi (0 : ℝ), Real.exp (2 * π * v) - 1 ≠ 0 := by
    intro v hv
    have hv0 : (0 : ℝ) < v := hv
    have : 1 < Real.exp (2 * π * v) := Real.one_lt_exp_iff.mpr (by have := Real.pi_pos; positivity)
    linarith
  have h : ContinuousOn (fun v : ℝ => (1 : ℝ) / (Real.exp (2 * π * v) - 1)) (Ioi 0) :=
    continuousOn_const.div hg.continuousOn hne
  exact h

theorem integrableOn_pow_mul_Sb (n : ℕ) (hn : 1 ≤ n) : IntegrableOn (fun Z => Z ^ n * Sb Z) (Ioi 0) := by
  have hc : 0 < 2 * π := by have := Real.pi_pos; positivity
  have h1 := integrableOn_pow_mul_exp_neg hc n
  have h2 := (integrableOn_pow_mul_exp_neg hc (n - 1)).const_mul (1 / (2 * π))
  have hg := h1.add h2
  refine Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun Z => Z ^ n * Sb Z) (Ioi 0) := (continuousOn_pow n).mul continuousOn_Sb
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun Z hZ => ?_)
    have hZ0 : 0 < Z := hZ
    have hS := Sb_le_exp hZ0
    have hSp := Sb_pos hZ0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hZ0.le n) hSp.le)]
    have hpow : Z ^ n = Z * Z ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hE : 0 ≤ Real.exp (-(2 * π * Z)) := (Real.exp_pos _).le
    calc Z ^ n * Sb Z ≤ Z ^ n * (Real.exp (-(2 * π * Z)) * (1 + 1 / (2 * π * Z))) :=
          mul_le_mul_of_nonneg_left hS (pow_nonneg hZ0.le n)
      _ = Z ^ n * Real.exp (-(2 * π * Z)) + 1 / (2 * π) * (Z ^ (n - 1) * Real.exp (-(2 * π * Z))) := by
          rw [hpow]
          have hZi : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ0.ne'
          rw [one_div (2 * π * Z), mul_inv]
          linear_combination (Z ^ (n - 1) * Real.exp (-(2 * π * Z)) * (2 * π)⁻¹) * hZi

theorem Sb_eq_tsum_ind {Z : ℝ} (hZ : 0 < Z) :
    Sb Z = ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ 0 * (if p.1 = 0 then (1 : ℝ) else 0) * ew Z p := by
  have hs : Summable fun p : ℕ × ℕ =>
      ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ 0 * (if p.1 = 0 then (1 : ℝ) else 0) * ew Z p := by
    refine (summable_mn 0 0 hZ).of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    · have := ew_pos Z p
      split_ifs <;> positivity
    · have := ew_pos Z p
      split_ifs
      · simp
      · simp only [mul_zero, zero_mul]
        positivity
  rw [hs.tsum_prod, tsum_eq_single 0]
  · simp only [pow_zero, one_mul, mul_one, ↓reduceIte]
    have h := (hasSum_Sb hZ).tsum_eq
    rw [← h]
    refine tsum_congr (fun n => ?_)
    unfold ew
    congr 1
    push_cast
    ring
  · intro m hm
    simp [hm]

/-- **`∫₀^∞ Z^n S(Z) dZ = n!/(2π)^{n+1} ζ(n+1)`**, `n ≥ 1`. -/
theorem mellin_Sb (n : ℕ) (hn : 1 ≤ n) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Sb Z = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) := by
  have h : ∫ Z in Ioi (0 : ℝ), Z ^ n * ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ 0
          * (if p.1 = 0 then (1 : ℝ) else 0) * ew Z p
        = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1 - 0)
          * ∑' m : ℕ, (if m = 0 then (1 : ℝ) else 0) / ((m : ℝ) + 1) ^ (n + 1 - 0) :=
    mellin_gen 0 0 n (by omega) (by omega) (T := fun m => if m = 0 then (1 : ℝ) else 0) (C := 1)
      (fun m => by split_ifs <;> simp)
  have hL : ∫ Z in Ioi (0 : ℝ), Z ^ n * Sb Z
      = ∫ Z in Ioi (0 : ℝ), Z ^ n * ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ 0
          * (if p.1 = 0 then (1 : ℝ) else 0) * ew Z p :=
    setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => by rw [Sb_eq_tsum_ind hZ])
  have hT : ∑' m : ℕ, (if m = 0 then (1 : ℝ) else 0) / ((m : ℝ) + 1) ^ (n + 1 - 0) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      simp [hm]
  rw [hL, h, hT, Nat.sub_zero, mul_one]

/-- The Bose tail `F̃_a(V) = ∫_V^∞ v^a S(v) dv`. -/
noncomputable def Fbt (a : ℕ) (V : ℝ) : ℝ := ∫ v in Ioi V, v ^ a * Sb v

theorem Fbt_nonneg (a : ℕ) {V : ℝ} (hV : 0 ≤ V) : 0 ≤ Fbt a V := by
  unfold Fbt
  refine setIntegral_nonneg measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := lt_of_le_of_lt hV hv
  exact mul_nonneg (pow_nonneg hv0.le a) (Sb_pos hv0).le

theorem Fbt_le (a : ℕ) (ha : 1 ≤ a) {V : ℝ} (hV : 0 ≤ V) : Fbt a V ≤ Fbt a 0 := by
  unfold Fbt
  refine setIntegral_mono_set (integrableOn_pow_mul_Sb a ha) ?_ ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 < v := hv
    exact mul_nonneg (pow_nonneg hv0.le a) (Sb_pos hv0).le
  · exact (Ioi_subset_Ioi hV).eventuallySubset

theorem Fbt_zero (a : ℕ) (ha : 1 ≤ a) : Fbt a 0 = (a.factorial : ℝ) / (2 * π) ^ (a + 1) * zr (a + 1) :=
  mellin_Sb a ha

end Tower.C6
