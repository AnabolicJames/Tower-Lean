import Mathlib
import Tower.C6.FLRegroup

/-!
# The Gram rung, step 10 (part 1): the two-parameter `q`-series and the letters `H_K`

`qc a b x Z = Σ_{m,n ≥ 1} m^a n^b cos(2πmx) e^{-2πmnZ}` and `qs a b x Z` (with `sin`), for `Z > 0`.  The line letters are
`lc k = qc 0 (k-1)`, `ls k = qs 0 (k-1)` (power on `n`); the letters `H_K(x, Z) = Hq K x Z` carry the power on `m`:
`Hq K = qc (K-1) 0` for even `K`, `qs (K-1) 0` for odd `K`.  Differentiation in `x` raises the power of `m`:
`∂ₓ qc a b = -2π qs (a+1) b`, `∂ₓ qs a b = 2π qc (a+1) b` (`hasDerivAt_qc_x`, `hasDerivAt_qs_x`), so
`∂ₓ Hq K = sK K · 2π · Hq (K+1)` with `sK K = -1` (`K` even), `1` (`K` odd) (`hasDerivAt_Hq_x`).  Bounds by the majorant
`mnS a b Z`, parity in `x`, continuity in `Z`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `qc a b x Z = Σ_{m,n ≥ 1} m^a n^b cos(2πmx) e^{-2πmnZ}`. -/
noncomputable def qc (a b : ℕ) (x Z : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p

/-- `qs a b x Z = Σ_{m,n ≥ 1} m^a n^b sin(2πmx) e^{-2πmnZ}`. -/
noncomputable def qs (a b : ℕ) (x Z : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p

theorem qc_term_le (a b : ℕ) (x Z : ℝ) (p : ℕ × ℕ) :
    ‖((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p‖
      ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p := by
  have h := abs_term_le (c := 1) (A := ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b)
    (t := Real.cos (2 * π * ((p.1 : ℝ) + 1) * x)) (e := ew Z p) zero_le_one (by positivity)
    (Real.abs_cos_le_one _) (ew_pos Z p).le
  simpa only [one_mul, Real.norm_eq_abs] using h

theorem qs_term_le (a b : ℕ) (x Z : ℝ) (p : ℕ × ℕ) :
    ‖((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p‖
      ≤ ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew Z p := by
  have h := abs_term_le (c := 1) (A := ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b)
    (t := Real.sin (2 * π * ((p.1 : ℝ) + 1) * x)) (e := ew Z p) zero_le_one (by positivity)
    (Real.abs_sin_le_one _) (ew_pos Z p).le
  simpa only [one_mul, Real.norm_eq_abs] using h

theorem summable_qc_term (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) : Summable fun p : ℕ × ℕ =>
    ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p :=
  Summable.of_norm_bounded (summable_mn a b hZ) (qc_term_le a b x Z)

theorem summable_qs_term (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) : Summable fun p : ℕ × ℕ =>
    ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p :=
  Summable.of_norm_bounded (summable_mn a b hZ) (qs_term_le a b x Z)

theorem abs_qc_le (a b : ℕ) (x : ℝ) {Z : ℝ} (hZ : 0 < Z) : |qc a b x Z| ≤ mnS a b Z := by
  have h := tsum_of_norm_bounded (summable_mn a b hZ).hasSum (qc_term_le a b x Z)
  rw [Real.norm_eq_abs] at h
  exact h

theorem abs_qs_le (a b : ℕ) (x : ℝ) {Z : ℝ} (hZ : 0 < Z) : |qs a b x Z| ≤ mnS a b Z := by
  have h := tsum_of_norm_bounded (summable_mn a b hZ).hasSum (qs_term_le a b x Z)
  rw [Real.norm_eq_abs] at h
  exact h

/-! ### Differentiation in `x` -/

/-- **`∂ₓ qc a b = -2π qs (a+1) b`.** -/
theorem hasDerivAt_qc_x (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun x => qc a b x Z) (-(2 * π) * qs (a + 1) b x Z) x := by
  have hu := (summable_mn (a + 1) b hZ).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (x' : ℝ), HasDerivAt
      (fun x => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p)
      (-(2 * π) * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew Z p)) x' := by
    intro p x'
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * ((p.1 : ℝ) + 1) * x) (2 * π * ((p.1 : ℝ) + 1)) x' := by
      simpa using (hasDerivAt_id x').const_mul (2 * π * ((p.1 : ℝ) + 1))
    have h2 := (h1.cos.const_mul (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b)).mul_const (ew Z p)
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (x' : ℝ),
      ‖-(2 * π) * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew Z p)‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * ew Z p) := by
    intro p x'
    rw [norm_mul, norm_neg, Real.norm_of_nonneg Real.two_pi_pos.le]
    exact mul_le_mul_of_nonneg_left (qs_term_le (a + 1) b x' Z p) Real.two_pi_pos.le
  have key := hasDerivAt_tsum hu hg hg' (summable_qc_term a b hZ x) x
  have e : (∑' p : ℕ × ℕ, -(2 * π) * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b
      * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p)) = -(2 * π) * qs (a + 1) b x Z := tsum_mul_left
  rw [← e]
  exact key

/-- **`∂ₓ qs a b = 2π qc (a+1) b`.** -/
theorem hasDerivAt_qs_x (a b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun x => qs a b x Z) (2 * π * qc (a + 1) b x Z) x := by
  have hu := (summable_mn (a + 1) b hZ).mul_left (2 * π)
  have hg : ∀ (p : ℕ × ℕ) (x' : ℝ), HasDerivAt
      (fun x => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p)
      (2 * π * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew Z p)) x' := by
    intro p x'
    have h1 : HasDerivAt (fun x : ℝ => 2 * π * ((p.1 : ℝ) + 1) * x) (2 * π * ((p.1 : ℝ) + 1)) x' := by
      simpa using (hasDerivAt_id x').const_mul (2 * π * ((p.1 : ℝ) + 1))
    have h2 := (h1.sin.const_mul (((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b)).mul_const (ew Z p)
    refine h2.congr_deriv ?_
    ring
  have hg' : ∀ (p : ℕ × ℕ) (x' : ℝ),
      ‖2 * π * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x')
        * ew Z p)‖ ≤ 2 * π * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b * ew Z p) := by
    intro p x'
    rw [norm_mul, Real.norm_of_nonneg Real.two_pi_pos.le]
    exact mul_le_mul_of_nonneg_left (qc_term_le (a + 1) b x' Z p) Real.two_pi_pos.le
  have key := hasDerivAt_tsum hu hg hg' (summable_qs_term a b hZ x) x
  have e : (∑' p : ℕ × ℕ, 2 * π * (((p.1 : ℝ) + 1) ^ (a + 1) * ((p.2 : ℝ) + 1) ^ b
      * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p)) = 2 * π * qc (a + 1) b x Z := tsum_mul_left
  rw [← e]
  exact key

/-! ### The line letters and the derivative letters in this notation -/

theorem lc_eq_qc (k : ℕ) (x y : ℝ) : lc k x y = qc 0 (k - 1) x y := by
  have e : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p
      = ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    intro p
    rw [pow_zero, one_mul]
  unfold lc qc
  exact tsum_congr e

theorem ls_eq_qs (k : ℕ) (x y : ℝ) : ls k x y = qs 0 (k - 1) x y := by
  have e : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p
      = ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p := by
    intro p
    rw [pow_zero, one_mul]
  unfold ls qs
  exact tsum_congr e

theorem dS_eq_qs (k : ℕ) (x y : ℝ) : dS k x y = -(2 * π) * qs 1 k x y := by
  have e : ∀ p : ℕ × ℕ,
      -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p
      = -(2 * π) * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) := by
    intro p
    ring
  unfold dS qs
  exact (tsum_congr e).trans tsum_mul_left

theorem dC_eq_qc (k : ℕ) (x y : ℝ) : dC k x y = 2 * π * qc 1 k x y := by
  have e : ∀ p : ℕ × ℕ,
      2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p
      = 2 * π * (((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) := by
    intro p
    ring
  unfold dC qc
  exact (tsum_congr e).trans tsum_mul_left

/-! ### Parity in `x` -/

theorem qc_neg (a b : ℕ) (x Z : ℝ) : qc a b (-x) Z = qc a b x Z := by
  have e : ∀ p : ℕ × ℕ,
      ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * -x) * ew Z p
      = ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p := by
    intro p
    rw [show 2 * π * ((p.1 : ℝ) + 1) * -x = -(2 * π * ((p.1 : ℝ) + 1) * x) from by ring, Real.cos_neg]
  unfold qc
  exact tsum_congr e

theorem qs_neg (a b : ℕ) (x Z : ℝ) : qs a b (-x) Z = -qs a b x Z := by
  have e : ∀ p : ℕ × ℕ,
      ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * -x) * ew Z p
      = -(((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z p) := by
    intro p
    rw [show 2 * π * ((p.1 : ℝ) + 1) * -x = -(2 * π * ((p.1 : ℝ) + 1) * x) from by ring, Real.sin_neg]
    ring
  unfold qs
  exact (tsum_congr e).trans tsum_neg

theorem qs_zero (a b : ℕ) (Z : ℝ) : qs a b 0 Z = 0 := by
  have e : ∀ p : ℕ × ℕ,
      ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * Real.sin (2 * π * ((p.1 : ℝ) + 1) * 0) * ew Z p = 0 := by
    intro p
    rw [mul_zero, Real.sin_zero, mul_zero, zero_mul]
  unfold qs
  exact (tsum_congr e).trans tsum_zero

/-! ### Continuity in `Z` -/

theorem continuous_ew (p : ℕ × ℕ) : Continuous (fun Z : ℝ => ew Z p) := by
  unfold ew
  fun_prop

theorem continuousOn_qc (a b : ℕ) (x : ℝ) : ContinuousOn (fun Z => qc a b x Z) (Ioi 0) := by
  intro Z hZ
  have hZ0 : (0 : ℝ) < Z := hZ
  have hZ2 : 0 < Z / 2 := half_pos hZ0
  have hc : ContinuousOn (fun Z' => ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b
      * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z' p) (Ici (Z / 2)) := by
    refine continuousOn_tsum
      (u := fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew (Z / 2) p)
      (fun p => (continuous_const.mul (continuous_ew p)).continuousOn) (summable_mn a b hZ2)
      (fun p Z' hZ' => ?_)
    exact (qc_term_le a b x Z' p).trans (mul_le_mul_of_nonneg_left (ew_anti hZ' p) (by positivity))
  have hc' : ContinuousOn (fun Z' => qc a b x Z') (Ici (Z / 2)) := hc
  exact (hc'.continuousAt (Ici_mem_nhds (by linarith : Z / 2 < Z))).continuousWithinAt

theorem continuousOn_qs (a b : ℕ) (x : ℝ) : ContinuousOn (fun Z => qs a b x Z) (Ioi 0) := by
  intro Z hZ
  have hZ0 : (0 : ℝ) < Z := hZ
  have hZ2 : 0 < Z / 2 := half_pos hZ0
  have hc : ContinuousOn (fun Z' => ∑' p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b
      * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew Z' p) (Ici (Z / 2)) := by
    refine continuousOn_tsum
      (u := fun p : ℕ × ℕ => ((p.1 : ℝ) + 1) ^ a * ((p.2 : ℝ) + 1) ^ b * ew (Z / 2) p)
      (fun p => (continuous_const.mul (continuous_ew p)).continuousOn) (summable_mn a b hZ2)
      (fun p Z' hZ' => ?_)
    exact (qs_term_le a b x Z' p).trans (mul_le_mul_of_nonneg_left (ew_anti hZ' p) (by positivity))
  have hc' : ContinuousOn (fun Z' => qs a b x Z') (Ici (Z / 2)) := hc
  exact (hc'.continuousAt (Ici_mem_nhds (by linarith : Z / 2 < Z))).continuousWithinAt

/-! ### The letters `H_K` -/

/-- `H_K(x, Z) = Σ_{m,n ≥ 1} m^{K-1} cos(2πmx) e^{-2πmnZ}` for even `K`, with `sin` for odd `K`. -/
noncomputable def Hq (K : ℕ) (x Z : ℝ) : ℝ := if Even K then qc (K - 1) 0 x Z else qs (K - 1) 0 x Z

/-- The sign of the `x`-derivative of `H_K`: `-1` for even `K`, `1` for odd `K`. -/
noncomputable def sK (K : ℕ) : ℝ := if Even K then -1 else 1

theorem sK_of_even {K : ℕ} (h : Even K) : sK K = -1 := by
  unfold sK
  exact if_pos h

theorem sK_of_odd {K : ℕ} (h : ¬ Even K) : sK K = 1 := by
  unfold sK
  exact if_neg h

theorem Hq_of_even {K : ℕ} (h : Even K) (x Z : ℝ) : Hq K x Z = qc (K - 1) 0 x Z := by
  unfold Hq
  exact if_pos h

theorem Hq_of_odd {K : ℕ} (h : ¬ Even K) (x Z : ℝ) : Hq K x Z = qs (K - 1) 0 x Z := by
  unfold Hq
  exact if_neg h

theorem Hq_succ_of_even {j : ℕ} (h : Even (j + 1)) (x Z : ℝ) : Hq (j + 1) x Z = qc j 0 x Z := by
  rw [Hq_of_even h, Nat.add_sub_cancel]

theorem Hq_succ_of_odd {j : ℕ} (h : ¬ Even (j + 1)) (x Z : ℝ) : Hq (j + 1) x Z = qs j 0 x Z := by
  rw [Hq_of_odd h, Nat.add_sub_cancel]

/-- **`∂ₓ H_K = sK K · 2π · H_{K+1}`** (`K = j + 1 ≥ 1`). -/
theorem hasDerivAt_Hq_x (j : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun x => Hq (j + 1) x Z) (sK (j + 1) * (2 * π) * Hq (j + 1 + 1) x Z) x := by
  by_cases h : Even (j + 1)
  · have h' : ¬ Even (j + 1 + 1) := by
      rw [Nat.even_iff] at h ⊢
      omega
    have hf : (fun x => Hq (j + 1) x Z) = fun x => qc j 0 x Z :=
      funext (fun x' => Hq_succ_of_even h x' Z)
    rw [hf, sK_of_even h, Hq_succ_of_odd h' x Z]
    refine (hasDerivAt_qc_x j 0 hZ x).congr_deriv ?_
    ring
  · have h' : Even (j + 1 + 1) := by
      rw [Nat.even_iff] at h ⊢
      omega
    have hf : (fun x => Hq (j + 1) x Z) = fun x => qs j 0 x Z :=
      funext (fun x' => Hq_succ_of_odd h x' Z)
    rw [hf, sK_of_odd h, Hq_succ_of_even h' x Z]
    refine (hasDerivAt_qs_x j 0 hZ x).congr_deriv ?_
    ring

/-- `H_K(-x) = (-1)^K H_K(x)`, written with `sK`. -/
theorem Hq_neg (K : ℕ) (x Z : ℝ) : Hq K (-x) Z = -sK K * Hq K x Z := by
  by_cases h : Even K
  · rw [Hq_of_even h, Hq_of_even h, sK_of_even h, qc_neg]
    ring
  · rw [Hq_of_odd h, Hq_of_odd h, sK_of_odd h, qs_neg]
    ring

theorem abs_Hq_le (K : ℕ) (x : ℝ) {Z : ℝ} (hZ : 0 < Z) : |Hq K x Z| ≤ mnS (K - 1) 0 Z := by
  by_cases h : Even K
  · rw [Hq_of_even h]
    exact abs_qc_le (K - 1) 0 x hZ
  · rw [Hq_of_odd h]
    exact abs_qs_le (K - 1) 0 x hZ

theorem continuousOn_Hq (K : ℕ) (x : ℝ) : ContinuousOn (fun Z => Hq K x Z) (Ioi 0) := by
  by_cases h : Even K
  · have hf : (fun Z => Hq K x Z) = fun Z => qc (K - 1) 0 x Z := funext (fun Z => Hq_of_even h x Z)
    rw [hf]
    exact continuousOn_qc (K - 1) 0 x
  · have hf : (fun Z => Hq K x Z) = fun Z => qs (K - 1) 0 x Z := funext (fun Z => Hq_of_odd h x Z)
    rw [hf]
    exact continuousOn_qs (K - 1) 0 x

end Tower.C6
