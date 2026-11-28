import Mathlib
import Tower.C6.QTS
import Tower.RV6.BPHm

/-!
# RungQQa, step Q5: the model `H_M(s) = 18 [P₄ Λ(0) + 2 P₃ T₁ + P₂ T₂]`

`g_M(t) = 3 L_c(t)²/t` (`gM`), `L_c = a₀ - log t`, is the model of `G = -F'` at `0`, and
`H_M(s) = ∫_{(0,1]} ∫_{(0,1]} g_M(τ) g_M(t) k_H(s,τ,t)` (`HM`); this file is the copy of part 1's `hM`
(`BPHm.lean`, `g_L = 2 L_c/t`) for `g_M`.

* `∫₀¹ x^{c-1} (-log x)^j dx = j!/c^{j+1}` for every `j` (`integral_rpow_neg_log_pow`), so
  `∫₀¹ x^{s-1} L_c(x)^k dx = P_k(s) = Σ_{i ≤ k} C(k,i) a₀^{k-i} i!/s^{i+1}` (`integral_Lc_pow`).
* `∫₀¹ h_s(r²) log² r dr/r = T₂(s) = Σ_n b_{n+1}(s)²/(4(n+1)³)` (`integral_hS_log_sq`).
* For `0 < x ≤ 1`: `∫₀^x g_M(y) k_H(x,y) dy = 3 x^s (L_c(x)² Λ(0) + 2 L_c(x) T₁ + T₂)` (`region_integralM`; `y = x r`).
* **`HM_eq`**: `H_M(s) = 18 [P₄(s) Λ(0) + 2 P₃(s) T₁(s) + P₂(s) T₂(s)]` for `0 < s ≤ 1`.
-/

namespace Tower.C6

open Real MeasureTheory Set Filter Topology
open Tower.RV6 (a0 Lc Eb hS kerH lamS t1S bk Lc_pos Lc_le_Eb integrableOn_Eb_pow_rpow integral_rpow_Ioc01
  continuousOn_Icc01_of rpow_tendsto_zero_nhdsGT integrableOn_rpow_log_sq integral_rpow_log_sq hS_eq_tsum
  hS_nonneg_le_one hS_le_sq continuous_hS bk_sq_le summable_zN integrableOn_hS_sq integral_hS_rpow
  integrableOn_hS_log integral_hS_log kerH_eq_le kerH_le_left kerH_nonneg kerH_symm continuous_kerH
  continuousOn_mul_kerH)

/-! ## Logarithmic moments -/

/-- `x^c (-log x)^m → 0` as `x → 0+`, `c > 0`. -/
theorem tendsto_rpow_mul_neg_log_pow (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ c * (-Real.log x) ^ m) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with h | hm
  · subst h
    simpa using rpow_tendsto_zero_nhdsGT hc
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h1 := tendsto_log_mul_rpow_nhdsGT_zero (div_pos hc hm')
    have h2 : Tendsto (fun x : ℝ => (-(Real.log x * x ^ (c / (m : ℝ)))) ^ m) (𝓝[>] 0) (𝓝 ((-0 : ℝ) ^ m)) :=
      h1.neg.pow m
    rw [neg_zero, zero_pow hm.ne'] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have e : (x ^ (c / (m : ℝ))) ^ m = x ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, div_mul_cancel₀ c hm'.ne']
    rw [← neg_mul, mul_pow, e]
    exact mul_comm _ _

theorem neg_log_le_Eb {x : ℝ} (hx : 0 < x) : -Real.log x ≤ Eb x := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : Eb x = 1 + (Real.log 2 - Real.log x) := by
    unfold Eb
    rw [Real.log_div two_ne_zero hx.ne']
  rw [e]
  linarith

theorem integrableOn_rpow_neg_log_pow (j : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (c - 1) * (-Real.log x) ^ j) (Ioc 0 1) := by
  have hb : IntegrableOn (fun x : ℝ => Eb x ^ j * x ^ (c - 1)) (Ioc 0 1) :=
    integrableOn_Eb_pow_rpow (by linarith)
  refine Integrable.mono' hb ?_ (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact (ContinuousOn.rpow_const (continuousOn_id (s := Ioc (0 : ℝ) 1))
        (fun x hx => Or.inl (show (0 : ℝ) < x from hx.1).ne')).mul
      ((Real.continuousOn_log.mono
        (fun x (hx : x ∈ Ioc (0 : ℝ) 1) => (show (0 : ℝ) < x from hx.1).ne')).neg.pow j)
  · have hx0 : (0 : ℝ) < x := hx.1
    have hl : 0 ≤ -Real.log x := neg_nonneg.2 (Real.log_nonpos hx0.le hx.2)
    have hp : 0 ≤ x ^ (c - 1) := Real.rpow_nonneg hx0.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (pow_nonneg hl j)), mul_comm (Eb x ^ j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl (neg_log_le_Eb hx0) j) hp

/-- **`∫₀¹ x^{c-1} (-log x)^j dx = j!/c^{j+1}`** for `c > 0`. -/
theorem integral_rpow_neg_log_pow (j : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioc (0 : ℝ) 1, x ^ (c - 1) * (-Real.log x) ^ j = (j.factorial : ℝ) / c ^ (j + 1) := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [integral_rpow_Ioc01 (by linarith : (-1 : ℝ) < c - 1), sub_add_cancel]
    simp
  | succ j ih =>
    have hcne : c ≠ 0 := hc.ne'
    have iA := integrableOn_rpow_neg_log_pow (j + 1) hc
    have iB := integrableOn_rpow_neg_log_pow j hc
    have hF0 : Tendsto (fun x : ℝ => x ^ c * (-Real.log x) ^ (j + 1)) (𝓝[>] 0)
        (𝓝 ((fun x : ℝ => x ^ c * (-Real.log x) ^ (j + 1)) 0)) := by
      have h := tendsto_rpow_mul_neg_log_pow (j + 1) hc
      convert h using 2
      simp [Real.zero_rpow hcne]
    have hcont : ContinuousOn (fun x : ℝ => x ^ c * (-Real.log x) ^ (j + 1)) (Icc 0 1) :=
      continuousOn_Icc01_of hF0 (fun x hx => (Real.continuousAt_rpow_const x c (Or.inl hx.ne')).mul
        ((Real.continuousAt_log hx.ne').neg.pow (j + 1)))
    have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ c * (-Real.log x) ^ (j + 1))
        (c * (x ^ (c - 1) * (-Real.log x) ^ (j + 1)) - ((j : ℝ) + 1) * (x ^ (c - 1) * (-Real.log x) ^ j)) x := by
      intro x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1 : HasDerivAt (fun x : ℝ => x ^ c) (c * x ^ (c - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hx0)
      have h2 : HasDerivAt (fun x : ℝ => -Real.log x) (-x⁻¹) x := (Real.hasDerivAt_log hx0).neg
      have h3 : HasDerivAt (fun x : ℝ => (-Real.log x) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (-Real.log x) ^ (j + 1 - 1) * -x⁻¹) x := h2.pow (j + 1)
      have h : HasDerivAt (fun x : ℝ => x ^ c * (-Real.log x) ^ (j + 1))
          (c * x ^ (c - 1) * (-Real.log x) ^ (j + 1)
            + x ^ c * (((j + 1 : ℕ) : ℝ) * (-Real.log x) ^ (j + 1 - 1) * -x⁻¹)) x := h1.mul h3
      refine h.congr_deriv ?_
      rw [Nat.add_sub_cancel, Real.rpow_sub_one hx0]
      push_cast
      generalize -Real.log x = L
      ring
    have hint : IntervalIntegrable (fun x : ℝ => c * (x ^ (c - 1) * (-Real.log x) ^ (j + 1))
        - ((j : ℝ) + 1) * (x ^ (c - 1) * (-Real.log x) ^ j)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 ((iA.const_mul c).sub (iB.const_mul _))
    have hftc : ∫ x in (0 : ℝ)..1, (c * (x ^ (c - 1) * (-Real.log x) ^ (j + 1))
        - ((j : ℝ) + 1) * (x ^ (c - 1) * (-Real.log x) ^ j))
        = (1 : ℝ) ^ c * (-Real.log 1) ^ (j + 1) - (0 : ℝ) ^ c * (-Real.log 0) ^ (j + 1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hd hint
    rw [Real.log_one, neg_zero, zero_pow (by omega : j + 1 ≠ 0), mul_zero, Real.zero_rpow hcne, zero_mul,
      sub_zero, intervalIntegral.integral_of_le zero_le_one, integral_sub (iA.const_mul c) (iB.const_mul _),
      integral_const_mul, integral_const_mul, ih] at hftc
    have h1 : (∫ x in Ioc (0 : ℝ) 1, x ^ (c - 1) * (-Real.log x) ^ (j + 1)) * c
        = ((j : ℝ) + 1) * ((j.factorial : ℝ) / c ^ (j + 1)) := by linarith
    rw [eq_div_of_mul_eq hcne h1, Nat.factorial_succ]
    push_cast
    field_simp
    all_goals ring

/-- `P_k(s) = Σ_{i ≤ k} C(k,i) a₀^{k-i} i!/s^{i+1} = ∫₀¹ L_c(x)^k x^{s-1} dx`. -/
noncomputable def Pk (k : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a0 ^ (k - i) * ((i.factorial : ℝ) / s ^ (i + 1))

theorem Lc_pow_expand (k : ℕ) (x s : ℝ) :
    x ^ (s - 1) * Lc x ^ k
      = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a0 ^ (k - i) * (x ^ (s - 1) * (-Real.log x) ^ i) := by
  have e : Lc x = -Real.log x + a0 := by
    unfold Lc
    ring
  rw [e, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  generalize -Real.log x = L
  ring

/-- **`∫₀¹ x^{s-1} L_c(x)^k dx = P_k(s)`** for `s > 0`. -/
theorem integral_Lc_pow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (s - 1) * Lc x ^ k) (Ioc 0 1) ∧
      ∫ x in Ioc (0 : ℝ) 1, x ^ (s - 1) * Lc x ^ k = Pk k s := by
  have hfun : (fun x : ℝ => x ^ (s - 1) * Lc x ^ k)
      = fun x : ℝ => ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * a0 ^ (k - i) * (x ^ (s - 1) * (-Real.log x) ^ i) :=
    funext (fun x => Lc_pow_expand k x s)
  have hint : ∀ i ∈ Finset.range (k + 1), Integrable (fun x : ℝ =>
      (k.choose i : ℝ) * a0 ^ (k - i) * (x ^ (s - 1) * (-Real.log x) ^ i)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun i _ => (integrableOn_rpow_neg_log_pow i hs).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  unfold Pk
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul, integral_rpow_neg_log_pow i hs]

/-! ## `T₂` as an integral -/

/-- `T₂(s) = Σ_n b_{n+1}(s)²/(4(n+1)³)`. -/
noncomputable def t2S (s : ℝ) : ℝ := ∑' n : ℕ, bk s (n + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3)

theorem summable_t2_term {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    Summable (fun n : ℕ => bk s (n + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3)) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _) (by positivity))
    (fun n => ?_) ((summable_zN le_rfl).mul_left (s ^ 2 / 4))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have hd : 1 ≤ 4 * ((n : ℝ) + 1) ^ 3 := by linarith
  exact (div_le_self (sq_nonneg _) hd).trans (bk_sq_le h0 h2 n)

theorem integrableOn_hS_log_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IntegrableOn (fun r : ℝ => hS s (r ^ 2) * (Real.log r * Real.log r / r)) (Ioc 0 1) := by
  have hs2 : s ≤ 2 := by linarith
  have hb := (integrableOn_rpow_log_sq (by norm_num : (0 : ℝ) < 2)).const_mul (s ^ 2 / 2)
  refine Integrable.mono' hb ?_ (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => ?_))
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    have hlog : ContinuousOn Real.log (Ioc (0 : ℝ) 1) :=
      Real.continuousOn_log.mono (fun r (hr : r ∈ Ioc (0 : ℝ) 1) => (show (0 : ℝ) < r from hr.1).ne')
    exact ((continuous_hS hs0).comp (continuous_pow 2)).continuousOn.mul
      ((hlog.mul hlog).div continuousOn_id (fun r (hr : r ∈ Ioc (0 : ℝ) 1) => (show (0 : ℝ) < r from hr.1).ne'))
  · have hr0 : (0 : ℝ) < r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hw1 : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hr1
    have h0 := hS_nonneg_le_one hs0 hs2 (sq_nonneg r) hw1
    have h1 := hS_le_sq hs0 hs2 (sq_nonneg r) hw1
    have hl : 0 ≤ Real.log r * Real.log r / r := div_nonneg (mul_self_nonneg _) hr0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hl), show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one]
    calc hS s (r ^ 2) * (Real.log r * Real.log r / r) ≤ s ^ 2 / 2 * r ^ 2 * (Real.log r * Real.log r / r) :=
          mul_le_mul_of_nonneg_right h1 hl
      _ = s ^ 2 / 2 * (r * (Real.log r * Real.log r)) := by
          field_simp
          all_goals ring

/-- **`∫₀¹ h_s(r²) log² r dr/r = T₂`** for `0 ≤ s ≤ 1`. -/
theorem integral_hS_log_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ r in Ioc (0 : ℝ) 1, hS s (r ^ 2) * (Real.log r * Real.log r / r) = t2S s := by
  have hs2 : s ≤ 2 := by linarith
  have hc : ∀ n : ℕ, (0 : ℝ) < 2 * (n : ℝ) + 2 := fun n => by positivity
  have hpt : ∀ r ∈ Ioo (0 : ℝ) 1, hS s (r ^ 2) * (Real.log r * Real.log r / r)
      = ∑' n : ℕ, bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr.1
    have hr1 : r < 1 := hr.2
    rw [hS_eq_tsum hs0 hs2 (sq_nonneg r) (by nlinarith), ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [Real.rpow_sub_one hr0.ne', show (2 * (n : ℝ) + 2) = ((2 * (n + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    ring
  have hint : ∀ n : ℕ, Integrable
      (fun r : ℝ => bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r)))
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun n =>
    ((integrableOn_rpow_log_sq (hc n)).mono_set Ioo_subset_Ioc_self).const_mul _
  have hval : ∀ n : ℕ, ∫ r in Ioo (0 : ℝ) 1,
      bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r))
      = bk s (n + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 3) := fun n => by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, integral_rpow_log_sq (hc n)]
    field_simp
    all_goals ring
  have hnorm : ∀ n : ℕ, ∫ r in Ioo (0 : ℝ) 1,
      ‖bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r))‖
      = ∫ r in Ioo (0 : ℝ) 1, bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r)) :=
    fun n => setIntegral_congr_fun measurableSet_Ioo (fun r hr =>
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (mul_self_nonneg _))))
  have hsum : Summable (fun n : ℕ => ∫ r in Ioo (0 : ℝ) 1,
      ‖bk s (n + 1) ^ 2 * (r ^ ((2 * (n : ℝ) + 2) - 1) * (Real.log r * Real.log r))‖) :=
    (summable_t2_term hs0 hs2).congr fun n => ((hnorm n).trans (hval n)).symm
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum, t2S]
  exact tsum_congr hval

/-! ## The region integral -/

/-- `g_M(y) = 3 L_c(y)²/y`. -/
noncomputable def gM (y : ℝ) : ℝ := 3 * Lc y ^ 2 / y

theorem continuousOn_gM : ContinuousOn gM (Ioi 0) :=
  (continuousOn_const.mul ((continuousOn_const.sub
    (Real.continuousOn_log.mono (fun y hy => (show (0 : ℝ) < y from hy).ne'))).pow 2)).div continuousOn_id
    (fun y hy => (show (0 : ℝ) < y from hy).ne')

theorem measurable_gM : Measurable gM :=
  (measurable_const.mul ((measurable_const.sub Real.measurable_log).pow_const 2)).div measurable_id

theorem gM_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ gM y :=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hy.le

theorem integrableOn_regionM {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    IntegrableOn (fun y : ℝ => gM y * kerH s x y) (Ioc 0 x) := by
  have hs2 : s ≤ 2 := by linarith
  have hb := ((integrableOn_Eb_pow_rpow (k := 2) (a := 1) (by norm_num)).mono_set
    (Ioc_subset_Ioc_right hx1)).const_mul (3 * s ^ 2 * x ^ s / (2 * x ^ 2))
  refine Integrable.mono' hb ?_ (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_))
  · exact ((continuousOn_mul_kerH hs0 continuousOn_gM).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  · have hy0 : (0 : ℝ) < y := hy.1
    have hy0' : y ≠ 0 := hy0.ne'
    have hx0' : x ≠ 0 := hx0.ne'
    have hyx : y ≤ x := hy.2
    have hy1 : y ≤ 1 := hyx.trans hx1
    have hk0 := kerH_nonneg hs0 hs2 hx0 hy0
    have hk := kerH_le_left hs0 hs2 hy0 hyx
    have hg := gM_nonneg hy0
    have hL := Lc_le_Eb hy0 hy1
    have hLp := Lc_pos hy0 hy1
    have hL2 : Lc y ^ 2 ≤ Eb y ^ 2 := pow_le_pow_left₀ hLp.le hL 2
    have hK : 0 ≤ 3 * s ^ 2 * x ^ s / (2 * x ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (Real.rpow_nonneg hx0.le s))
        (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg hk0), Real.rpow_one]
    calc gM y * kerH s x y ≤ gM y * (s ^ 2 / 2 * (y / x) ^ 2 * x ^ s) := mul_le_mul_of_nonneg_left hk hg
      _ = 3 * s ^ 2 * x ^ s / (2 * x ^ 2) * (Lc y ^ 2 * y) := by
          unfold gM
          field_simp
          all_goals ring
      _ ≤ 3 * s ^ 2 * x ^ s / (2 * x ^ 2) * (Eb y ^ 2 * y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL2 hy0.le) hK

/-- **The region integral**: `∫₀^x g_M(y) k_H(x,y) dy = 3 x^s (L_c(x)² Λ(0) + 2 L_c(x) T₁ + T₂)`, `0 < x ≤ 1`. -/
theorem region_integralM {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∫ y in Ioc (0 : ℝ) x, gM y * kerH s x y
      = 3 * x ^ s * (Lc x ^ 2 * lamS s 0 + 2 * Lc x * t1S s + t2S s) := by
  have e2 := intervalIntegral.integral_comp_mul_left (fun y : ℝ => gM y * kerH s x y) (a := 0) (b := 1)
    hx0.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at e2
  have e3 : ∫ y in (0 : ℝ)..x, gM y * kerH s x y
      = x * ∫ r in (0 : ℝ)..1, gM (x * r) * kerH s x (x * r) := by
    rw [e2, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
  have hpt : EqOn (fun r : ℝ => x * (gM (x * r) * kerH s x (x * r)))
      (fun r : ℝ => 3 * x ^ s * Lc x ^ 2 * (hS s (r ^ 2) * r ^ ((0 : ℝ) - 1))
        + 6 * x ^ s * Lc x * (hS s (r ^ 2) * (-Real.log r / r))
        + 3 * x ^ s * (hS s (r ^ 2) * (Real.log r * Real.log r / r))) (Ioc 0 1) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr.1
    have hxr : 0 < x * r := mul_pos hx0 hr0
    have hxrx : x * r ≤ x := mul_le_of_le_one_right hx0.le hr.2
    show x * (gM (x * r) * kerH s x (x * r))
      = 3 * x ^ s * Lc x ^ 2 * (hS s (r ^ 2) * r ^ ((0 : ℝ) - 1))
        + 6 * x ^ s * Lc x * (hS s (r ^ 2) * (-Real.log r / r))
        + 3 * x ^ s * (hS s (r ^ 2) * (Real.log r * Real.log r / r))
    rw [kerH_eq_le hxr hxrx, mul_div_cancel_left₀ r hx0.ne', gM, Lc, Lc,
      Real.log_mul hx0.ne' hr0.ne', Real.rpow_sub_one hr0.ne', Real.rpow_zero]
    field_simp
    all_goals ring
  have i1 : IntegrableOn (fun r : ℝ => hS s (r ^ 2) * r ^ ((0 : ℝ) - 1)) (Ioc 0 1) :=
    integrableOn_hS_sq hs0 hs1 (by norm_num)
  have i2 := integrableOn_hS_log hs0 hs1
  have i3 := integrableOn_hS_log_sq hs0 hs1
  have i12 : IntegrableOn (fun r : ℝ => 3 * x ^ s * Lc x ^ 2 * (hS s (r ^ 2) * r ^ ((0 : ℝ) - 1))
      + 6 * x ^ s * Lc x * (hS s (r ^ 2) * (-Real.log r / r))) (Ioc 0 1) :=
    (i1.const_mul _).add (i2.const_mul _)
  rw [← intervalIntegral.integral_of_le hx0.le, e3, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioc hpt,
    integral_add i12 (i3.const_mul _), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_hS_rpow hs0 hs1 (by norm_num) (by norm_num), integral_hS_log hs0 hs1,
    integral_hS_log_sq hs0 hs1]
  ring

/-! ## The model -/

/-- `H_M(s) = ∫_{(0,1]} ∫_{(0,1]} g_M(τ) g_M(t) k_H(s,τ,t)`. -/
noncomputable def HM (s : ℝ) : ℝ :=
  ∫ τ in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1, gM τ * gM t * kerH s τ t

/-- `w(x) = g_M(x) · 3x^s (L_c(x)² Λ(0) + 2 L_c(x) T₁ + T₂)` through the three powers of `L_c`. -/
theorem wMM_eq {s x : ℝ} (hx0 : 0 < x) :
    gM x * (3 * x ^ s * (Lc x ^ 2 * lamS s 0 + 2 * Lc x * t1S s + t2S s))
      = 9 * lamS s 0 * (x ^ (s - 1) * Lc x ^ 4) + 18 * t1S s * (x ^ (s - 1) * Lc x ^ 3)
        + 9 * t2S s * (x ^ (s - 1) * Lc x ^ 2) := by
  rw [gM, Real.rpow_sub_one hx0.ne']
  ring

theorem integral_wMM {s : ℝ} (hs0 : 0 < s) :
    IntegrableOn (fun x : ℝ => gM x * (3 * x ^ s * (Lc x ^ 2 * lamS s 0 + 2 * Lc x * t1S s + t2S s)))
        (Ioc 0 1) ∧
      ∫ x in Ioc (0 : ℝ) 1, gM x * (3 * x ^ s * (Lc x ^ 2 * lamS s 0 + 2 * Lc x * t1S s + t2S s))
        = 9 * (Pk 4 s * lamS s 0 + 2 * Pk 3 s * t1S s + Pk 2 s * t2S s) := by
  obtain ⟨j4, v4⟩ := integral_Lc_pow 4 hs0
  obtain ⟨j3, v3⟩ := integral_Lc_pow 3 hs0
  obtain ⟨j2, v2⟩ := integral_Lc_pow 2 hs0
  have k1 : IntegrableOn (fun x : ℝ => 9 * lamS s 0 * (x ^ (s - 1) * Lc x ^ 4)
      + 18 * t1S s * (x ^ (s - 1) * Lc x ^ 3)) (Ioc 0 1) :=
    (j4.const_mul _).add (j3.const_mul _)
  have k2 : IntegrableOn (fun x : ℝ => 9 * lamS s 0 * (x ^ (s - 1) * Lc x ^ 4)
      + 18 * t1S s * (x ^ (s - 1) * Lc x ^ 3) + 9 * t2S s * (x ^ (s - 1) * Lc x ^ 2)) (Ioc 0 1) :=
    k1.add (j2.const_mul _)
  have hEq : EqOn (fun x : ℝ => gM x * (3 * x ^ s * (Lc x ^ 2 * lamS s 0 + 2 * Lc x * t1S s + t2S s)))
      (fun x : ℝ => 9 * lamS s 0 * (x ^ (s - 1) * Lc x ^ 4)
        + 18 * t1S s * (x ^ (s - 1) * Lc x ^ 3) + 9 * t2S s * (x ^ (s - 1) * Lc x ^ 2)) (Ioc 0 1) :=
    fun x hx => wMM_eq hx.1
  refine ⟨k2.congr_fun hEq.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_add k1 (j2.const_mul _),
    integral_add (j4.const_mul _) (j3.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, v4, v3, v2]
  ring

/-- The part of the model integrand above the diagonal. -/
noncomputable def psiMM (s τ t : ℝ) : ℝ := gM τ * gM t * kerH s τ t * (if τ < t then 1 else 0)

theorem psiMM_nonneg {s τ t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : τ ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ psiMM s τ t := by
  unfold psiMM
  have h1 := gM_nonneg hτ.1
  have h2 := gM_nonneg ht.1
  have h3 := kerH_nonneg hs0 (by linarith) hτ.1 ht.1
  have h4 : (0 : ℝ) ≤ if τ < t then 1 else 0 := by split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4

/-- For fixed `t ∈ (0,1]`, the `τ`-integral of `ψ` is `w(t)`. -/
theorem psiMM_inner {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IntegrableOn (fun τ : ℝ => psiMM s τ t) (Ioc 0 1) ∧
      ∫ τ in Ioc (0 : ℝ) 1, psiMM s τ t
        = gM t * (3 * t ^ s * (Lc t ^ 2 * lamS s 0 + 2 * Lc t * t1S s + t2S s)) := by
  have hreg : IntegrableOn (fun τ : ℝ => gM t * (gM τ * kerH s t τ)) (Ioc 0 t) :=
    (integrableOn_regionM hs0 hs1 ht0 ht1).const_mul (gM t)
  have eA : EqOn (fun τ : ℝ => psiMM s τ t) (fun τ : ℝ => gM t * (gM τ * kerH s t τ)) (Ioo 0 t) := by
    intro τ hτ
    show psiMM s τ t = gM t * (gM τ * kerH s t τ)
    rw [psiMM, if_pos hτ.2, kerH_symm]
    ring
  have eB : EqOn (fun τ : ℝ => psiMM s τ t) (fun _ : ℝ => (0 : ℝ)) (Icc t 1) := by
    intro τ hτ
    show psiMM s τ t = 0
    rw [psiMM, if_neg (not_lt.2 hτ.1)]
    ring
  have iA : IntegrableOn (fun τ : ℝ => psiMM s τ t) (Ioo 0 t) :=
    (hreg.mono_set Ioo_subset_Ioc_self).congr_fun eA.symm measurableSet_Ioo
  have iB : IntegrableOn (fun τ : ℝ => psiMM s τ t) (Icc t 1) :=
    (integrableOn_zero).congr_fun eB.symm measurableSet_Icc
  have hU : Ioo (0 : ℝ) t ∪ Icc t 1 = Ioc 0 1 := Set.Ioo_union_Icc_eq_Ioc ht0 ht1
  have hD : Disjoint (Ioo (0 : ℝ) t) (Icc t 1) :=
    Set.disjoint_left.2 (fun x hx hx' => lt_irrefl _ (hx.2.trans_le hx'.1))
  refine ⟨by rw [← hU]; exact iA.union iB, ?_⟩
  rw [← hU, setIntegral_union hD measurableSet_Icc iA iB, setIntegral_congr_fun measurableSet_Ioo eA,
    setIntegral_congr_fun measurableSet_Icc eB, integral_zero, add_zero, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, region_integralM hs0 hs1 ht0 ht1]

/-- **The model in closed form**: `H_M(s) = 18 [P₄ Λ(0) + 2 P₃ T₁ + P₂ T₂]` for `0 < s ≤ 1`. -/
theorem HM_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    HM s = 18 * (Pk 4 s * lamS s 0 + 2 * Pk 3 s * t1S s + Pk 2 s * t2S s) := by
  obtain ⟨iw, vw⟩ := integral_wMM hs0
  have hmeas : Measurable (Function.uncurry (psiMM s)) := by
    have h1 : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const measurable_const
    exact (((measurable_gM.comp measurable_fst).mul (measurable_gM.comp measurable_snd)).mul
      (continuous_kerH hs0.le).measurable).mul h1
  have hψ : Integrable (Function.uncurry (psiMM s))
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (psiMM_inner hs0.le hs1 ht.1 ht.2).1
    · refine Integrable.congr iw ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hn : ∫ τ in Ioc (0 : ℝ) 1, ‖Function.uncurry (psiMM s) (τ, t)‖
          = ∫ τ in Ioc (0 : ℝ) 1, psiMM s τ t :=
        setIntegral_congr_fun measurableSet_Ioc (fun τ hτ =>
          Real.norm_of_nonneg (psiMM_nonneg hs0.le hs1 hτ ht))
      rw [hn, (psiMM_inner hs0.le hs1 ht.1 ht.2).2]
  have hsplit : EqOn (fun τ : ℝ => ∫ t in Ioc (0 : ℝ) 1, gM τ * gM t * kerH s τ t)
      (fun τ : ℝ => gM τ * (3 * τ ^ s * (Lc τ ^ 2 * lamS s 0 + 2 * Lc τ * t1S s + t2S s))
        + ∫ t in Ioc (0 : ℝ) 1, psiMM s τ t) (Ioc 0 1) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    have hU : Ioc (0 : ℝ) τ ∪ Ioc τ 1 = Ioc 0 1 := Set.Ioc_union_Ioc_eq_Ioc hτ0.le hτ1
    have hD : Disjoint (Ioc (0 : ℝ) τ) (Ioc τ 1) :=
      Set.disjoint_left.2 (fun x hx hx' => lt_irrefl _ (hx'.1.trans_le hx.2))
    have hc : ContinuousOn (fun t : ℝ => gM τ * gM t * kerH s τ t) (Icc τ 1) := by
      have h := (continuous_const : Continuous fun _ : ℝ => gM τ).continuousOn.mul
        (continuousOn_mul_kerH (τ := τ) hs0.le continuousOn_gM)
      refine (h.mono (fun t (ht : t ∈ Icc τ 1) => lt_of_lt_of_le hτ0 ht.1)).congr (fun t _ => ?_)
      show gM τ * gM t * kerH s τ t = gM τ * (gM t * kerH s τ t)
      ring
    have iB : IntegrableOn (fun t : ℝ => gM τ * gM t * kerH s τ t) (Ioc τ 1) :=
      (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have iA : IntegrableOn (fun t : ℝ => gM τ * gM t * kerH s τ t) (Ioc 0 τ) := by
      have h0 : IntegrableOn (fun t : ℝ => gM τ * (gM t * kerH s τ t)) (Ioc 0 τ) :=
        (integrableOn_regionM hs0.le hs1 hτ0 hτ1).const_mul (gM τ)
      refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioc
      show gM τ * (gM t * kerH s τ t) = gM τ * gM t * kerH s τ t
      ring
    have eA : EqOn (fun t : ℝ => psiMM s τ t) (fun _ : ℝ => (0 : ℝ)) (Ioc 0 τ) := by
      intro t ht
      show psiMM s τ t = 0
      rw [psiMM, if_neg (not_lt.2 ht.2)]
      ring
    have eB : EqOn (fun t : ℝ => psiMM s τ t) (fun t : ℝ => gM τ * gM t * kerH s τ t) (Ioc τ 1) := by
      intro t ht
      show psiMM s τ t = gM τ * gM t * kerH s τ t
      rw [psiMM, if_pos ht.1]
      ring
    have jA : IntegrableOn (fun t : ℝ => psiMM s τ t) (Ioc 0 τ) :=
      (integrableOn_zero).congr_fun eA.symm measurableSet_Ioc
    have jB : IntegrableOn (fun t : ℝ => psiMM s τ t) (Ioc τ 1) := iB.congr_fun eB.symm measurableSet_Ioc
    have hreg : ∫ t in Ioc (0 : ℝ) τ, gM τ * gM t * kerH s τ t
        = gM τ * (3 * τ ^ s * (Lc τ ^ 2 * lamS s 0 + 2 * Lc τ * t1S s + t2S s)) := by
      rw [← region_integralM hs0.le hs1 hτ0 hτ1, ← integral_const_mul]
      congr 1
      funext t
      ring
    show ∫ t in Ioc (0 : ℝ) 1, gM τ * gM t * kerH s τ t
      = gM τ * (3 * τ ^ s * (Lc τ ^ 2 * lamS s 0 + 2 * Lc τ * t1S s + t2S s))
        + ∫ t in Ioc (0 : ℝ) 1, psiMM s τ t
    rw [← hU, setIntegral_union hD measurableSet_Ioc iA iB, setIntegral_union hD measurableSet_Ioc jA jB,
      setIntegral_congr_fun measurableSet_Ioc eA, setIntegral_congr_fun measurableSet_Ioc eB,
      integral_zero, zero_add, hreg]
  have hψin : Integrable (fun τ : ℝ => ∫ t in Ioc (0 : ℝ) 1, psiMM s τ t)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := hψ.integral_prod_left
  have hswap : ∫ τ in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1, psiMM s τ t
      = ∫ t in Ioc (0 : ℝ) 1, gM t * (3 * t ^ s * (Lc t ^ 2 * lamS s 0 + 2 * Lc t * t1S s + t2S s)) := by
    rw [integral_integral_swap hψ]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (psiMM_inner hs0.le hs1 ht.1 ht.2).2)
  unfold HM
  rw [setIntegral_congr_fun measurableSet_Ioc hsplit, integral_add iw hψin, hswap, vw]
  ring

end Tower.C6
