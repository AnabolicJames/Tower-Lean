import Mathlib

/-!
# The Gram rung, step G5 (part 1): constant terms and the regularised primitive

The iterated integrals of the Gram rung live on the imaginary axis, in the real variable `y > 0`.  A word
`(L₁, L₂, L₃)` is regularised by nested regularised primitives from infinity and the constant term at `0`:
`RI₃(L₁, L₂, L₃) = CT₀(rp(L₁ · rp(L₂ · rp L₃)))`, where `rp f (y) = CT_∞(Y ↦ ∫₁^Y f) - ∫₁^y f` is
"`Reg ∫_y^{→∞} f`".  Tangential base points at both ends are constant terms of polynomial expansions (at `∞`,
in `y`; at `0`, in `1/y`); no logarithm occurs because every letter of the Gram rung has weight `≥ 2`.

This file builds the analytic core.
* `HasCTtop F c`: `F(y) = c + p(y) + o(1)` as `y → ∞`, `p` a polynomial without constant term; the constant is
  unique (`HasCTtop.unique`), `CTtop F` picks it, and `HasCTzero`, `CTzero` are the same at `0⁺` in `1/y`.
* `IsPP f A B`: `f` is continuous on `(0, ∞)`, `f(y) - A(1/y)` is `O(e^{-κ/y})` on `(0, 1]` and `f(y) - B(y)` is
  `O(e^{-κy})` on `[1, ∞)` (pure powers plus exponentially small terms at both ends).
* For `IsPP f A B` with `A₀ = A₁ = 0`, the regularised primitive is again of this kind (**`IsPP.isPP_rp`**), with the
  explicit expansions `rp_eq_of_one_le` and `rp_eq_of_le_one`; `rp` is linear on `(0, ∞)`, and `rp f(y) = ∫_y^∞ f`
  when `f` decays at infinity (`rp_eq_integral_Ioi`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Constant terms -/

/-- `F(y) = c + p(y) + o(1)` as `y → ∞` for a polynomial `p` without constant term. -/
def HasCTtop (F : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ Tendsto (fun y => F y - c - p.eval y) atTop (𝓝 0)

theorem HasCTtop.unique {F : ℝ → ℝ} {c c' : ℝ} (h : HasCTtop F c) (h' : HasCTtop F c') : c = c' := by
  obtain ⟨p, hp0, hp⟩ := h
  obtain ⟨p', hp0', hp'⟩ := h'
  have hq0 : (p' - p).coeff 0 = 0 := by rw [Polynomial.coeff_sub, hp0, hp0', sub_zero]
  have hd : Tendsto (fun y => (c' - c) + (p' - p).eval y) atTop (𝓝 0) := by
    have h2 := hp.sub hp'
    rw [sub_zero] at h2
    refine h2.congr (fun y => ?_)
    rw [Polynomial.eval_sub]
    ring
  by_cases hdeg : 0 < (p' - p).degree
  · exfalso
    have h1 : Tendsto (fun y => |(p' - p).eval y|) atTop atTop := Polynomial.abs_tendsto_atTop hdeg
    have e1 : ∀ᶠ y in atTop, |(c' - c) + (p' - p).eval y| < 1 := by
      have h3 := (Metric.tendsto_nhds.mp hd) 1 one_pos
      filter_upwards [h3] with y hy
      rwa [Real.dist_eq, sub_zero] at hy
    have e2 : ∀ᶠ y in atTop, |c' - c| + 2 ≤ |(p' - p).eval y| := h1.eventually_ge_atTop _
    obtain ⟨y, hy1, hy2⟩ := (e1.and e2).exists
    have h3 := abs_lt.mp hy1
    have h4 := neg_abs_le (c' - c)
    have h5 := le_abs_self (c' - c)
    have h6 : |(p' - p).eval y| < 1 + |c' - c| := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hq : p' - p = 0 := by
      rw [Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg), hq0, map_zero]
    have hc : Tendsto (fun _ : ℝ => c' - c) atTop (𝓝 0) := by
      refine hd.congr (fun y => ?_)
      rw [hq, Polynomial.eval_zero, add_zero]
    have h7 := tendsto_nhds_unique tendsto_const_nhds hc
    linarith

open Classical in
/-- The constant term at infinity (`0` if there is none). -/
noncomputable def CTtop (F : ℝ → ℝ) : ℝ :=
  if h : ∃ c, HasCTtop F c then h.choose else 0

theorem CTtop_eq {F : ℝ → ℝ} {c : ℝ} (h : HasCTtop F c) : CTtop F = c := by
  have hex : ∃ c, HasCTtop F c := ⟨c, h⟩
  rw [CTtop, dif_pos hex]
  exact hex.choose_spec.unique h

theorem HasCTtop.congr' {F G : ℝ → ℝ} {c : ℝ} (h : HasCTtop F c) (hFG : F =ᶠ[atTop] G) :
    HasCTtop G c := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p, hp0, hp.congr' ?_⟩
  filter_upwards [hFG] with y hy
  rw [hy]

theorem CTtop_congr {F G : ℝ → ℝ} (hFG : F =ᶠ[atTop] G) : CTtop F = CTtop G := by
  by_cases h : ∃ c, HasCTtop F c
  · obtain ⟨c, hc⟩ := h
    rw [CTtop_eq hc, CTtop_eq (hc.congr' hFG)]
  · have h' : ¬ ∃ c, HasCTtop G c := fun ⟨c, hc⟩ => h ⟨c, hc.congr' hFG.symm⟩
    rw [CTtop, CTtop, dif_neg h, dif_neg h']

theorem HasCTtop.add {F G : ℝ → ℝ} {c d : ℝ} (hF : HasCTtop F c) (hG : HasCTtop G d) :
    HasCTtop (fun y => F y + G y) (c + d) := by
  obtain ⟨p, hp0, hp⟩ := hF
  obtain ⟨q, hq0, hq⟩ := hG
  refine ⟨p + q, by rw [Polynomial.coeff_add, hp0, hq0, add_zero], ?_⟩
  have h2 := hp.add hq
  rw [add_zero] at h2
  refine h2.congr (fun y => ?_)
  simp only [Polynomial.eval_add]
  ring

theorem HasCTtop.const_mul {F : ℝ → ℝ} {c : ℝ} (hF : HasCTtop F c) (a : ℝ) :
    HasCTtop (fun y => a * F y) (a * c) := by
  obtain ⟨p, hp0, hp⟩ := hF
  refine ⟨Polynomial.C a * p, by rw [Polynomial.coeff_C_mul, hp0, mul_zero], ?_⟩
  have h2 := hp.const_mul a
  rw [mul_zero] at h2
  refine h2.congr (fun y => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

theorem HasCTtop.of_tendsto {F : ℝ → ℝ} {c : ℝ} (h : Tendsto F atTop (𝓝 c)) : HasCTtop F c := by
  refine ⟨0, Polynomial.coeff_zero 0, ?_⟩
  have h2 := h.sub_const c
  rw [sub_self] at h2
  refine h2.congr (fun y => ?_)
  rw [Polynomial.eval_zero, sub_zero]

/-- The constant term at `0⁺`, in the variable `1/y`. -/
def HasCTzero (F : ℝ → ℝ) (c : ℝ) : Prop := HasCTtop (fun Y => F Y⁻¹) c

/-- The constant term at `0⁺` (`0` if there is none). -/
noncomputable def CTzero (F : ℝ → ℝ) : ℝ := CTtop (fun Y => F Y⁻¹)

theorem CTzero_eq {F : ℝ → ℝ} {c : ℝ} (h : HasCTzero F c) : CTzero F = c := CTtop_eq h

theorem HasCTzero.of_nhdsGT {F : ℝ → ℝ} {c : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (h : Tendsto (fun y => F y - c - p.eval y⁻¹) (𝓝[>] 0) (𝓝 0)) : HasCTzero F c := by
  refine ⟨p, hp0, ?_⟩
  refine (h.comp tendsto_inv_atTop_nhdsGT_zero).congr (fun Y => ?_)
  simp only [Function.comp_apply, inv_inv]

theorem CTzero_congr {F G : ℝ → ℝ} (h : ∀ y, 0 < y → F y = G y) : CTzero F = CTzero G := by
  unfold CTzero
  refine CTtop_congr ?_
  filter_upwards [eventually_gt_atTop 0] with Y hY
  exact h _ (inv_pos.mpr hY)

theorem HasCTzero.add {F G : ℝ → ℝ} {c d : ℝ} (hF : HasCTzero F c) (hG : HasCTzero G d) :
    HasCTzero (fun y => F y + G y) (c + d) :=
  HasCTtop.add hF hG

theorem HasCTzero.const_mul {F : ℝ → ℝ} {c : ℝ} (hF : HasCTzero F c) (a : ℝ) :
    HasCTzero (fun y => a * F y) (a * c) :=
  HasCTtop.const_mul hF a

/-! ### Polynomial tools -/

theorem poly_bound (p : Polynomial ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |p.eval y| ≤ K * y ^ p.natDegree := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|,
    Finset.sum_nonneg (fun i _ => abs_nonneg _), fun y hy => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans hy)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (abs_nonneg _)

/-- `y^N e^{-κy} ≤ (2/κ)^N N! e^{-κy/2}` for `y ≥ 0`. -/
theorem pow_mul_exp_neg_le (N : ℕ) {κ : ℝ} (hκ : 0 < κ) {y : ℝ} (hy : 0 ≤ y) :
    y ^ N * Real.exp (-(κ * y)) ≤ (2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y)) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hz : 0 ≤ κ / 2 * y := by positivity
  have h1 := Real.pow_div_factorial_le_exp (κ / 2 * y) hz N
  rw [div_le_iff₀ hf] at h1
  have hA : (κ / 2 * y) ^ N * Real.exp (-(κ / 2 * y)) ≤ N.factorial := by
    have he : Real.exp (κ / 2 * y) * Real.exp (-(κ / 2 * y)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he' := (Real.exp_pos (-(κ / 2 * y))).le
    calc (κ / 2 * y) ^ N * Real.exp (-(κ / 2 * y))
        ≤ (Real.exp (κ / 2 * y) * N.factorial) * Real.exp (-(κ / 2 * y)) :=
          mul_le_mul_of_nonneg_right h1 he'
      _ = N.factorial := by
          rw [mul_comm (Real.exp _) _, mul_assoc, he, mul_one]
  have hy' : y ^ N = (2 / κ) ^ N * (κ / 2 * y) ^ N := by
    rw [← mul_pow]
    congr 1
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hE : Real.exp (-(κ * y)) = Real.exp (-(κ / 2 * y)) * Real.exp (-(κ / 2 * y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hy', hE]
  have h2k : 0 ≤ (2 / κ) ^ N := by positivity
  have hE2 := (Real.exp_pos (-(κ / 2 * y))).le
  calc (2 / κ) ^ N * (κ / 2 * y) ^ N * (Real.exp (-(κ / 2 * y)) * Real.exp (-(κ / 2 * y)))
      = (2 / κ) ^ N * ((κ / 2 * y) ^ N * Real.exp (-(κ / 2 * y))) * Real.exp (-(κ / 2 * y)) := by
        ring
    _ ≤ (2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y)) := by gcongr

/-- The antiderivative of `B` without constant term. -/
noncomputable def intB (B : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (B.natDegree + 1),
    Polynomial.C (B.coeff j / ((j : ℝ) + 1)) * Polynomial.X ^ (j + 1)

/-- `intA A (1/y)` is an antiderivative of `-A(1/y)` when `A₀ = A₁ = 0`. -/
noncomputable def intA (A : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (A.natDegree + 1),
    Polynomial.C (A.coeff (j + 1 + 1) / ((j : ℝ) + 1)) * Polynomial.X ^ (j + 1)

theorem intB_coeff_zero (B : Polynomial ℝ) : (intB B).coeff 0 = 0 := by
  rw [intB, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Polynomial.coeff_C_mul_X_pow]
  exact if_neg (by omega)

theorem intA_coeff_zero (A : Polynomial ℝ) : (intA A).coeff 0 = 0 := by
  rw [intA, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Polynomial.coeff_C_mul_X_pow]
  exact if_neg (by omega)

theorem intB_zero : intB 0 = 0 := by
  simp [intB]

theorem eval_intB (B : Polynomial ℝ) (y : ℝ) :
    (intB B).eval y = ∑ j ∈ Finset.range (B.natDegree + 1), B.coeff j / ((j : ℝ) + 1) * y ^ (j + 1) := by
  rw [intB, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem eval_intA (A : Polynomial ℝ) (u : ℝ) :
    (intA A).eval u
      = ∑ j ∈ Finset.range (A.natDegree + 1), A.coeff (j + 1 + 1) / ((j : ℝ) + 1) * u ^ (j + 1) := by
  rw [intA, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem hasDerivAt_intB (B : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (fun y => (intB B).eval y) (B.eval y) y := by
  rw [show (fun y => (intB B).eval y) = fun y => ∑ j ∈ Finset.range (B.natDegree + 1),
      B.coeff j / ((j : ℝ) + 1) * y ^ (j + 1) from funext (eval_intB B), Polynomial.eval_eq_sum_range]
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have h := (hasDerivAt_pow (j + 1) y).const_mul (B.coeff j / ((j : ℝ) + 1))
  convert h using 1
  rw [Nat.add_sub_cancel]
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ hj]

theorem eval_eq_sum_of_coeff {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) (u : ℝ) :
    A.eval u = ∑ j ∈ Finset.range (A.natDegree + 1), A.coeff (j + 1 + 1) * u ^ (j + 1 + 1) := by
  rw [Polynomial.eval_eq_sum_range' (p := A) (n := A.natDegree + 1 + 1 + 1) (by omega) u,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, hA0, hA1, zero_mul, add_zero]

theorem hasDerivAt_intA {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) {y : ℝ}
    (hy : 0 < y) : HasDerivAt (fun y => (intA A).eval y⁻¹) (-A.eval y⁻¹) y := by
  rw [show (fun y : ℝ => (intA A).eval y⁻¹) = fun y => ∑ j ∈ Finset.range (A.natDegree + 1),
      A.coeff (j + 1 + 1) / ((j : ℝ) + 1) * y⁻¹ ^ (j + 1) from funext (fun y => eval_intA A y⁻¹),
    eval_eq_sum_of_coeff hA0 hA1, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have h := ((hasDerivAt_inv hy.ne').fun_pow (j + 1)).const_mul (A.coeff (j + 1 + 1) / ((j : ℝ) + 1))
  convert h using 1
  rw [Nat.add_sub_cancel]
  push_cast
  have hc : A.coeff (j + 1 + 1) / ((j : ℝ) + 1) * ((j : ℝ) + 1) = A.coeff (j + 1 + 1) :=
    div_mul_cancel₀ _ hj
  linear_combination (y⁻¹ ^ j * (y ^ 2)⁻¹) * hc

/-! ### Functions with pure-power expansions at both ends -/

/-- `f` is continuous on `(0, ∞)`, `f(y) = A(1/y) + O(e^{-κ/y})` on `(0, 1]` and `f(y) = B(y) + O(e^{-κy})` on
`[1, ∞)`. -/
def IsPP (f : ℝ → ℝ) (A B : Polynomial ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧
    (∀ y, 0 < y → y ≤ 1 → |f y - A.eval y⁻¹| ≤ K * Real.exp (-(κ / y))) ∧
    (∀ y, 1 ≤ y → |f y - B.eval y| ≤ K * Real.exp (-(κ * y)))

/-- The remainder at infinity. -/
noncomputable def rinf (f : ℝ → ℝ) (B : Polynomial ℝ) (y : ℝ) : ℝ := f y - B.eval y

/-- The remainder at `0`. -/
noncomputable def rzero (f : ℝ → ℝ) (A : Polynomial ℝ) (y : ℝ) : ℝ := f y - A.eval y⁻¹

/-- The constant term of `Y ↦ ∫₁^Y f` at infinity. -/
noncomputable def cinf (f : ℝ → ℝ) (B : Polynomial ℝ) : ℝ :=
  (∫ t in Ioi 1, rinf f B t) - (intB B).eval 1

/-- The constant term of `rp f` at `0`. -/
noncomputable def czero (f : ℝ → ℝ) (A B : Polynomial ℝ) : ℝ :=
  cinf f B - (intA A).eval 1 + ∫ t in (0 : ℝ)..1, rzero f A t

/-- The regularised primitive `Reg ∫_y^{→∞} f`. -/
noncomputable def rp (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  CTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t) - ∫ t in (1 : ℝ)..y, f t

theorem continuousOn_eval_inv (A : Polynomial ℝ) : ContinuousOn (fun y => A.eval y⁻¹) (Ioi 0) :=
  A.continuous.comp_continuousOn (continuousOn_inv₀.mono (fun y hy => (ne_of_gt hy : y ≠ 0)))

theorem uIcc_one_subset {y : ℝ} (hy : 0 < y) : uIcc 1 y ⊆ Ioi 0 := by
  intro t ht
  rcases Set.mem_uIcc.mp ht with h | h
  · exact lt_of_lt_of_le one_pos h.1
  · exact lt_of_lt_of_le hy h.1

theorem IsPP.continuousOn {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    ContinuousOn f (Ioi 0) := by
  obtain ⟨hc, -⟩ := hf
  exact hc

theorem IsPP.integrableOn_rinf {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    IntegrableOn (rinf f B) (Ioi 1) := by
  obtain ⟨hc, K, κ, hK, hκ, -, hinf⟩ := hf
  have hg : IntegrableOn (fun y => K * Real.exp (-κ * y)) (Ioi 1) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 1 hκ) K
  refine Integrable.mono' hg ?_ ?_
  · exact ((hc.mono (Ioi_subset_Ioi zero_le_one)).sub B.continuous.continuousOn).aestronglyMeasurable
      measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    simp only [Real.norm_eq_abs, neg_mul]
    exact hinf y (le_of_lt hy)

theorem IsPP.integrableOn_rzero {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    IntegrableOn (rzero f A) (Ioc 0 1) := by
  obtain ⟨hc, K, κ, hK, hκ, h0, -⟩ := hf
  have hg : IntegrableOn (fun _ : ℝ => K) (Ioc (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
  refine Integrable.mono' hg ?_ ?_
  · exact ((hc.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv A).mono Ioc_subset_Ioi_self)).aestronglyMeasurable
      measurableSet_Ioc
  · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
    rw [Real.norm_eq_abs]
    have he : Real.exp (-(κ / y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := div_pos hκ hy.1
      linarith)
    exact (h0 y hy.1 hy.2).trans (mul_le_of_le_one_right hK he)

theorem IsPP.integral_eq {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) {Y : ℝ} (hY : 1 ≤ Y) :
    ∫ t in (1 : ℝ)..Y, f t = (intB B).eval Y - (intB B).eval 1 + ∫ t in (1 : ℝ)..Y, rinf f B t := by
  have hc := hf.continuousOn
  have hfi : IntervalIntegrable f volume 1 Y := (hc.mono (uIcc_one_subset (by linarith))).intervalIntegrable
  have hBi : IntervalIntegrable (fun t => B.eval t) volume 1 Y := B.continuous.intervalIntegrable 1 Y
  have hri : IntervalIntegrable (rinf f B) volume 1 Y := hfi.sub hBi
  have h1 : ∫ t in (1 : ℝ)..Y, B.eval t = (intB B).eval Y - (intB B).eval 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_intB B t) hBi
  rw [← h1, ← intervalIntegral.integral_add hBi hri]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [rinf]
  ring

theorem IsPP.hasCTtop_integral {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) :
    HasCTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t) (cinf f B) := by
  refine ⟨intB B, intB_coeff_zero B, ?_⟩
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hf.integrableOn_rinf tendsto_id
  have h2 : Tendsto (fun Y => (∫ t in (1 : ℝ)..Y, rinf f B t) - ∫ t in Ioi 1, rinf f B t) atTop (𝓝 0) := by
    have h3 := hlim.sub_const (∫ t in Ioi 1, rinf f B t)
    rw [sub_self] at h3
    exact h3
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with Y hY
  show (∫ t in (1 : ℝ)..Y, rinf f B t) - (∫ t in Ioi 1, rinf f B t)
    = (∫ t in (1 : ℝ)..Y, f t) - cinf f B - (intB B).eval Y
  rw [hf.integral_eq hY, cinf]
  ring

theorem IsPP.hasCTzero {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) : HasCTzero f (A.coeff 0) := by
  obtain ⟨-, K, κ, hK, hκ, h0, -⟩ := hf
  refine HasCTzero.of_nhdsGT (p := A - Polynomial.C (A.coeff 0)) (by simp) ?_
  have h1 : Tendsto (fun y : ℝ => -(κ / y)) (𝓝[>] 0) atBot := by
    have h := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hκ)
    refine h.congr (fun y => ?_)
    simp [Function.comp, div_eq_mul_inv]
  have hb : Tendsto (fun y => K * Real.exp (-(κ / y))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul K
    rw [mul_zero] at h2
    exact h2
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
  show ‖f y - A.coeff 0 - (A - Polynomial.C (A.coeff 0)).eval y⁻¹‖ ≤ K * Real.exp (-(κ / y))
  have e : f y - A.coeff 0 - (A - Polynomial.C (A.coeff 0)).eval y⁻¹ = f y - A.eval y⁻¹ := by
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    ring
  rw [Real.norm_eq_abs, e]
  exact h0 y hy.1 hy.2.le

/-! ### The regularised primitive -/

theorem hasDerivAt_rp {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (rp f) (-f y) y := by
  have hint : IntervalIntegrable f volume 1 y := (hc.mono (uIcc_one_subset hy)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 y) volume :=
    hc.stronglyMeasurableAtFilter isOpen_Ioi y hy
  have hca : ContinuousAt f y := hc.continuousAt (Ioi_mem_nhds hy)
  have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  exact h.const_sub (CTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t))

theorem IsPP.rp_eq_of_one_le {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) {y : ℝ} (hy : 1 ≤ y) :
    rp f y = (∫ t in Ioi y, rinf f B t) - (intB B).eval y := by
  have hI := hf.integrableOn_rinf
  have hsplit : ∫ t in Ioi 1, rinf f B t = (∫ t in (1 : ℝ)..y, rinf f B t) + ∫ t in Ioi y, rinf f B t := by
    rw [intervalIntegral.integral_of_le hy, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hy)), Ioc_union_Ioi_eq_Ioi hy]
  rw [rp, CTtop_eq hf.hasCTtop_integral, hf.integral_eq hy, cinf, hsplit]
  ring

theorem IsPP.rp_eq_of_le_one {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    rp f y = czero f A B + (intA A).eval y⁻¹ - ∫ t in (0 : ℝ)..y, rzero f A t := by
  have hc := hf.continuousOn
  have hsub : uIcc y 1 ⊆ Ioi 0 := by
    rw [uIcc_of_le hy1]
    exact fun t ht => lt_of_lt_of_le hy0 ht.1
  have hfi : IntervalIntegrable f volume y 1 := (hc.mono hsub).intervalIntegrable
  have hAi : IntervalIntegrable (fun t => A.eval t⁻¹) volume y 1 :=
    ((continuousOn_eval_inv A).mono hsub).intervalIntegrable
  have hR : IntegrableOn (rzero f A) (Ioc 0 1) := hf.integrableOn_rzero
  have hR0y : IntervalIntegrable (rzero f A) volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0.le).mpr (hR.mono_set (Ioc_subset_Ioc_right hy1))
  have hRy1 : IntervalIntegrable (rzero f A) volume y 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy1).mpr (hR.mono_set (Ioc_subset_Ioc_left hy0.le))
  have hAi' : IntervalIntegrable (fun t => -A.eval t⁻¹) volume y 1 :=
    ((continuousOn_eval_inv A).neg.mono hsub).intervalIntegrable
  have hA : ∫ t in y..1, A.eval t⁻¹ = (intA A).eval y⁻¹ - (intA A).eval 1 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (intA A).eval t⁻¹)
      (f' := fun t => -A.eval t⁻¹) (fun t ht => hasDerivAt_intA hA0 hA1 (hsub ht)) hAi'
    simp only [intervalIntegral.integral_neg, inv_one] at h1
    linarith
  have hf1 : ∫ t in y..1, f t = (∫ t in y..1, A.eval t⁻¹) + ∫ t in y..1, rzero f A t := by
    rw [← intervalIntegral.integral_add hAi hRy1]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [rzero]
    ring
  have hsplit : ∫ t in (0 : ℝ)..1, rzero f A t
      = (∫ t in (0 : ℝ)..y, rzero f A t) + ∫ t in y..1, rzero f A t :=
    (intervalIntegral.integral_add_adjacent_intervals hR0y hRy1).symm
  rw [rp, CTtop_eq hf.hasCTtop_integral, intervalIntegral.integral_symm y 1, hf1, hA, czero, hsplit]
  ring

/-- The regularised primitive of a function with pure-power expansions is again of this kind. -/
theorem IsPP.isPP_rp {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) : IsPP (rp f) (intA A + Polynomial.C (czero f A B)) (-intB B) := by
  have hf' := hf
  obtain ⟨hc, K, κ, hK, hκ, h0, hinf⟩ := hf
  refine ⟨fun y hy => (hasDerivAt_rp hc hy).continuousAt.continuousWithinAt, K + K / κ, κ,
    by positivity, hκ, ?_, ?_⟩
  · intro y hy0 hy1
    rw [hf'.rp_eq_of_le_one hA0 hA1 hy0 hy1, Polynomial.eval_add, Polynomial.eval_C]
    have e : czero f A B + (intA A).eval y⁻¹ - (∫ t in (0 : ℝ)..y, rzero f A t)
        - ((intA A).eval y⁻¹ + czero f A B) = -(∫ t in (0 : ℝ)..y, rzero f A t) := by ring
    rw [e, abs_neg]
    have hb : ‖∫ t in (0 : ℝ)..y, rzero f A t‖ ≤ K * Real.exp (-(κ / y)) * |y - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
      rw [uIoc_of_le hy0.le] at ht
      have ht0 : 0 < t := ht.1
      have hty : t ≤ y := ht.2
      rw [Real.norm_eq_abs]
      refine (h0 t ht0 (hty.trans hy1)).trans ?_
      have hd : κ / y ≤ κ / t := div_le_div_of_nonneg_left hκ.le ht0 hty
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hd)) hK
    rw [Real.norm_eq_abs] at hb
    have hy' : |y - 0| ≤ 1 := by
      rw [sub_zero, abs_of_pos hy0]
      exact hy1
    have hE := (Real.exp_pos (-(κ / y))).le
    have hKk : 0 ≤ K / κ := div_nonneg hK hκ.le
    have hKE : 0 ≤ K * Real.exp (-(κ / y)) := mul_nonneg hK hE
    calc |∫ t in (0 : ℝ)..y, rzero f A t| ≤ K * Real.exp (-(κ / y)) * |y - 0| := hb
      _ ≤ K * Real.exp (-(κ / y)) * 1 := mul_le_mul_of_nonneg_left hy' hKE
      _ ≤ (K + K / κ) * Real.exp (-(κ / y)) := by
          have h1 : (K + K / κ) * Real.exp (-(κ / y))
              = K * Real.exp (-(κ / y)) * 1 + K / κ * Real.exp (-(κ / y)) := by ring
          have h2 : 0 ≤ K / κ * Real.exp (-(κ / y)) := mul_nonneg hKk hE
          linarith
  · intro y hy
    rw [hf'.rp_eq_of_one_le hy, Polynomial.eval_neg]
    have e : (∫ t in Ioi y, rinf f B t) - (intB B).eval y - -(intB B).eval y = ∫ t in Ioi y, rinf f B t := by
      ring
    rw [e]
    have hI : IntegrableOn (fun t => K * Real.exp (-κ * t)) (Ioi y) :=
      Integrable.const_mul (exp_neg_integrableOn_Ioi y hκ) K
    have hb : ‖∫ t in Ioi y, rinf f B t‖ ≤ ∫ t in Ioi y, K * Real.exp (-κ * t) := by
      refine norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
      simp only [Real.norm_eq_abs, neg_mul]
      exact hinf t (hy.trans (le_of_lt ht))
    have hval : ∫ t in Ioi y, K * Real.exp (-κ * t) = K / κ * Real.exp (-(κ * y)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -κ) (by linarith) y, neg_div_neg_eq, neg_mul]
      ring
    rw [Real.norm_eq_abs, hval] at hb
    refine hb.trans ?_
    have hE := (Real.exp_pos (-(κ * y))).le
    have hKE : 0 ≤ K * Real.exp (-(κ * y)) := mul_nonneg hK hE
    have h1 : (K + K / κ) * Real.exp (-(κ * y)) = K * Real.exp (-(κ * y)) + K / κ * Real.exp (-(κ * y)) := by
      ring
    linarith

theorem rp_congr {f g : ℝ → ℝ} (h : ∀ t, 0 < t → f t = g t) {y : ℝ} (hy : 0 < y) : rp f y = rp g y := by
  have hI : ∀ Y, 0 < Y → ∫ t in (1 : ℝ)..Y, f t = ∫ t in (1 : ℝ)..Y, g t := fun Y hY =>
    intervalIntegral.integral_congr (fun t ht => h t (uIcc_one_subset hY ht))
  have hCT : CTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t) = CTtop (fun Y => ∫ t in (1 : ℝ)..Y, g t) :=
    CTtop_congr ((eventually_gt_atTop 0).mono (fun Y hY => hI Y hY))
  rw [rp, rp, hCT, hI y hy]

theorem IsPP.rp_add {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP g A' B')
    {y : ℝ} (hy : 0 < y) : rp (fun t => f t + g t) y = rp f y + rp g y := by
  have hcf := hf.continuousOn
  have hcg := hg.continuousOn
  have hI : ∀ Y, 0 < Y → ∫ t in (1 : ℝ)..Y, (f t + g t)
      = (∫ t in (1 : ℝ)..Y, f t) + ∫ t in (1 : ℝ)..Y, g t := fun Y hY =>
    intervalIntegral.integral_add (hcf.mono (uIcc_one_subset hY)).intervalIntegrable
      (hcg.mono (uIcc_one_subset hY)).intervalIntegrable
  have hCT : CTtop (fun Y => ∫ t in (1 : ℝ)..Y, (f t + g t)) = cinf f B + cinf g B' := by
    rw [CTtop_congr ((eventually_gt_atTop 0).mono (fun Y hY => hI Y hY))]
    exact CTtop_eq (hf.hasCTtop_integral.add hg.hasCTtop_integral)
  show CTtop (fun Y => ∫ t in (1 : ℝ)..Y, (f t + g t)) - ∫ t in (1 : ℝ)..y, (f t + g t)
    = (CTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t) - ∫ t in (1 : ℝ)..y, f t)
      + (CTtop (fun Y => ∫ t in (1 : ℝ)..Y, g t) - ∫ t in (1 : ℝ)..y, g t)
  rw [hCT, hI y hy, CTtop_eq hf.hasCTtop_integral, CTtop_eq hg.hasCTtop_integral]
  ring

theorem IsPP.rp_const_mul {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (a : ℝ) {y : ℝ}
    (hy : 0 < y) : rp (fun t => a * f t) y = a * rp f y := by
  have hI : ∀ Y, 0 < Y → ∫ t in (1 : ℝ)..Y, a * f t = a * ∫ t in (1 : ℝ)..Y, f t := fun Y _ =>
    intervalIntegral.integral_const_mul a _
  have hCT : CTtop (fun Y => ∫ t in (1 : ℝ)..Y, a * f t) = a * cinf f B := by
    rw [CTtop_congr ((eventually_gt_atTop 0).mono (fun Y hY => hI Y hY))]
    exact CTtop_eq (hf.hasCTtop_integral.const_mul a)
  show CTtop (fun Y => ∫ t in (1 : ℝ)..Y, a * f t) - ∫ t in (1 : ℝ)..y, a * f t
    = a * (CTtop (fun Y => ∫ t in (1 : ℝ)..Y, f t) - ∫ t in (1 : ℝ)..y, f t)
  rw [hCT, hI y hy, CTtop_eq hf.hasCTtop_integral]
  ring

theorem IsPP.rp_eq_integral_Ioi {f : ℝ → ℝ} {A : Polynomial ℝ} (hf : IsPP f A 0) {y : ℝ} (hy : 0 < y) :
    rp f y = ∫ t in Ioi y, f t := by
  have hr : rinf f 0 = f := funext (fun t => by simp [rinf])
  have hI1 : IntegrableOn f (Ioi 1) := by
    have h1 := hf.integrableOn_rinf
    rwa [hr] at h1
  rcases le_or_gt 1 y with h1 | h1
  · rw [hf.rp_eq_of_one_le h1, hr, intB_zero, Polynomial.eval_zero, sub_zero]
  · have hc := hf.continuousOn
    have hsub : Icc y 1 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hy ht.1
    have hIy : IntegrableOn f (Ioc y 1) := ((hc.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hsplit : ∫ t in Ioi y, f t = (∫ t in Ioc y 1, f t) + ∫ t in Ioi 1, f t := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIy hI1, Ioc_union_Ioi_eq_Ioi h1.le]
    rw [hsplit, rp, CTtop_eq hf.hasCTtop_integral, cinf, hr, intB_zero, Polynomial.eval_zero, sub_zero,
      intervalIntegral.integral_symm y 1, intervalIntegral.integral_of_le h1.le]
    ring

end Tower.C6
