import Mathlib
import Tower.C6.Word2Final

/-!
# Wave C6-L124: uniform pure-power expansions and continuity of `M*` (design v4, U1)

`IsPPc f A B K κ` is `IsPP f A B` with explicit constants: `|f - A(1/y)| ≤ K e^{-κ/y}` on `(0, 1]` and `|f - B(y)| ≤ K e^{-κy}`
on `[1, ∞)`.  The two halves of `MsAB` are dominated by constants depending only on `(K, κ, w)` (**`abs_top_le`**,
**`abs_bot_le`**); the regularised primitive keeps explicit constants `(K + K/κ, κ)` (**`IsPPc.rp`**); evaluation and the polar
parts are continuous in the coefficients at bounded degree (**`tendsto_eval`**, **`tendsto_polZero`**, **`tendsto_polInf`**).
**`tendsto_MsAB`**: a family with `s`-independent constants, converging pointwise, with converging coefficients of bounded
degree, has converging `MsAB` (dominated convergence on both halves).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `IsPP` with explicit constants. -/
def IsPPc (f : ℝ → ℝ) (A B : Polynomial ℝ) (K κ : ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ 0 ≤ K ∧ 0 < κ ∧
    (∀ y, 0 < y → y ≤ 1 → |f y - A.eval y⁻¹| ≤ K * Real.exp (-(κ / y))) ∧
    (∀ y, 1 ≤ y → |f y - B.eval y| ≤ K * Real.exp (-(κ * y)))

theorem IsPPc.isPP {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (h : IsPPc f A B K κ) : IsPP f A B :=
  ⟨h.1, K, κ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem IsPP.exists_isPPc {f : ℝ → ℝ} {A B : Polynomial ℝ} (h : IsPP f A B) : ∃ K κ, IsPPc f A B K κ := by
  obtain ⟨hc, K, κ, hK, hκ, h0, h1⟩ := h
  exact ⟨K, κ, hc, hK, hκ, h0, h1⟩

/-- Larger `K`, smaller `κ`. -/
theorem IsPPc.mono {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ K' κ' : ℝ} (h : IsPPc f A B K κ) (hK : K ≤ K')
    (hκ' : 0 < κ') (hκ : κ' ≤ κ) : IsPPc f A B K' κ' := by
  obtain ⟨hc, hK0, hκ0, h0, h1⟩ := h
  refine ⟨hc, hK0.trans hK, hκ', fun y hy0 hy1 => ?_, fun y hy => ?_⟩
  · refine (h0 y hy0 hy1).trans ?_
    have e : Real.exp (-(κ / y)) ≤ Real.exp (-(κ' / y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hκ hy0.le))
    exact mul_le_mul hK e (Real.exp_pos _).le (hK0.trans hK)
  · refine (h1 y hy).trans ?_
    have e : Real.exp (-(κ * y)) ≤ Real.exp (-(κ' * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (by linarith)))
    exact mul_le_mul hK e (Real.exp_pos _).le (hK0.trans hK)

/-! ### Domination of the two halves of `MsAB` -/

theorem abs_top_le {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (h : IsPPc f A B K κ) {w : ℤ} {N : ℕ}
    (hN : w - 1 ≤ (N : ℤ)) {y : ℝ} (hy : 1 ≤ y) :
    |(f y - B.eval y) * y ^ (w - 1)| ≤ K * ((2 / κ) ^ N * N.factorial) * Real.exp (-(κ / 2) * y) := by
  obtain ⟨-, hK, hκ, -, hinf⟩ := h
  have hy0 : 0 ≤ y := by linarith
  have hz : y ^ (w - 1) ≤ y ^ N := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hy hN
  have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0 _
  have hpe := pow_mul_exp_neg_le N hκ hy0
  have hKe : 0 ≤ K * Real.exp (-(κ * y)) := by positivity
  rw [abs_mul, abs_of_nonneg hzpos]
  calc |f y - B.eval y| * y ^ (w - 1) ≤ K * Real.exp (-(κ * y)) * y ^ N :=
        mul_le_mul (hinf y hy) hz hzpos hKe
    _ = K * (y ^ N * Real.exp (-(κ * y))) := by ring
    _ ≤ K * ((2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y))) := mul_le_mul_of_nonneg_left hpe hK
    _ = K * ((2 / κ) ^ N * N.factorial) * Real.exp (-(κ / 2) * y) := by rw [neg_mul]; ring

theorem abs_bot_le {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (h : IsPPc f A B K κ) {w : ℤ} {N : ℕ}
    (hN : 1 - w ≤ (N : ℤ)) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |(f y - A.eval y⁻¹) * y ^ (w - 1)| ≤ K * ((2 / κ) ^ N * N.factorial) := by
  obtain ⟨-, hK, hκ, h0, -⟩ := h
  have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
  have hz : y ^ (w - 1) ≤ y⁻¹ ^ N := by
    have e : y ^ (w - 1) = y⁻¹ ^ (1 - w) := by rw [inv_zpow', neg_sub]
    rw [e, ← zpow_natCast]
    exact zpow_le_zpow_right₀ hu hN
  have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
  have hpe := pow_mul_exp_neg_le N hκ (inv_nonneg.mpr hy0.le)
  have hexp : Real.exp (-(κ / 2 * y⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hkey : Real.exp (-(κ / y)) = Real.exp (-(κ * y⁻¹)) := by rw [div_eq_mul_inv]
  have hKe : 0 ≤ K * Real.exp (-(κ / y)) := by positivity
  have hc0 : 0 ≤ (2 / κ) ^ N * (N.factorial : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hzpos]
  calc |f y - A.eval y⁻¹| * y ^ (w - 1) ≤ K * Real.exp (-(κ / y)) * y⁻¹ ^ N :=
        mul_le_mul (h0 y hy0 hy1) hz hzpos hKe
    _ = K * (y⁻¹ ^ N * Real.exp (-(κ * y⁻¹))) := by rw [hkey]; ring
    _ ≤ K * ((2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y⁻¹))) := mul_le_mul_of_nonneg_left hpe hK
    _ ≤ K * ((2 / κ) ^ N * N.factorial * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hc0) hK
    _ = K * ((2 / κ) ^ N * N.factorial) := by ring

/-! ### The regularised primitive, with constants -/

theorem IsPPc.rp {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (hf : IsPPc f A B K κ) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) : IsPPc (rp f) (intA A + Polynomial.C (czero f A B)) (-intB B) (K + K / κ) κ := by
  have hf' : IsPP f A B := hf.isPP
  obtain ⟨hc, hK, hκ, h0, hinf⟩ := hf
  refine ⟨fun y hy => (hasDerivAt_rp hc hy).continuousAt.continuousWithinAt, by positivity, hκ, ?_, ?_⟩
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
    have h1 : (K + K / κ) * Real.exp (-(κ * y)) = K * Real.exp (-(κ * y)) + K / κ * Real.exp (-(κ * y)) := by ring
    have h2 : 0 ≤ K * Real.exp (-(κ * y)) := mul_nonneg hK hE
    linarith

/-! ### Continuity in the coefficients -/

theorem tendsto_eval {A : ℝ → Polynomial ℝ} {A0 : Polynomial ℝ} {N : ℕ} {l : Filter ℝ}
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j))) (hN : ∀ᶠ s in l, (A s).natDegree ≤ N)
    (hN0 : A0.natDegree ≤ N) (y : ℝ) : Tendsto (fun s => (A s).eval y) l (𝓝 (A0.eval y)) := by
  have h : Tendsto (fun s => ∑ j ∈ Finset.range (N + 1), (A s).coeff j * y ^ j) l
      (𝓝 (∑ j ∈ Finset.range (N + 1), A0.coeff j * y ^ j)) :=
    tendsto_finset_sum _ (fun j _ => (hA j).mul_const _)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN0)]
  refine h.congr' ?_
  filter_upwards [hN] with s hs
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hs)]

theorem polZero_eq_sum {A : Polynomial ℝ} {N : ℕ} (hN : A.natDegree ≤ N) (w : ℤ) :
    polZero A w = ∑ j ∈ Finset.range (N + 1), (if w - (j : ℤ) = 0 then 0 else A.coeff j / ((w : ℝ) - j)) := by
  unfold polZero
  exact Polynomial.sum_over_range' A (fun j => by simp) (N + 1) (Nat.lt_succ_of_le hN)

theorem polInf_eq_sum {B : Polynomial ℝ} {N : ℕ} (hN : B.natDegree ≤ N) (w : ℤ) :
    polInf B w = ∑ j ∈ Finset.range (N + 1), (if (j : ℤ) + w = 0 then 0 else B.coeff j / ((j : ℝ) + w)) := by
  unfold polInf
  exact Polynomial.sum_over_range' B (fun j => by simp) (N + 1) (Nat.lt_succ_of_le hN)

theorem tendsto_polZero {A : ℝ → Polynomial ℝ} {A0 : Polynomial ℝ} {N : ℕ} {l : Filter ℝ}
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j))) (hN : ∀ᶠ s in l, (A s).natDegree ≤ N)
    (hN0 : A0.natDegree ≤ N) (w : ℤ) : Tendsto (fun s => polZero (A s) w) l (𝓝 (polZero A0 w)) := by
  have h : Tendsto (fun s => ∑ j ∈ Finset.range (N + 1),
      (if w - (j : ℤ) = 0 then 0 else (A s).coeff j / ((w : ℝ) - j))) l
      (𝓝 (∑ j ∈ Finset.range (N + 1), (if w - (j : ℤ) = 0 then 0 else A0.coeff j / ((w : ℝ) - j)))) := by
    refine tendsto_finset_sum _ (fun j _ => ?_)
    by_cases hj : w - (j : ℤ) = 0
    · simp only [hj, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hj, ↓reduceIte]
      exact (hA j).div_const _
  rw [polZero_eq_sum hN0]
  refine h.congr' ?_
  filter_upwards [hN] with s hs
  rw [polZero_eq_sum hs]

theorem tendsto_polInf {B : ℝ → Polynomial ℝ} {B0 : Polynomial ℝ} {N : ℕ} {l : Filter ℝ}
    (hB : ∀ j, Tendsto (fun s => (B s).coeff j) l (𝓝 (B0.coeff j))) (hN : ∀ᶠ s in l, (B s).natDegree ≤ N)
    (hN0 : B0.natDegree ≤ N) (w : ℤ) : Tendsto (fun s => polInf (B s) w) l (𝓝 (polInf B0 w)) := by
  have h : Tendsto (fun s => ∑ j ∈ Finset.range (N + 1),
      (if (j : ℤ) + w = 0 then 0 else (B s).coeff j / ((j : ℝ) + w))) l
      (𝓝 (∑ j ∈ Finset.range (N + 1), (if (j : ℤ) + w = 0 then 0 else B0.coeff j / ((j : ℝ) + w)))) := by
    refine tendsto_finset_sum _ (fun j _ => ?_)
    by_cases hj : (j : ℤ) + w = 0
    · simp only [hj, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hj, ↓reduceIte]
      exact (hB j).div_const _
  rw [polInf_eq_sum hN0]
  refine h.congr' ?_
  filter_upwards [hN] with s hs
  rw [polInf_eq_sum hs]

/-! ### Continuity of `MsAB` -/

theorem tendsto_MsAB {F : ℝ → ℝ → ℝ} {A B : ℝ → Polynomial ℝ} {F0 : ℝ → ℝ} {A0 B0 : Polynomial ℝ}
    {K κ : ℝ} {N : ℕ} {l : Filter ℝ} [l.IsCountablyGenerated] (hK : 0 ≤ K) (hκ : 0 < κ)
    (hF : ∀ᶠ s in l, IsPPc (F s) (A s) (B s) K κ)
    (hlim : ∀ y, 0 < y → Tendsto (fun s => F s y) l (𝓝 (F0 y)))
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j)))
    (hB : ∀ j, Tendsto (fun s => (B s).coeff j) l (𝓝 (B0.coeff j)))
    (hNA : ∀ᶠ s in l, (A s).natDegree ≤ N) (hNB : ∀ᶠ s in l, (B s).natDegree ≤ N)
    (hNA0 : A0.natDegree ≤ N) (hNB0 : B0.natDegree ≤ N) (w : ℤ) :
    Tendsto (fun s => MsAB (F s) (A s) (B s) w) l (𝓝 (MsAB F0 A0 B0 w)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, w - 1 ≤ (M : ℤ) := ⟨(w - 1).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  obtain ⟨M', hM'⟩ : ∃ M : ℕ, 1 - w ≤ (M : ℤ) := ⟨(1 - w).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  have htop : Tendsto (fun s => ∫ y in Ioi 1, (F s y - (B s).eval y) * y ^ (w - 1)) l
      (𝓝 (∫ y in Ioi 1, (F0 y - B0.eval y) * y ^ (w - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (1 : ℝ)))
      (fun y => K * ((2 / κ) ^ M * M.factorial) * Real.exp (-(κ / 2) * y)) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with s hs
      exact (((hs.1.mono (Ioi_subset_Ioi zero_le_one)).sub (B s).continuous.continuousOn).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => (lt_trans zero_lt_one hy).ne'))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [hF] with s hs
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      rw [Real.norm_eq_abs]
      exact abs_top_le hs hM (le_of_lt hy)
    · exact Integrable.const_mul (exp_neg_integrableOn_Ioi 1 (by positivity : (0 : ℝ) < κ / 2)) _
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
      exact ((hlim y hy0).sub (tendsto_eval hB hNB hNB0 y)).mul_const _
  have hbot : Tendsto (fun s => ∫ y in Ioc 0 1, (F s y - (A s).eval y⁻¹) * y ^ (w - 1)) l
      (𝓝 (∫ y in Ioc 0 1, (F0 y - A0.eval y⁻¹) * y ^ (w - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (fun _ => K * ((2 / κ) ^ M' * M'.factorial)) ?_ ?_ ?_ ?_
    · filter_upwards [hF] with s hs
      exact (((hs.1.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv (A s)).mono Ioc_subset_Ioi_self)).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => hy.1.ne'))).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hF] with s hs
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      rw [Real.norm_eq_abs]
      exact abs_bot_le hs hM' hy.1 hy.2
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      exact ((hlim y hy.1).sub (tendsto_eval hA hNA hNA0 y⁻¹)).mul_const _
  have h := ((htop.add hbot).sub (tendsto_polInf hB hNB hNB0 w)).add (tendsto_polZero hA hNA hNA0 w)
  unfold MsAB
  exact h

end Tower.C6
