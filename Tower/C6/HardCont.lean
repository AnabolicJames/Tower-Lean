import Mathlib
import Tower.C6.HardPair

/-!
# Wave C6-L129: continuity of the hard constants (design v4, U5b)

**`MsAB_one_eq_czero`**: without constant and `1/y` terms at `0`, `MsAB f A B 1 = czero f A B`; with **`tendsto_MsAB`** this
gives **`tendsto_czero`** for families with uniform constants.  The regularised primitive converges pointwise
(**`tendsto_rp`**: the two representations of `rp` at `y ≤ 1` and `y ≥ 1`, dominated convergence, coefficients through
`eval_intA`/`eval_intB` at bounded degree).  The letters are continuous in the point (`continuous_lE_x` exists;
**`continuous_lO_x`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem MsAB_one_eq_czero {f : ℝ → ℝ} {A B : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) :
    MsAB f A B 1 = czero f A B := by
  have hinf : polInf B 1 = (intB B).eval 1 := by
    unfold polInf
    rw [Polynomial.sum_over_range B _, eval_intB]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne : ¬((j : ℤ) + 1 = 0) := by omega
      rw [if_neg hne]
      simp only [Int.cast_one]
      ring
    · intro n
      simp
  have hzero : polZero A 1 = -(intA A).eval 1 := by
    unfold polZero
    rw [Polynomial.sum_over_range' A _ (A.natDegree + 1 + 1 + 1) (by omega), eval_intA,
      Finset.sum_range_succ', Finset.sum_range_succ']
    · have hterm : ∀ i : ℕ, (if (1 : ℤ) - ((i + 1 + 1 : ℕ) : ℤ) = 0 then (0 : ℝ)
          else A.coeff (i + 1 + 1) / (((1 : ℤ) : ℝ) - ((i + 1 + 1 : ℕ) : ℝ)))
          = -(A.coeff (i + 1 + 1) / ((i : ℝ) + 1) * 1 ^ (i + 1)) := by
        intro i
        have hne : ¬((1 : ℤ) - ((i + 1 + 1 : ℕ) : ℤ) = 0) := by omega
        rw [if_neg hne]
        have hd : ((1 : ℤ) : ℝ) - ((i + 1 + 1 : ℕ) : ℝ) = -((i : ℝ) + 1) := by push_cast; ring
        rw [hd, one_pow, mul_one, div_neg]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_neg_distrib]
      simp [hA0, hA1]
    · intro n
      simp
  have hI1 : (∫ y in Ioi 1, (f y - B.eval y) * y ^ ((1 : ℤ) - 1)) = ∫ t in Ioi 1, rinf f B t := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp [rinf]
  have hI0 : (∫ y in Ioc 0 1, (f y - A.eval y⁻¹) * y ^ ((1 : ℤ) - 1)) = ∫ t in (0 : ℝ)..1, rzero f A t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    simp [rzero]
  unfold MsAB czero cinf
  rw [hI1, hI0, hinf, hzero]
  ring

theorem tendsto_czero {F : ℝ → ℝ → ℝ} {A B : ℝ → Polynomial ℝ} {F0 : ℝ → ℝ} {A0 B0 : Polynomial ℝ}
    {K κ : ℝ} {N : ℕ} {l : Filter ℝ} [l.IsCountablyGenerated] (hK : 0 ≤ K) (hκ : 0 < κ)
    (hF : ∀ᶠ s in l, IsPPc (F s) (A s) (B s) K κ)
    (hlim : ∀ y, 0 < y → Tendsto (fun s => F s y) l (𝓝 (F0 y)))
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j)))
    (hB : ∀ j, Tendsto (fun s => (B s).coeff j) l (𝓝 (B0.coeff j)))
    (hNA : ∀ᶠ s in l, (A s).natDegree ≤ N) (hNB : ∀ᶠ s in l, (B s).natDegree ≤ N)
    (hNA0 : A0.natDegree ≤ N) (hNB0 : B0.natDegree ≤ N)
    (hA01 : ∀ᶠ s in l, (A s).coeff 0 = 0 ∧ (A s).coeff 1 = 0) (hA001 : A0.coeff 0 = 0 ∧ A0.coeff 1 = 0) :
    Tendsto (fun s => czero (F s) (A s) (B s)) l (𝓝 (czero F0 A0 B0)) := by
  have h := tendsto_MsAB hK hκ hF hlim hA hB hNA hNB hNA0 hNB0 1
  rw [MsAB_one_eq_czero hA001.1 hA001.2] at h
  refine h.congr' ?_
  filter_upwards [hA01] with s hs
  exact MsAB_one_eq_czero hs.1 hs.2

/-! ### Continuity of the letters in the point -/

theorem continuous_lO_x {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) : Continuous (fun x => lO k x y) := by
  unfold lO
  exact continuous_const.mul (continuous_ls_x k hk hy)

/-! ### Pointwise convergence of regularised primitives -/

theorem eval_intA_range {A : Polynomial ℝ} {N : ℕ} (hN : A.natDegree ≤ N) (u : ℝ) :
    (intA A).eval u = ∑ j ∈ Finset.range (N + 1), A.coeff (j + 1 + 1) / ((j : ℝ) + 1) * u ^ (j + 1) := by
  rw [eval_intA]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun j hj hjn => ?_)
  have hj' : A.natDegree < j + 1 + 1 := by
    simp only [Finset.mem_range, not_lt] at hjn
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj', zero_div, zero_mul]

theorem eval_intB_range {B : Polynomial ℝ} {N : ℕ} (hN : B.natDegree ≤ N) (y : ℝ) :
    (intB B).eval y = ∑ j ∈ Finset.range (N + 1), B.coeff j / ((j : ℝ) + 1) * y ^ (j + 1) := by
  rw [eval_intB]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun j hj hjn => ?_)
  have hj' : B.natDegree < j := by
    simp only [Finset.mem_range, not_lt] at hjn
    omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj', zero_div, zero_mul]

theorem tendsto_eval_intA {A : ℝ → Polynomial ℝ} {A0 : Polynomial ℝ} {N : ℕ} {l : Filter ℝ}
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j))) (hN : ∀ᶠ s in l, (A s).natDegree ≤ N)
    (hN0 : A0.natDegree ≤ N) (u : ℝ) : Tendsto (fun s => (intA (A s)).eval u) l (𝓝 ((intA A0).eval u)) := by
  have h : Tendsto (fun s => ∑ j ∈ Finset.range (N + 1), (A s).coeff (j + 1 + 1) / ((j : ℝ) + 1) * u ^ (j + 1)) l
      (𝓝 (∑ j ∈ Finset.range (N + 1), A0.coeff (j + 1 + 1) / ((j : ℝ) + 1) * u ^ (j + 1))) :=
    tendsto_finsetSum _ (fun j _ => ((hA (j + 1 + 1)).div_const _).mul_const _)
  rw [eval_intA_range hN0]
  refine h.congr' ?_
  filter_upwards [hN] with s hs
  rw [eval_intA_range hs]

theorem tendsto_eval_intB {B : ℝ → Polynomial ℝ} {B0 : Polynomial ℝ} {N : ℕ} {l : Filter ℝ}
    (hB : ∀ j, Tendsto (fun s => (B s).coeff j) l (𝓝 (B0.coeff j))) (hN : ∀ᶠ s in l, (B s).natDegree ≤ N)
    (hN0 : B0.natDegree ≤ N) (y : ℝ) : Tendsto (fun s => (intB (B s)).eval y) l (𝓝 ((intB B0).eval y)) := by
  have h : Tendsto (fun s => ∑ j ∈ Finset.range (N + 1), (B s).coeff j / ((j : ℝ) + 1) * y ^ (j + 1)) l
      (𝓝 (∑ j ∈ Finset.range (N + 1), B0.coeff j / ((j : ℝ) + 1) * y ^ (j + 1))) :=
    tendsto_finsetSum _ (fun j _ => ((hB j).div_const _).mul_const _)
  rw [eval_intB_range hN0]
  refine h.congr' ?_
  filter_upwards [hN] with s hs
  rw [eval_intB_range hs]

theorem tendsto_rp {F : ℝ → ℝ → ℝ} {A B : ℝ → Polynomial ℝ} {F0 : ℝ → ℝ} {A0 B0 : Polynomial ℝ}
    {K κ : ℝ} {N : ℕ} {l : Filter ℝ} [l.IsCountablyGenerated] (hK : 0 ≤ K) (hκ : 0 < κ)
    (hF : ∀ᶠ s in l, IsPPc (F s) (A s) (B s) K κ) (hF0 : IsPPc F0 A0 B0 K κ)
    (hlim : ∀ y, 0 < y → Tendsto (fun s => F s y) l (𝓝 (F0 y)))
    (hA : ∀ j, Tendsto (fun s => (A s).coeff j) l (𝓝 (A0.coeff j)))
    (hB : ∀ j, Tendsto (fun s => (B s).coeff j) l (𝓝 (B0.coeff j)))
    (hNA : ∀ᶠ s in l, (A s).natDegree ≤ N) (hNB : ∀ᶠ s in l, (B s).natDegree ≤ N)
    (hNA0 : A0.natDegree ≤ N) (hNB0 : B0.natDegree ≤ N)
    (hA01 : ∀ᶠ s in l, (A s).coeff 0 = 0 ∧ (A s).coeff 1 = 0) (hA001 : A0.coeff 0 = 0 ∧ A0.coeff 1 = 0)
    {y : ℝ} (hy : 0 < y) : Tendsto (fun s => rp (F s) y) l (𝓝 (rp F0 y)) := by
  rcases le_or_gt y 1 with hy1 | hy1
  · -- the bottom representation
    have hcz := tendsto_czero hK hκ hF hlim hA hB hNA hNB hNA0 hNB0 hA01 hA001
    have hiA := tendsto_eval_intA hA hNA hNA0 y⁻¹
    have hint : Tendsto (fun s => ∫ t in Ioc 0 y, rzero (F s) (A s) t) l (𝓝 (∫ t in Ioc 0 y, rzero F0 A0 t)) := by
      have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (rzero (F s) (A s)) (volume.restrict (Ioc (0 : ℝ) y)) := by
        filter_upwards [hF] with s hs
        exact ((hs.1.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv (A s)).mono Ioc_subset_Ioi_self)
          ).aestronglyMeasurable measurableSet_Ioc
      have hbd : ∀ᶠ s in l, ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) y)), ‖rzero (F s) (A s) t‖ ≤ K := by
        filter_upwards [hF] with s hs
        refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
        rw [Real.norm_eq_abs]
        refine (hs.2.2.2.1 t ht.1 (ht.2.trans hy1)).trans ?_
        have he : Real.exp (-(κ / t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have := div_pos hκ ht.1
          linarith)
        exact mul_le_of_le_one_right hK he
      have hi : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc (0 : ℝ) y)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
      have hl : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) y)),
          Tendsto (fun s => rzero (F s) (A s) t) l (𝓝 (rzero F0 A0 t)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
        exact (hlim t ht.1).sub (tendsto_eval hA hNA hNA0 t⁻¹)
      exact tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hi hl
    have hsum := (hcz.add hiA).sub hint
    rw [hF0.isPP.rp_eq_of_le_one hA001.1 hA001.2 hy hy1, intervalIntegral.integral_of_le hy.le]
    refine hsum.congr' ?_
    filter_upwards [hF, hA01] with s hs hs01
    rw [hs.isPP.rp_eq_of_le_one hs01.1 hs01.2 hy hy1, intervalIntegral.integral_of_le hy.le]
  · -- the top representation
    have hiB := tendsto_eval_intB hB hNB hNB0 y
    have hint : Tendsto (fun s => ∫ t in Ioi y, rinf (F s) (B s) t) l (𝓝 (∫ t in Ioi y, rinf F0 B0 t)) := by
      have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (rinf (F s) (B s)) (volume.restrict (Ioi y)) := by
        filter_upwards [hF] with s hs
        exact ((hs.1.mono (Ioi_subset_Ioi hy.le)).sub (B s).continuous.continuousOn).aestronglyMeasurable
          measurableSet_Ioi
      have hbd : ∀ᶠ s in l, ∀ᵐ t ∂(volume.restrict (Ioi y)), ‖rinf (F s) (B s) t‖ ≤ K * Real.exp (-κ * t) := by
        filter_upwards [hF] with s hs
        refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
        rw [Real.norm_eq_abs, neg_mul]
        exact hs.2.2.2.2 t (hy1.le.trans (le_of_lt ht))
      have hi : Integrable (fun t => K * Real.exp (-κ * t)) (volume.restrict (Ioi y)) :=
        Integrable.const_mul (exp_neg_integrableOn_Ioi y hκ) K
      have hl : ∀ᵐ t ∂(volume.restrict (Ioi y)), Tendsto (fun s => rinf (F s) (B s) t) l (𝓝 (rinf F0 B0 t)) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
        exact (hlim t (lt_trans hy ht)).sub (tendsto_eval hB hNB hNB0 t)
      exact tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hi hl
    have hsum := hint.sub hiB
    rw [hF0.isPP.rp_eq_of_one_le hy1.le]
    refine hsum.congr' ?_
    filter_upwards [hF] with s hs
    rw [hs.isPP.rp_eq_of_one_le hy1.le]

end Tower.C6
