import Mathlib
import Tower.C6.UniformLetters

/-!
# Wave C6-L126: the single-soft theorem (design v4, U3)

For a polynomial `A_P = Σ p_j Xʲ` the polar part of a product splits as `polZero(A·B, w) = Σ_j b_j polZero(A, w - j)`
(**`polZero_mul`**), and the shifted Mellin transforms of a function `X` with `IsPP X A_X 0` sum to
`∫₁^∞ X A_P(1/y) y^{w-1} + ∫₀¹ (X - A_X(1/y)) A_P(1/y) y^{w-1} + polZero(A_X A_P, w)` (**`MsAB_sum_shift`**).  Hence
`MsAB(XP) - Σ_j p_j MsAB(X, w - j) = ∫₀^∞ X (P - A_P(1/y)) y^{w-1}` (**`single_soft_eq`**), and for a soft family `X_s`
(`X_s → 0` pointwise, crude uniform bounds) against a hard family `P_s` with uniform constants the difference tends to `0`
(**`single_soft_tendsto`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Polar parts of products -/

theorem polInf_zero (w : ℤ) : polInf 0 w = 0 := by
  unfold polInf
  exact Polynomial.sum_zero_index _

theorem polZero_mul_X_pow (A : Polynomial ℝ) (j : ℕ) (w : ℤ) :
    polZero (A * Polynomial.X ^ j) w = polZero A (w - j) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, polZero_add, polZero_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.monomial_mul_X_pow, polZero_monomial, polZero_monomial]
    have e1 : w - ((n + j : ℕ) : ℤ) = w - (j : ℤ) - (n : ℤ) := by push_cast; ring
    rw [e1]

theorem polZero_mul (A B : Polynomial ℝ) (w : ℤ) :
    polZero (A * B) w = B.sum (fun j b => b * polZero A (w - j)) := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, polZero_add, hp, hq, Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun a b1 b2 => by ring)]
  | monomial n a =>
    rw [Polynomial.sum_monomial_index a _ (by simp), ← Polynomial.C_mul_X_pow_eq_monomial,
      show A * (Polynomial.C a * Polynomial.X ^ n) = Polynomial.C a * (A * Polynomial.X ^ n) by ring,
      polZero_C_mul, polZero_mul_X_pow]

theorem polZero_mul_range {A B : Polynomial ℝ} {N : ℕ} (hN : B.natDegree ≤ N) (w : ℤ) :
    polZero (A * B) w = ∑ j ∈ Finset.range (N + 1), B.coeff j * polZero A (w - j) := by
  rw [polZero_mul]
  exact Polynomial.sum_over_range' B (fun j => by simp) (N + 1) (Nat.lt_succ_of_le hN)

/-! ### Shifted Mellin transforms -/

theorem zpow_shift {y : ℝ} (hy : y ≠ 0) (j : ℕ) (w : ℤ) : y⁻¹ ^ j * y ^ (w - 1) = y ^ (w - (j : ℤ) - 1) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hy]
  congr 1
  ring

theorem eval_inv_mul_zpow {A : Polynomial ℝ} {N : ℕ} (hN : A.natDegree ≤ N) {y : ℝ} (hy : y ≠ 0) (w : ℤ) (F : ℝ) :
    F * A.eval y⁻¹ * y ^ (w - 1) = ∑ j ∈ Finset.range (N + 1), A.coeff j * (F * y ^ (w - (j : ℤ) - 1)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← zpow_shift hy j w]
  ring

theorem MsAB_sum_shift {X : ℝ → ℝ} {AX AP : Polynomial ℝ} {N : ℕ} (hX : IsPP X AX 0) (hN : AP.natDegree ≤ N)
    (w : ℤ) :
    ∑ j ∈ Finset.range (N + 1), AP.coeff j * MsAB X AX 0 (w - j)
      = (∫ y in Ioi 1, X y * AP.eval y⁻¹ * y ^ (w - 1))
        + (∫ y in Ioc 0 1, (X y - AX.eval y⁻¹) * AP.eval y⁻¹ * y ^ (w - 1)) + polZero (AX * AP) w := by
  have hI1 : ∀ j ∈ Finset.range (N + 1), Integrable
      (fun y => AP.coeff j * ((X y - Polynomial.eval y 0) * y ^ (w - (j : ℤ) - 1))) (volume.restrict (Ioi 1)) :=
    fun j _ => (hX.integrableOn_top (w - j)).const_mul _
  have hI2 : ∀ j ∈ Finset.range (N + 1), Integrable
      (fun y => AP.coeff j * ((X y - AX.eval y⁻¹) * y ^ (w - (j : ℤ) - 1))) (volume.restrict (Ioc 0 1)) :=
    fun j _ => (hX.integrableOn_bot (w - j)).const_mul _
  have e1 : ∑ j ∈ Finset.range (N + 1), AP.coeff j * (∫ y in Ioi 1, (X y - Polynomial.eval y 0) * y ^ (w - (j : ℤ) - 1))
      = ∫ y in Ioi 1, X y * AP.eval y⁻¹ * y ^ (w - 1) := by
    have hc : ∑ j ∈ Finset.range (N + 1), AP.coeff j * (∫ y in Ioi 1, (X y - Polynomial.eval y 0) * y ^ (w - (j : ℤ) - 1))
        = ∑ j ∈ Finset.range (N + 1), ∫ y in Ioi 1, AP.coeff j * ((X y - Polynomial.eval y 0) * y ^ (w - (j : ℤ) - 1)) :=
      Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)
    rw [hc, ← integral_finsetSum _ hI1]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy).ne'
    simp only [Polynomial.eval_zero, sub_zero]
    rw [eval_inv_mul_zpow hN hy0 w (X y)]
  have e2 : ∑ j ∈ Finset.range (N + 1), AP.coeff j * (∫ y in Ioc 0 1, (X y - AX.eval y⁻¹) * y ^ (w - (j : ℤ) - 1))
      = ∫ y in Ioc 0 1, (X y - AX.eval y⁻¹) * AP.eval y⁻¹ * y ^ (w - 1) := by
    have hc : ∑ j ∈ Finset.range (N + 1), AP.coeff j * (∫ y in Ioc 0 1, (X y - AX.eval y⁻¹) * y ^ (w - (j : ℤ) - 1))
        = ∑ j ∈ Finset.range (N + 1), ∫ y in Ioc 0 1, AP.coeff j * ((X y - AX.eval y⁻¹) * y ^ (w - (j : ℤ) - 1)) :=
      Finset.sum_congr rfl (fun j _ => (integral_const_mul _ _).symm)
    rw [hc, ← integral_finsetSum _ hI2]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    have hy0 : y ≠ 0 := hy.1.ne'
    beta_reduce
    rw [eval_inv_mul_zpow hN hy0 w (X y - AX.eval y⁻¹)]
  have e3 : ∑ j ∈ Finset.range (N + 1), AP.coeff j * polZero AX (w - j) = polZero (AX * AP) w :=
    (polZero_mul_range hN w).symm
  unfold MsAB
  simp only [polInf_zero, sub_zero, mul_add, Finset.sum_add_distrib]
  rw [e1, e2, e3]

/-! ### The single-soft identity -/

theorem integrableOn_top_shift {X : ℝ → ℝ} {AX AP : Polynomial ℝ} {N : ℕ} (hX : IsPP X AX 0)
    (hN : AP.natDegree ≤ N) (w : ℤ) : IntegrableOn (fun y => X y * AP.eval y⁻¹ * y ^ (w - 1)) (Ioi 1) := by
  have h := integrable_finsetSum (Finset.range (N + 1)) (fun j (_ : j ∈ Finset.range (N + 1)) =>
    ((hX.integrableOn_top (w - j)).const_mul (AP.coeff j) :
      IntegrableOn (fun y => AP.coeff j * ((X y - Polynomial.eval y 0) * y ^ (w - (j : ℤ) - 1))) (Ioi 1)))
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_))
  have hy0 : y ≠ 0 := (lt_trans zero_lt_one hy).ne'
  simp only [Polynomial.eval_zero, sub_zero]
  rw [eval_inv_mul_zpow hN hy0 w (X y)]

theorem integrableOn_bot_shift {X : ℝ → ℝ} {AX AP : Polynomial ℝ} {N : ℕ} (hX : IsPP X AX 0)
    (hN : AP.natDegree ≤ N) (w : ℤ) :
    IntegrableOn (fun y => (X y - AX.eval y⁻¹) * AP.eval y⁻¹ * y ^ (w - 1)) (Ioc 0 1) := by
  have h := integrable_finsetSum (Finset.range (N + 1)) (fun j (_ : j ∈ Finset.range (N + 1)) =>
    ((hX.integrableOn_bot (w - j)).const_mul (AP.coeff j) :
      IntegrableOn (fun y => AP.coeff j * ((X y - AX.eval y⁻¹) * y ^ (w - (j : ℤ) - 1))) (Ioc 0 1)))
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_))
  have hy0 : y ≠ 0 := hy.1.ne'
  beta_reduce
  rw [eval_inv_mul_zpow hN hy0 w (X y - AX.eval y⁻¹)]

theorem single_soft_eq {X P : ℝ → ℝ} {AX AP BP : Polynomial ℝ} {N : ℕ} (hX : IsPP X AX 0) (hP : IsPP P AP BP)
    (hN : AP.natDegree ≤ N) (w : ℤ) :
    MsAB (fun y => X y * P y) (AX * AP) 0 w - ∑ j ∈ Finset.range (N + 1), AP.coeff j * MsAB X AX 0 (w - j)
      = (∫ y in Ioi 1, X y * (P y - AP.eval y⁻¹) * y ^ (w - 1))
        + ∫ y in Ioc 0 1, X y * (P y - AP.eval y⁻¹) * y ^ (w - 1) := by
  have hXP : IsPP (fun y => X y * P y) (AX * AP) 0 := by
    have h := hX.mul hP
    rw [zero_mul] at h
    exact h
  have t1 : IntegrableOn (fun y => (X y * P y - Polynomial.eval y 0) * y ^ (w - 1)) (Ioi 1) :=
    hXP.integrableOn_top w
  have t2 := integrableOn_top_shift (AP := AP) hX hN w
  have b1 : IntegrableOn (fun y => (X y * P y - (AX * AP).eval y⁻¹) * y ^ (w - 1)) (Ioc 0 1) :=
    hXP.integrableOn_bot w
  have b2 := integrableOn_bot_shift (AP := AP) hX hN w
  rw [MsAB_sum_shift hX hN w]
  unfold MsAB
  beta_reduce
  rw [polInf_zero]
  have eT : (∫ y in Ioi 1, (X y * P y - Polynomial.eval y 0) * y ^ (w - 1))
      - ∫ y in Ioi 1, X y * AP.eval y⁻¹ * y ^ (w - 1)
      = ∫ y in Ioi 1, X y * (P y - AP.eval y⁻¹) * y ^ (w - 1) := by
    rw [← integral_sub t1 t2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [Polynomial.eval_zero]
    ring
  have eB : (∫ y in Ioc 0 1, (X y * P y - (AX * AP).eval y⁻¹) * y ^ (w - 1))
      - ∫ y in Ioc 0 1, (X y - AX.eval y⁻¹) * AP.eval y⁻¹ * y ^ (w - 1)
      = ∫ y in Ioc 0 1, X y * (P y - AP.eval y⁻¹) * y ^ (w - 1) := by
    rw [← integral_sub b1 b2]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    simp only [Polynomial.eval_mul]
    ring
  linear_combination eT + eB

/-! ### The limit -/

theorem abs_eval_le_one {A : Polynomial ℝ} {N : ℕ} (hN : A.natDegree ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |A.eval u| ≤ ∑ j ∈ Finset.range (N + 1), |A.coeff j| := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 j)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)

theorem single_soft_tendsto {X P : ℝ → ℝ → ℝ} {AX AP BP : ℝ → Polynomial ℝ} {l : Filter ℝ}
    [l.IsCountablyGenerated] {N k : ℕ} {CX c K κ CA CB : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hCX : 0 ≤ CX) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hX : ∀ᶠ s in l, IsPP (X s) (AX s) 0)
    (hX0 : ∀ᶠ s in l, ∀ y, 0 < y → y ≤ 1 → |X s y| ≤ CX * y⁻¹ ^ k)
    (hX1 : ∀ᶠ s in l, ∀ y, 1 ≤ y → |X s y| ≤ CX * Real.exp (-(c * y)))
    (hXlim : ∀ y, 0 < y → Tendsto (fun s => X s y) l (𝓝 0))
    (hP : ∀ᶠ s in l, IsPPc (P s) (AP s) (BP s) K κ)
    (hNA : ∀ᶠ s in l, (AP s).natDegree ≤ N) (hNB : ∀ᶠ s in l, (BP s).natDegree ≤ N)
    (hSA : ∀ᶠ s in l, ∑ j ∈ Finset.range (N + 1), |(AP s).coeff j| ≤ CA)
    (hSB : ∀ᶠ s in l, ∑ j ∈ Finset.range (N + 1), |(BP s).coeff j| ≤ CB) (w : ℤ) :
    Tendsto (fun s => Mstar (fun y => X s y * P s y) w
      - ∑ j ∈ Finset.range (N + 1), (AP s).coeff j * Mstar (X s) (w - j)) l (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, w - 1 ≤ (M : ℤ) := ⟨(w - 1).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  obtain ⟨M', hM'⟩ : ∃ M : ℕ, (k : ℤ) + 1 - w ≤ (M : ℤ) :=
    ⟨((k : ℤ) + 1 - w).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  -- the top half
  have htop : Tendsto (fun s => ∫ y in Ioi 1, X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
    have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (fun y => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) (volume.restrict (Ioi (1 : ℝ))) := by
      filter_upwards [hX, hP] with s hs hps
      exact (((hs.1.mono (Ioi_subset_Ioi zero_le_one)).mul
        ((hps.1.mono (Ioi_subset_Ioi zero_le_one)).sub
          ((continuousOn_eval_inv (AP s)).mono (Ioi_subset_Ioi zero_le_one)))).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => (lt_trans zero_lt_one hy).ne'))).aestronglyMeasurable
        measurableSet_Ioi
    have hbd : ∀ᶠ s in l, ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), ‖X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)‖ ≤ CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y) := by
      filter_upwards [hX1, hP, hNA, hNB, hSA, hSB] with s hs1 hps hna hnb hsa hsb
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy1 : 1 ≤ y := le_of_lt hy
      have hy0 : 0 < y := by linarith
      have hX := hs1 y hy1
      have hPB := hps.2.2.2.2 y hy1
      have hBy := abs_eval_le hnb hsb hy1
      have hAy := abs_eval_le_one hna (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy1)
      have hE : Real.exp (-(κ * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hyN : 1 ≤ y ^ N := one_le_pow₀ hy1
      have hPP : |P s y - (AP s).eval y⁻¹| ≤ (CB + K + CA) * y ^ N := by
        have a1 := abs_sub (P s y) ((AP s).eval y⁻¹)
        have a2 : |P s y| ≤ CB * y ^ N + K := by
          have := abs_sub_abs_le_abs_sub (P s y) ((BP s).eval y)
          have hKe : K * Real.exp (-(κ * y)) ≤ K := mul_le_of_le_one_right hK hE
          linarith
        nlinarith
      have hz : y ^ (w - 1) ≤ y ^ M := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hy1 hM
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hpe := pow_mul_exp_neg_le (N + M) hc hy0.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      calc |X s y| * |P s y - (AP s).eval y⁻¹| * y ^ (w - 1)
          ≤ CX * Real.exp (-(c * y)) * ((CB + K + CA) * y ^ N) * y ^ M :=
            mul_le_mul (mul_le_mul hX hPP (abs_nonneg _) (by positivity)) hz hzpos (by positivity)
        _ = CX * (CB + K + CA) * (y ^ (N + M) * Real.exp (-(c * y))) := by rw [pow_add]; ring
        _ ≤ CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial * Real.exp (-(c / 2 * y))) :=
            mul_le_mul_of_nonneg_left hpe (by positivity)
        _ = CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y) := by
            rw [neg_mul]; ring
    have hint : Integrable (fun y : ℝ => CX * (CB + K + CA) * ((2 / c) ^ (N + M) * (N + M).factorial) * Real.exp (-(c / 2) * y)) (volume.restrict (Ioi (1 : ℝ))) := by
      exact Integrable.const_mul (exp_neg_integrableOn_Ioi 1 (by positivity : (0 : ℝ) < c / 2)) _
    have hlim : ∀ᵐ y ∂(volume.restrict (Ioi (1 : ℝ))), Tendsto (fun s => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
      have hy1 : 1 ≤ y := le_of_lt hy
      have hy0 : 0 < y := by linarith
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hb : Tendsto (fun s => |X s y| * ((CB + K + CA) * y ^ N) * y ^ (w - 1)) l (𝓝 0) := by
        have h := (((hXlim y hy0).abs).mul_const ((CB + K + CA) * y ^ N)).mul_const (y ^ (w - 1))
        simpa using h
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hP, hNA, hNB, hSA, hSB] with s hps hna hnb hsa hsb
      have hPB := hps.2.2.2.2 y hy1
      have hBy := abs_eval_le hnb hsb hy1
      have hAy := abs_eval_le_one hna (inv_nonneg.mpr hy0.le) (inv_le_one_of_one_le₀ hy1)
      have hE : Real.exp (-(κ * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hyN : 1 ≤ y ^ N := one_le_pow₀ hy1
      have hPP : |P s y - (AP s).eval y⁻¹| ≤ (CB + K + CA) * y ^ N := by
        have a1 := abs_sub (P s y) ((AP s).eval y⁻¹)
        have a2 : |P s y| ≤ CB * y ^ N + K := by
          have := abs_sub_abs_le_abs_sub (P s y) ((BP s).eval y)
          have hKe : K * Real.exp (-(κ * y)) ≤ K := mul_le_of_le_one_right hK hE
          linarith
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPP (abs_nonneg _)) hzpos
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hlim
    simpa using h
  -- the bottom half
  have hbot : Tendsto (fun s => ∫ y in Ioc 0 1, X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
    have hmeas : ∀ᶠ s in l, AEStronglyMeasurable (fun y => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      filter_upwards [hX, hP] with s hs hps
      exact (((hs.1.mono Ioc_subset_Ioi_self).mul
        ((hps.1.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv (AP s)).mono Ioc_subset_Ioi_self))).mul
        ((continuousOn_zpow₀ (w - 1)).mono (fun y hy => hy.1.ne'))).aestronglyMeasurable measurableSet_Ioc
    have hbd : ∀ᶠ s in l, ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)‖ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial) := by
      filter_upwards [hX0, hP] with s hs0 hps
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have hy1 : y ≤ 1 := hy.2
      have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
      have hu0 : 0 ≤ y⁻¹ := (inv_pos.mpr hy0).le
      have hX := hs0 y hy0 hy1
      have hPA := hps.2.2.2.1 y hy0 hy1
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hz : y ^ (w - 1) ≤ y⁻¹ ^ (1 - w).toNat := by
        have e : y ^ (w - 1) = y⁻¹ ^ (1 - w) := by rw [inv_zpow', neg_sub]
        rw [e, ← zpow_natCast]
        exact zpow_le_zpow_right₀ hu (by first | exact Int.self_le_toNat _ | omega)
      have hcomb : y⁻¹ ^ k * y⁻¹ ^ (1 - w).toNat ≤ y⁻¹ ^ M' := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hu (by omega)
      have hkey : Real.exp (-(κ / y)) = Real.exp (-(κ * y⁻¹)) := by rw [div_eq_mul_inv]
      have hpe := pow_mul_exp_neg_le M' hκ hu0
      have hexp : Real.exp (-(κ / 2 * y⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hc0 : 0 ≤ (2 / κ) ^ M' * (M'.factorial : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      calc |X s y| * |P s y - (AP s).eval y⁻¹| * y ^ (w - 1)
          ≤ CX * y⁻¹ ^ k * (K * Real.exp (-(κ / y))) * y⁻¹ ^ (1 - w).toNat :=
            mul_le_mul (mul_le_mul hX hPA (abs_nonneg _) (by positivity)) hz hzpos (by positivity)
        _ = CX * K * ((y⁻¹ ^ k * y⁻¹ ^ (1 - w).toNat) * Real.exp (-(κ * y⁻¹))) := by rw [hkey]; ring
        _ ≤ CX * K * (y⁻¹ ^ M' * Real.exp (-(κ * y⁻¹))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le) (by positivity)
        _ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial * Real.exp (-(κ / 2 * y⁻¹))) :=
            mul_le_mul_of_nonneg_left hpe (by positivity)
        _ ≤ CX * K * ((2 / κ) ^ M' * M'.factorial * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hc0) (by positivity)
        _ = CX * K * ((2 / κ) ^ M' * M'.factorial) := by ring
    have hint : Integrable (fun _ : ℝ => CX * K * ((2 / κ) ^ M' * M'.factorial)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      exact integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
    have hlim : ∀ᵐ y ∂(volume.restrict (Ioc (0 : ℝ) 1)), Tendsto (fun s => X s y * (P s y - (AP s).eval y⁻¹) * y ^ (w - 1)) l (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0.le _
      have hb : Tendsto (fun s => |X s y| * (K * Real.exp (-(κ / y))) * y ^ (w - 1)) l (𝓝 0) := by
        have h := (((hXlim y hy0).abs).mul_const (K * Real.exp (-(κ / y)))).mul_const (y ^ (w - 1))
        simpa using h
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hP] with s hps
      have hPA := hps.2.2.2.1 y hy0 hy.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hzpos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPA (abs_nonneg _)) hzpos
    have h := tendsto_integral_filter_of_dominated_convergence _ hmeas hbd hint hlim
    simpa using h
  have hsum := htop.add hbot
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hX, hP, hNA] with s hs hps hna
  have hXP : IsPP (fun y => X s y * P s y) (AX s * AP s) 0 := by
    have h := hs.mul hps.isPP
    rw [zero_mul] at h
    exact h
  rw [hXP.Mstar_eq]
  simp only [hs.Mstar_eq]
  rw [single_soft_eq hs hps.isPP hna w]

end Tower.C6
