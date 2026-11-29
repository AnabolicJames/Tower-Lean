import Mathlib
import Tower.C6.LemmaNb

/-!
# The Gram rung, step G5 (part 6): the regularised Mellin transform `M*`

For `f` with pure-power expansions `A(1/y)` at `0` and `B(y)` at `∞` and exponentially small remainders (`IsPP f A B`),
`M*(f, w) = ∫₁^∞ (f - B) y^{w-1} + ∫₀¹ (f - A(1/y)) y^{w-1} - Σ_j b_j/(j + w) + Σ_j a_j/(w - j)`, the terms with a zero
denominator omitted: the meromorphic continuation in `w` of the Mellin transform with pure powers regularised to `0`, and at a pole
the constant term of the Laurent expansion (`MsAB`, `Mstar`).  The expansions are unique (`IsPP.A_unique`, `IsPP.B_unique`), so
`M*` is well defined (`IsPP.Mstar_eq`); it is linear (`Mstar_add`, `Mstar_const_mul`), vanishes on constants (`Mstar_const`), is
the Mellin transform when `A = B = 0` (`IsPP.Mstar_eq_integral`), and at `w = 1` it is the length-one regularised integral of a
letter (`IsPP.Mstar_one`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Uniqueness of the expansions -/

theorem poly_eq_zero_of_bound {D : Polynomial ℝ} {K κ : ℝ} (hκ : 0 < κ)
    (h : ∀ u, 1 ≤ u → |D.eval u| ≤ K * Real.exp (-(κ * u))) : D = 0 := by
  refine poly_eq_zero_of_tendsto ?_
  have hb : Tendsto (fun u => K * Real.exp (-(κ * u))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul K
    rw [mul_zero] at h1
    exact h1
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop 1] with u hu
  rw [Real.norm_eq_abs]
  exact h u hu

theorem IsPP.B_unique {f : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP f A' B') :
    B = B' := by
  obtain ⟨-, K, κ, hK, hκ, -, hinf⟩ := hf
  obtain ⟨-, K', κ', hK', hκ', -, hinf'⟩ := hg
  have hm : 0 < min κ κ' := lt_min hκ hκ'
  have hD : B - B' = 0 := by
    refine poly_eq_zero_of_bound (K := K + K') hm (fun u hu => ?_)
    have hu0 : 0 ≤ u := by linarith
    obtain ⟨a1, a2⟩ := abs_le.mp (hinf u hu)
    obtain ⟨b1, b2⟩ := abs_le.mp (hinf' u hu)
    have x1 : Real.exp (-(κ * u)) ≤ Real.exp (-(min κ κ' * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left κ κ') hu0))
    have x2 : Real.exp (-(κ' * u)) ≤ Real.exp (-(min κ κ' * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right κ κ') hu0))
    have y1 := mul_le_mul_of_nonneg_left x1 hK
    have y2 := mul_le_mul_of_nonneg_left x2 hK'
    have e : (K + K') * Real.exp (-(min κ κ' * u))
        = K * Real.exp (-(min κ κ' * u)) + K' * Real.exp (-(min κ κ' * u)) := by ring
    rw [Polynomial.eval_sub, abs_le]
    constructor <;> linarith
  exact sub_eq_zero.mp hD

theorem IsPP.A_unique {f : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP f A' B') :
    A = A' := by
  obtain ⟨-, K, κ, hK, hκ, h0, -⟩ := hf
  obtain ⟨-, K', κ', hK', hκ', h0', -⟩ := hg
  have hm : 0 < min κ κ' := lt_min hκ hκ'
  have hD : A - A' = 0 := by
    refine poly_eq_zero_of_bound (K := K + K') hm (fun u hu => ?_)
    have hu0 : 0 ≤ u := by linarith
    have hup : 0 < u := by linarith
    have hy0 : 0 < u⁻¹ := inv_pos.mpr hup
    have hy1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    have e1 := h0 u⁻¹ hy0 hy1
    have e2 := h0' u⁻¹ hy0 hy1
    rw [inv_inv, div_inv_eq_mul] at e1 e2
    obtain ⟨a1, a2⟩ := abs_le.mp e1
    obtain ⟨b1, b2⟩ := abs_le.mp e2
    have x1 : Real.exp (-(κ * u)) ≤ Real.exp (-(min κ κ' * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left κ κ') hu0))
    have x2 : Real.exp (-(κ' * u)) ≤ Real.exp (-(min κ κ' * u)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right κ κ') hu0))
    have y1 := mul_le_mul_of_nonneg_left x1 hK
    have y2 := mul_le_mul_of_nonneg_left x2 hK'
    have e : (K + K') * Real.exp (-(min κ κ' * u))
        = K * Real.exp (-(min κ κ' * u)) + K' * Real.exp (-(min κ κ' * u)) := by ring
    rw [Polynomial.eval_sub, abs_le]
    constructor <;> linarith
  exact sub_eq_zero.mp hD

theorem isPP_const (c : ℝ) : IsPP (fun _ => c) (Polynomial.C c) (Polynomial.C c) := by
  refine ⟨continuousOn_const, 0, 1, le_refl 0, one_pos, fun y _ _ => ?_, fun y _ => ?_⟩ <;> simp

/-! ### The polar parts -/

/-- `Σ_j b_j/(j + w)` over the `j` with `j + w ≠ 0`. -/
noncomputable def polInf (B : Polynomial ℝ) (w : ℤ) : ℝ :=
  B.sum (fun j b => if (j : ℤ) + w = 0 then 0 else b / ((j : ℝ) + w))

/-- `Σ_j a_j/(w - j)` over the `j` with `w - j ≠ 0`. -/
noncomputable def polZero (A : Polynomial ℝ) (w : ℤ) : ℝ :=
  A.sum (fun j a => if w - (j : ℤ) = 0 then 0 else a / ((w : ℝ) - j))

theorem polInf_add (B B' : Polynomial ℝ) (w : ℤ) : polInf (B + B') w = polInf B w + polInf B' w := by
  unfold polInf
  refine Polynomial.sum_add_index _ _ _ (fun j => by simp) (fun j a b => ?_)
  beta_reduce
  split_ifs <;> ring

theorem polZero_add (A A' : Polynomial ℝ) (w : ℤ) : polZero (A + A') w = polZero A w + polZero A' w := by
  unfold polZero
  refine Polynomial.sum_add_index _ _ _ (fun j => by simp) (fun j a b => ?_)
  beta_reduce
  split_ifs <;> ring

theorem polInf_C_mul (a : ℝ) (B : Polynomial ℝ) (w : ℤ) : polInf (Polynomial.C a * B) w = a * polInf B w := by
  unfold polInf
  rw [Polynomial.C_mul', Polynomial.sum_smul_index, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    beta_reduce
    split_ifs <;> ring
  · intro j
    simp

theorem polZero_C_mul (a : ℝ) (A : Polynomial ℝ) (w : ℤ) : polZero (Polynomial.C a * A) w = a * polZero A w := by
  unfold polZero
  rw [Polynomial.C_mul', Polynomial.sum_smul_index, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    beta_reduce
    split_ifs <;> ring
  · intro j
    simp

/-! ### Integrability of the remainders -/

theorem IsPP.integrableOn_top {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (w : ℤ) :
    IntegrableOn (fun y => (f y - B.eval y) * y ^ (w - 1)) (Ioi 1) := by
  obtain ⟨hc, K, κ, hK, hκ, -, hinf⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N : ℕ, w - 1 ≤ (N : ℤ) :=
    ⟨(w - 1).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  have hk2 : 0 < κ / 2 := by positivity
  have hg : IntegrableOn (fun y => K * ((2 / κ) ^ N * N.factorial) * Real.exp (-(κ / 2) * y)) (Ioi 1) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 1 hk2) _
  refine Integrable.mono' hg ?_ ?_
  · have h1 : ContinuousOn (fun y => (f y - B.eval y) * y ^ (w - 1)) (Ioi 1) := by
      refine ((hc.mono (Ioi_subset_Ioi zero_le_one)).sub B.continuous.continuousOn).mul ?_
      exact (continuousOn_zpow₀ (w - 1)).mono (fun y hy => (lt_trans zero_lt_one hy).ne')
    exact h1.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    beta_reduce
    have hy1 : 1 ≤ y := le_of_lt hy
    have hy0 : 0 ≤ y := by linarith
    have hz : y ^ (w - 1) ≤ y ^ N := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ hy1 hN
    have hzpos : 0 ≤ y ^ (w - 1) := zpow_nonneg hy0 _
    have hpe := pow_mul_exp_neg_le N hκ hy0
    have hKe : 0 ≤ K * Real.exp (-(κ * y)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hzpos]
    calc |f y - B.eval y| * y ^ (w - 1) ≤ K * Real.exp (-(κ * y)) * y ^ N :=
          mul_le_mul (hinf y hy1) hz hzpos hKe
      _ = K * (y ^ N * Real.exp (-(κ * y))) := by ring
      _ ≤ K * ((2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y))) := mul_le_mul_of_nonneg_left hpe hK
      _ = K * ((2 / κ) ^ N * N.factorial) * Real.exp (-(κ / 2) * y) := by rw [neg_mul]; ring

theorem IsPP.integrableOn_bot {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (w : ℤ) :
    IntegrableOn (fun y => (f y - A.eval y⁻¹) * y ^ (w - 1)) (Ioc 0 1) := by
  obtain ⟨hc, K, κ, hK, hκ, h0, -⟩ := hf
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 - w ≤ (N : ℤ) :=
    ⟨(1 - w).toNat, by first | exact Int.self_le_toNat _ | omega⟩
  have hg : IntegrableOn (fun _ : ℝ => K * ((2 / κ) ^ N * N.factorial)) (Ioc (0 : ℝ) 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := eNorm_ne_top)
  refine Integrable.mono' hg ?_ ?_
  · have h1 : ContinuousOn (fun y => (f y - A.eval y⁻¹) * y ^ (w - 1)) (Ioc 0 1) := by
      refine ((hc.mono Ioc_subset_Ioi_self).sub ((continuousOn_eval_inv A).mono Ioc_subset_Ioi_self)).mul ?_
      exact (continuousOn_zpow₀ (w - 1)).mono (fun y hy => hy.1.ne')
    exact h1.aestronglyMeasurable measurableSet_Ioc
  · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy => ?_)
    beta_reduce
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 := hy.2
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
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hzpos]
    calc |f y - A.eval y⁻¹| * y ^ (w - 1) ≤ K * Real.exp (-(κ / y)) * y⁻¹ ^ N :=
          mul_le_mul (h0 y hy0 hy1) hz hzpos hKe
      _ = K * (y⁻¹ ^ N * Real.exp (-(κ * y⁻¹))) := by rw [hkey]; ring
      _ ≤ K * ((2 / κ) ^ N * N.factorial * Real.exp (-(κ / 2 * y⁻¹))) := mul_le_mul_of_nonneg_left hpe hK
      _ ≤ K * ((2 / κ) ^ N * N.factorial * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hc0) hK
      _ = K * ((2 / κ) ^ N * N.factorial) := by ring

/-! ### The definition -/

/-- `M*(f, w)` for given expansions `A` at `0` and `B` at `∞`. -/
noncomputable def MsAB (f : ℝ → ℝ) (A B : Polynomial ℝ) (w : ℤ) : ℝ :=
  (∫ y in Ioi 1, (f y - B.eval y) * y ^ (w - 1)) + (∫ y in Ioc 0 1, (f y - A.eval y⁻¹) * y ^ (w - 1))
    - polInf B w + polZero A w

open Classical in
/-- The regularised Mellin transform `M*(f, w)` (`0` if `f` has no pure-power expansions). -/
noncomputable def Mstar (f : ℝ → ℝ) (w : ℤ) : ℝ :=
  if h : ∃ A B : Polynomial ℝ, IsPP f A B then MsAB f h.choose h.choose_spec.choose w else 0

theorem IsPP.Mstar_eq {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (w : ℤ) :
    Mstar f w = MsAB f A B w := by
  have hex : ∃ A B : Polynomial ℝ, IsPP f A B := ⟨A, B, hf⟩
  have hs : IsPP f hex.choose hex.choose_spec.choose := hex.choose_spec.choose_spec
  rw [Mstar, dif_pos hex, hs.B_unique hf, hs.A_unique hf]

/-! ### Linearity -/

theorem IsPP.MsAB_add {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} (hf : IsPP f A B) (hg : IsPP g A' B') (w : ℤ) :
    MsAB (fun y => f y + g y) (A + A') (B + B') w = MsAB f A B w + MsAB g A' B' w := by
  have e1 : ∫ y in Ioi 1, (f y + g y - (B + B').eval y) * y ^ (w - 1)
      = (∫ y in Ioi 1, (f y - B.eval y) * y ^ (w - 1)) + ∫ y in Ioi 1, (g y - B'.eval y) * y ^ (w - 1) := by
    rw [← integral_add (hf.integrableOn_top w) (hg.integrableOn_top w)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [Polynomial.eval_add]
    ring
  have e2 : ∫ y in Ioc 0 1, (f y + g y - (A + A').eval y⁻¹) * y ^ (w - 1)
      = (∫ y in Ioc 0 1, (f y - A.eval y⁻¹) * y ^ (w - 1)) + ∫ y in Ioc 0 1, (g y - A'.eval y⁻¹) * y ^ (w - 1) := by
    rw [← integral_add (hf.integrableOn_bot w) (hg.integrableOn_bot w)]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    simp only [Polynomial.eval_add]
    ring
  show (∫ y in Ioi 1, (f y + g y - (B + B').eval y) * y ^ (w - 1))
      + (∫ y in Ioc 0 1, (f y + g y - (A + A').eval y⁻¹) * y ^ (w - 1)) - polInf (B + B') w + polZero (A + A') w
      = MsAB f A B w + MsAB g A' B' w
  rw [e1, e2, polInf_add, polZero_add]
  unfold MsAB
  ring

theorem IsPP.MsAB_const_mul {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (a : ℝ) (w : ℤ) :
    MsAB (fun y => a * f y) (Polynomial.C a * A) (Polynomial.C a * B) w = a * MsAB f A B w := by
  have e1 : ∫ y in Ioi 1, (a * f y - (Polynomial.C a * B).eval y) * y ^ (w - 1)
      = a * ∫ y in Ioi 1, (f y - B.eval y) * y ^ (w - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have e2 : ∫ y in Ioc 0 1, (a * f y - (Polynomial.C a * A).eval y⁻¹) * y ^ (w - 1)
      = a * ∫ y in Ioc 0 1, (f y - A.eval y⁻¹) * y ^ (w - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  show (∫ y in Ioi 1, (a * f y - (Polynomial.C a * B).eval y) * y ^ (w - 1))
      + (∫ y in Ioc 0 1, (a * f y - (Polynomial.C a * A).eval y⁻¹) * y ^ (w - 1))
      - polInf (Polynomial.C a * B) w + polZero (Polynomial.C a * A) w = a * MsAB f A B w
  rw [e1, e2, polInf_C_mul, polZero_C_mul]
  unfold MsAB
  ring

theorem Mstar_add {f g : ℝ → ℝ} (hf : HasPP f) (hg : HasPP g) (w : ℤ) :
    Mstar (fun y => f y + g y) w = Mstar f w + Mstar g w := by
  obtain ⟨A, B, hfp⟩ := hf
  obtain ⟨A', B', hgp⟩ := hg
  rw [(hfp.add hgp).Mstar_eq, hfp.Mstar_eq, hgp.Mstar_eq, hfp.MsAB_add hgp]

theorem Mstar_const_mul {f : ℝ → ℝ} (hf : HasPP f) (a : ℝ) (w : ℤ) :
    Mstar (fun y => a * f y) w = a * Mstar f w := by
  obtain ⟨A, B, hfp⟩ := hf
  rw [(hfp.const_mul a).Mstar_eq, hfp.Mstar_eq, hfp.MsAB_const_mul a]

/-- `M*` vanishes on constants (pure powers are regularised to `0`). -/
theorem Mstar_const (c : ℝ) (w : ℤ) : Mstar (fun _ => c) w = 0 := by
  rw [(isPP_const c).Mstar_eq]
  by_cases hw : w = 0 <;> simp [MsAB, polInf, polZero, Polynomial.sum_C_index, hw]

/-! ### Two evaluations -/

/-- With no pure powers, `M*` is the Mellin transform. -/
theorem IsPP.Mstar_eq_integral {f : ℝ → ℝ} (hf : IsPP f 0 0) (w : ℤ) :
    Mstar f w = ∫ y in Ioi 0, f y * y ^ (w - 1) := by
  rw [hf.Mstar_eq]
  have h1 := hf.integrableOn_top w
  have h0 := hf.integrableOn_bot w
  simp only [Polynomial.eval_zero, sub_zero] at h1 h0
  have hp1 : polInf 0 w = 0 := by simp [polInf]
  have hp0 : polZero 0 w = 0 := by simp [polZero]
  unfold MsAB
  rw [hp1, hp0]
  simp only [Polynomial.eval_zero, sub_zero]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h0 h1]
  ring

/-- At `w = 1`, `M*` of a letter is its length-one regularised integral. -/
theorem IsPP.Mstar_one {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) : Mstar f 1 = RI1 f := by
  rw [hf.Mstar_eq, RI1_eq hf hA0 hA1]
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

end Tower.C6
