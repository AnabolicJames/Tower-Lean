import Mathlib
import Tower.C6.S2Letter

/-!
# Wave C6-L68: (I1) for any pair of pure-power functions

Step 11, part 5 of the Gram rung (Lemma R′).  If `f` has the expansions `cf y^{-k}` at `0`
(`k ≥ 2`) and `bf` at `∞`, and `g` has the expansions `A_g(1/y)` at `0` (no constant, no `1/y`
term) and `cg` at `∞`, then
`RI2 f g = ∫₀^∞ (f - cf y^{-k}) (rp g + cg y) - cg M*(f, 2) + cf M*(rp g, 1 - k)`.
No parity condition is needed: the polar constants of the three regularised transforms cancel.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Polar parts of monomials -/

theorem polInf_monomial (a : ℝ) (n : ℕ) (w : ℤ) :
    polInf (Polynomial.monomial n a) w = if (n : ℤ) + w = 0 then 0 else a / (((n : ℤ) + w : ℤ) : ℝ) := by
  unfold polInf
  refine (Polynomial.sum_monomial_index a _ ?_).trans ?_
  all_goals simp

theorem polZero_monomial (a : ℝ) (n : ℕ) (w : ℤ) :
    polZero (Polynomial.monomial n a) w = if w - (n : ℤ) = 0 then 0 else a / ((w - (n : ℤ) : ℤ) : ℝ) := by
  unfold polZero
  refine (Polynomial.sum_monomial_index a _ ?_).trans ?_
  all_goals simp

theorem polInf_CX (a : ℝ) (n : ℕ) (w : ℤ) :
    polInf (Polynomial.C a * Polynomial.X ^ n) w
      = if (n : ℤ) + w = 0 then 0 else a / (((n : ℤ) + w : ℤ) : ℝ) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact polInf_monomial a n w

theorem polZero_CX (a : ℝ) (n : ℕ) (w : ℤ) :
    polZero (Polynomial.C a * Polynomial.X ^ n) w
      = if w - (n : ℤ) = 0 then 0 else a / ((w - (n : ℤ) : ℤ) : ℝ) := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact polZero_monomial a n w

/-- Multiplying by `c X^k` shifts the polar part at `0` by `k`. -/
theorem polZero_shift (c : ℝ) (k : ℕ) (A : Polynomial ℝ) (w : ℤ) :
    polZero (Polynomial.C c * Polynomial.X ^ k * A) w = c * polZero A (w - k) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, polZero_add, polZero_add, hp, hq]
    ring
  | monomial n a =>
    rw [mul_assoc, Polynomial.X_pow_mul_monomial, Polynomial.C_mul_monomial, polZero_monomial,
      polZero_monomial]
    have he : w - ((n + k : ℕ) : ℤ) = w - (k : ℤ) - (n : ℤ) := by omega
    by_cases h : w - (k : ℤ) - (n : ℤ) = 0
    · rw [if_pos (he.trans h), if_pos h, mul_zero]
    · rw [if_neg (fun h' => h (he.symm.trans h')), if_neg h, he]
      ring

theorem intB_C (c : ℝ) : intB (Polynomial.C c) = Polynomial.C c * Polynomial.X ^ 1 := by
  first
    | (unfold intB; rw [Polynomial.natDegree_C, zero_add, Finset.sum_range_one, Polynomial.coeff_C_zero]; norm_num)
    | simp [intB]

theorem neg_intB_C (c : ℝ) : -intB (Polynomial.C c) = Polynomial.C (-c) * Polynomial.X ^ 1 := by
  rw [intB_C, Polynomial.C_neg, neg_mul]

theorem coeff_CXk_mul (c : ℝ) {k : ℕ} (A : Polynomial ℝ) {n : ℕ} (hn : n < k) :
    (Polynomial.C c * Polynomial.X ^ k * A).coeff n = 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (show ¬ (k ≤ n) by omega),
    mul_zero]

/-! ### The exponents -/

theorem i1_zpow_one (y : ℝ) : y ^ ((1 : ℤ) - 1) = 1 := by norm_num

theorem i1_zpow_two (y : ℝ) : y ^ ((2 : ℤ) - 1) = y := by norm_num

theorem i1_zpow_k (y : ℝ) (k : ℕ) : y ^ (1 - (k : ℤ) - 1) = y⁻¹ ^ k := by
  rw [show (1 - (k : ℤ) - 1) = -(k : ℤ) by ring, zpow_neg, zpow_natCast, ← inv_pow]

/-! ### The pointwise identities -/

theorem I1_top_id (f r : ℝ → ℝ) (cf bf cg : ℝ) (k : ℕ) (y : ℝ) :
    (f y * r y - (Polynomial.C bf * (Polynomial.C (-cg) * Polynomial.X ^ 1)).eval y) * y ^ ((1 : ℤ) - 1)
      + cg * ((f y - (Polynomial.C bf).eval y) * y ^ ((2 : ℤ) - 1))
      - cf * ((r y - (Polynomial.C (-cg) * Polynomial.X ^ 1).eval y) * y ^ (1 - (k : ℤ) - 1))
      = (f y - cf * y⁻¹ ^ k) * (r y + cg * y) := by
  rw [i1_zpow_one, i1_zpow_two, i1_zpow_k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem I1_bot_id (f r : ℝ → ℝ) (cf cg : ℝ) (k : ℕ) (Ar : Polynomial ℝ) (y : ℝ) :
    (f y * r y - (Polynomial.C cf * Polynomial.X ^ k * Ar).eval y⁻¹) * y ^ ((1 : ℤ) - 1)
      + cg * ((f y - (Polynomial.C cf * Polynomial.X ^ k).eval y⁻¹) * y ^ ((2 : ℤ) - 1))
      - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1))
      = (f y - cf * y⁻¹ ^ k) * (r y + cg * y) := by
  rw [i1_zpow_one, i1_zpow_two, i1_zpow_k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-! ### The integral identity -/

theorem I1_core {f r F : ℝ → ℝ} {Af Bf Ar Br AF BF : Polynomial ℝ} {cf cg : ℝ} {k : ℕ}
    (hf : IsPP f Af Bf) (hr : IsPP r Ar Br) (hF : IsPP F AF BF)
    (htop : ∀ y, 1 < y → (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
      + cg * ((f y - Bf.eval y) * y ^ ((2 : ℤ) - 1))
      - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)) = (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
    (hbot : ∀ y, 0 < y → y ≤ 1 → (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
      + cg * ((f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1))
      - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)) = (f y - cf * y⁻¹ ^ k) * (r y + cg * y)) :
    MsAB F AF BF 1 + polInf BF 1 - polZero AF 1
      = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
        - cg * (MsAB f Af Bf 2 + polInf Bf 2 - polZero Af 2)
        + cf * (MsAB r Ar Br (1 - k) + polInf Br (1 - k) - polZero Ar (1 - k)) := by
  have t1 := hF.integrableOn_top 1
  have t2 := hf.integrableOn_top 2
  have t3 := hr.integrableOn_top (1 - k)
  have b1 := hF.integrableOn_bot 1
  have b2 := hf.integrableOn_bot 2
  have b3 := hr.integrableOn_bot (1 - k)
  -- the part on `(1, ∞)`
  have eT1 : (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Bf.eval y) * y ^ ((2 : ℤ) - 1)))
      = (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1))
        + cg * ∫ y in Ioi 1, (f y - Bf.eval y) * y ^ ((2 : ℤ) - 1) := by
    rw [integral_add t1 (Integrable.const_mul t2 cg), integral_const_mul]
  have eT2 : (∫ y in Ioi 1, ((F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Bf.eval y) * y ^ ((2 : ℤ) - 1)))
        - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)))
      = (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Bf.eval y) * y ^ ((2 : ℤ) - 1)))
        - cf * ∫ y in Ioi 1, (r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1) := by
    have h := integral_sub (Integrable.add t1 (Integrable.const_mul t2 cg)) (Integrable.const_mul t3 cf)
    rw [← integral_const_mul]
    exact h
  have eT3 : (∫ y in Ioi 1, (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
      = ∫ y in Ioi 1, ((F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Bf.eval y) * y ^ ((2 : ℤ) - 1)))
        - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => (htop y hy).symm)
  have iT : IntegrableOn (fun y => (f y - cf * y⁻¹ ^ k) * (r y + cg * y)) (Ioi 1) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => htop y hy) measurableSet_Ioi
    exact Integrable.sub (Integrable.add t1 (Integrable.const_mul t2 cg)) (Integrable.const_mul t3 cf)
  -- the part on `(0, 1]`
  have eB1 : (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1)))
      = (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1))
        + cg * ∫ y in Ioc 0 1, (f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1) := by
    rw [integral_add b1 (Integrable.const_mul b2 cg), integral_const_mul]
  have eB2 : (∫ y in Ioc 0 1, ((F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1)))
        - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)))
      = (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1)))
        - cf * ∫ y in Ioc 0 1, (r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1) := by
    have h := integral_sub (Integrable.add b1 (Integrable.const_mul b2 cg)) (Integrable.const_mul b3 cf)
    rw [← integral_const_mul]
    exact h
  have eB3 : (∫ y in Ioc 0 1, (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
      = ∫ y in Ioc 0 1, ((F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        + cg * ((f y - Af.eval y⁻¹) * y ^ ((2 : ℤ) - 1)))
        - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => (hbot y hy.1 hy.2).symm)
  have iB : IntegrableOn (fun y => (f y - cf * y⁻¹ ^ k) * (r y + cg * y)) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => hbot y hy.1 hy.2) measurableSet_Ioc
    exact Integrable.sub (Integrable.add b1 (Integrable.const_mul b2 cg)) (Integrable.const_mul b3 cf)
  have eSplit : (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
      = (∫ y in Ioc 0 1, (f y - cf * y⁻¹ ^ k) * (r y + cg * y))
        + ∫ y in Ioi 1, (f y - cf * y⁻¹ ^ k) * (r y + cg * y) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi iB iT]
  rw [eSplit, eT3, eT2, eT1, eB3, eB2, eB1]
  unfold MsAB
  ring

/-! ### The polar constants -/

theorem I1_consts (bf cf cg : ℝ) (k : ℕ) (Ar : Polynomial ℝ) :
    polInf (Polynomial.C bf * (Polynomial.C (-cg) * Polynomial.X ^ 1)) 1
        - polZero (Polynomial.C cf * Polynomial.X ^ k * Ar) 1
      = -cg * (polInf (Polynomial.C bf) 2 - polZero (Polynomial.C cf * Polynomial.X ^ k) 2)
        + cf * (polInf (Polynomial.C (-cg) * Polynomial.X ^ 1) (1 - k) - polZero Ar (1 - k)) := by
  have e1 : Polynomial.C bf * (Polynomial.C (-cg) * Polynomial.X ^ 1)
      = Polynomial.C (bf * -cg) * Polynomial.X ^ 1 := by
    rw [← mul_assoc, ← Polynomial.C_mul]
  have e2 : (Polynomial.C bf : Polynomial ℝ) = Polynomial.C bf * Polynomial.X ^ 0 := by
    rw [pow_zero, mul_one]
  have n1 : ¬ (((1 : ℕ) : ℤ) + 1 = 0) := by norm_num
  have n2 : ¬ (((0 : ℕ) : ℤ) + 2 = 0) := by norm_num
  have hA : ((1 : ℕ) : ℤ) + (1 - (k : ℤ)) = 2 - (k : ℤ) := by push_cast; ring
  rw [e1, polZero_shift, polInf_CX, if_neg n1, polInf_CX, hA]
  rw [e2, polInf_CX, if_neg n2, polZero_CX]
  by_cases h2 : (2 : ℤ) - (k : ℤ) = 0
  · rw [if_pos h2, if_pos h2]
    push_cast
    ring
  · rw [if_neg h2, if_neg h2]
    push_cast
    ring

/-! ### (I1) -/

/-- **(I1).**  `RI2 f g = ∫₀^∞ (f - cf y^{-k}) (rp g + cg y) dy - cg M*(f, 2) + cf M*(rp g, 1 - k)`. -/
theorem RI2_eq_T1 {f g : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) {cf bf cg : ℝ} {Ag : Polynomial ℝ}
    (hf : IsPP f (Polynomial.C cf * Polynomial.X ^ k) (Polynomial.C bf))
    (hg : IsPP g Ag (Polynomial.C cg)) (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) :
    RI2 f g = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k) * (rp g y + cg * y))
      - cg * Mstar f 2 + cf * Mstar (rp g) (1 - k) := by
  obtain ⟨Ar, hAr⟩ : ∃ Ar : Polynomial ℝ, Ar = intA Ag + Polynomial.C (czero g Ag (Polynomial.C cg)) :=
    ⟨_, rfl⟩
  have hr : IsPP (rp g) Ar (Polynomial.C (-cg) * Polynomial.X ^ 1) := by
    have h := hg.isPP_rp hA0 hA1
    rw [← hAr, neg_intB_C] at h
    exact h
  have hF := hf.mul hr
  have hAF0 := coeff_CXk_mul cf Ar (show 0 < k by omega)
  have hAF1 := coeff_CXk_mul cf Ar (show 1 < k by omega)
  have e0 : RI2 f g = Mstar (fun y => f y * rp g y) 1 := (hF.Mstar_one hAF0 hAF1).symm
  have hcore := I1_core (cf := cf) (cg := cg) (k := k) hf hr hF
    (fun y _ => I1_top_id f (rp g) cf bf cg k y) (fun y _ _ => I1_bot_id f (rp g) cf cg k Ar y)
  have hc := I1_consts bf cf cg k Ar
  rw [e0, hF.Mstar_eq, hf.Mstar_eq, hr.Mstar_eq]
  linear_combination hcore - hc

end Tower.C6
