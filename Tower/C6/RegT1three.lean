import Mathlib
import Tower.C6.LemmaI2c

/-!
# Wave C6-L110: (I1) for length-three words with a hard first letter

The fL side of the anchor, step 2.  If `f` has the expansions `cf y^{-k}` at `0` (`k ≥ 2`) and `bf` at `∞`, and `g`, `h` are letters
with constants `cg`, `ch` at `∞`, then with `G = rp(g · rp h)` (expansion `(cg ch/2) y²` at `∞`):
`RI₃(f, g, h) = ∫₀^∞ (f - cf y^{-k}) (G - (cg ch/2) y²) + (cg ch/2) M*(f, 3) + cf M*(G, 1 - k)`  (**`RI3_eq_T1`**).
The integral is absolutely convergent; the soft behaviour of the anchor sits in `M*(G, 1 - k)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem intB_CX1 (a : ℝ) : intB (Polynomial.C a * Polynomial.X ^ 1) = Polynomial.C (a / 2) * Polynomial.X ^ 2 := by
  by_cases ha : a = 0
  · subst ha
    simp [intB]
  · have hd : (Polynomial.C a * Polynomial.X ^ 1 : Polynomial ℝ).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X_pow 1 a ha
    unfold intB
    rw [hd, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_C_mul_X_pow]
    first
      | norm_num
      | simp

theorem neg_intB_CX1 (a : ℝ) :
    -intB (Polynomial.C a * Polynomial.X ^ 1) = Polynomial.C (-a / 2) * Polynomial.X ^ 2 := by
  rw [intB_CX1, ← neg_mul, ← Polynomial.C_neg, neg_div]

theorem i1_zpow_three (y : ℝ) : y ^ ((3 : ℤ) - 1) = y ^ 2 := by norm_num

theorem I1_top_id3 (f r : ℝ → ℝ) (cf bf c : ℝ) (k : ℕ) (y : ℝ) :
    (f y * r y - (Polynomial.C bf * (Polynomial.C c * Polynomial.X ^ 2)).eval y) * y ^ ((1 : ℤ) - 1)
      - c * ((f y - (Polynomial.C bf).eval y) * y ^ ((3 : ℤ) - 1))
      - cf * ((r y - (Polynomial.C c * Polynomial.X ^ 2).eval y) * y ^ (1 - (k : ℤ) - 1))
      = (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2) := by
  rw [i1_zpow_one, i1_zpow_three, i1_zpow_k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem I1_bot_id3 (f r : ℝ → ℝ) (cf c : ℝ) (k : ℕ) (Ar : Polynomial ℝ) (y : ℝ) :
    (f y * r y - (Polynomial.C cf * Polynomial.X ^ k * Ar).eval y⁻¹) * y ^ ((1 : ℤ) - 1)
      - c * ((f y - (Polynomial.C cf * Polynomial.X ^ k).eval y⁻¹) * y ^ ((3 : ℤ) - 1))
      - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1))
      = (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2) := by
  rw [i1_zpow_one, i1_zpow_three, i1_zpow_k]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem I1_core3 {f r F : ℝ → ℝ} {Af Bf Ar Br AF BF : Polynomial ℝ} {cf c : ℝ} {k : ℕ}
    (hf : IsPP f Af Bf) (hr : IsPP r Ar Br) (hF : IsPP F AF BF)
    (htop : ∀ y, 1 < y → (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
      - c * ((f y - Bf.eval y) * y ^ ((3 : ℤ) - 1))
      - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)) = (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
    (hbot : ∀ y, 0 < y → y ≤ 1 → (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
      - c * ((f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1))
      - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)) = (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2)) :
    MsAB F AF BF 1 + polInf BF 1 - polZero AF 1
      = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
        + c * (MsAB f Af Bf 3 + polInf Bf 3 - polZero Af 3)
        + cf * (MsAB r Ar Br (1 - k) + polInf Br (1 - k) - polZero Ar (1 - k)) := by
  have t1 := hF.integrableOn_top 1
  have t2 := hf.integrableOn_top 3
  have t3 := hr.integrableOn_top (1 - k)
  have b1 := hF.integrableOn_bot 1
  have b2 := hf.integrableOn_bot 3
  have b3 := hr.integrableOn_bot (1 - k)
  have eT1 : (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Bf.eval y) * y ^ ((3 : ℤ) - 1)))
      = (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1))
        - c * ∫ y in Ioi 1, (f y - Bf.eval y) * y ^ ((3 : ℤ) - 1) := by
    rw [integral_sub t1 (Integrable.const_mul t2 c), integral_const_mul]
  have eT2 : (∫ y in Ioi 1, ((F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Bf.eval y) * y ^ ((3 : ℤ) - 1)))
        - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)))
      = (∫ y in Ioi 1, (F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Bf.eval y) * y ^ ((3 : ℤ) - 1)))
        - cf * ∫ y in Ioi 1, (r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1) := by
    have h := integral_sub (Integrable.sub t1 (Integrable.const_mul t2 c)) (Integrable.const_mul t3 cf)
    rw [← integral_const_mul]
    exact h
  have eT3 : (∫ y in Ioi 1, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
      = ∫ y in Ioi 1, ((F y - BF.eval y) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Bf.eval y) * y ^ ((3 : ℤ) - 1)))
        - cf * ((r y - Br.eval y) * y ^ (1 - (k : ℤ) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => (htop y hy).symm)
  have iT : IntegrableOn (fun y => (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2)) (Ioi 1) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => htop y hy) measurableSet_Ioi
    exact Integrable.sub (Integrable.sub t1 (Integrable.const_mul t2 c)) (Integrable.const_mul t3 cf)
  have eB1 : (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1)))
      = (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1))
        - c * ∫ y in Ioc 0 1, (f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1) := by
    rw [integral_sub b1 (Integrable.const_mul b2 c), integral_const_mul]
  have eB2 : (∫ y in Ioc 0 1, ((F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1)))
        - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)))
      = (∫ y in Ioc 0 1, (F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1)))
        - cf * ∫ y in Ioc 0 1, (r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1) := by
    have h := integral_sub (Integrable.sub b1 (Integrable.const_mul b2 c)) (Integrable.const_mul b3 cf)
    rw [← integral_const_mul]
    exact h
  have eB3 : (∫ y in Ioc 0 1, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
      = ∫ y in Ioc 0 1, ((F y - AF.eval y⁻¹) * y ^ ((1 : ℤ) - 1)
        - c * ((f y - Af.eval y⁻¹) * y ^ ((3 : ℤ) - 1)))
        - cf * ((r y - Ar.eval y⁻¹) * y ^ (1 - (k : ℤ) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => (hbot y hy.1 hy.2).symm)
  have iB : IntegrableOn (fun y => (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2)) (Ioc 0 1) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => hbot y hy.1 hy.2) measurableSet_Ioc
    exact Integrable.sub (Integrable.sub b1 (Integrable.const_mul b2 c)) (Integrable.const_mul b3 cf)
  have eSplit : (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
      = (∫ y in Ioc 0 1, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2))
        + ∫ y in Ioi 1, (f y - cf * y⁻¹ ^ k) * (r y - c * y ^ 2) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi iB iT]
  rw [eSplit, eT3, eT2, eT1, eB3, eB2, eB1]
  unfold MsAB
  ring

theorem I1_consts3 (bf cf c : ℝ) (k : ℕ) (Ar : Polynomial ℝ) :
    polInf (Polynomial.C bf * (Polynomial.C c * Polynomial.X ^ 2)) 1
        - polZero (Polynomial.C cf * Polynomial.X ^ k * Ar) 1
      = c * (polInf (Polynomial.C bf) 3 - polZero (Polynomial.C cf * Polynomial.X ^ k) 3)
        + cf * (polInf (Polynomial.C c * Polynomial.X ^ 2) (1 - k) - polZero Ar (1 - k)) := by
  have e1 : Polynomial.C bf * (Polynomial.C c * Polynomial.X ^ 2)
      = Polynomial.C (bf * c) * Polynomial.X ^ 2 := by
    rw [← mul_assoc, ← Polynomial.C_mul]
  have e2 : (Polynomial.C bf : Polynomial ℝ) = Polynomial.C bf * Polynomial.X ^ 0 := by
    rw [pow_zero, mul_one]
  have n1 : ¬ (((2 : ℕ) : ℤ) + 1 = 0) := by norm_num
  have n2 : ¬ (((0 : ℕ) : ℤ) + 3 = 0) := by norm_num
  rw [e1, polZero_shift, polInf_CX, if_neg n1, polInf_CX, e2, polInf_CX, if_neg n2, polZero_CX]
  have hA : ((2 : ℕ) : ℤ) + (1 - (k : ℤ)) = 3 - (k : ℤ) := by push_cast; ring
  rw [hA]
  have c1 : ((((2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = 3 := by norm_num
  have c2 : ((((0 : ℕ) : ℤ) + 3 : ℤ) : ℝ) = 3 := by norm_num
  rw [c1, c2]
  by_cases h3 : (3 : ℤ) - (k : ℤ) = 0
  · rw [if_pos h3, if_pos h3]
    ring
  · rw [if_neg h3, if_neg h3]
    ring

/-- `rp` of a function with a linear expansion `b y` at `∞`. -/
theorem isPP_rp_lin {g : ℝ → ℝ} {Ag : Polynomial ℝ} {b : ℝ} (hg : IsPP g Ag (Polynomial.C b * Polynomial.X ^ 1))
    (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) :
    IsPP (rp g) (intA Ag + Polynomial.C (czero g Ag (Polynomial.C b * Polynomial.X ^ 1)))
      (Polynomial.C (-b / 2) * Polynomial.X ^ 2) := by
  have h := hg.isPP_rp hA0 hA1
  rw [neg_intB_CX1] at h
  exact h

theorem coeff_mul_of_dvd_two {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) (A' : Polynomial ℝ) :
    (A * A').coeff 0 = 0 ∧ (A * A').coeff 1 = 0 := by
  have hdvd : Polynomial.X ^ 2 ∣ A := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d
    · exact hA0
    · exact hA1
  have hdvd' : Polynomial.X ^ 2 ∣ A * A' := dvd_mul_of_dvd_left hdvd A'
  rw [Polynomial.X_pow_dvd_iff] at hdvd'
  exact ⟨hdvd' 0 (by norm_num), hdvd' 1 (by norm_num)⟩

/-- **(I1) for length three.** -/
theorem RI3_eq_T1 {f g h : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) {cf bf cg ch : ℝ} {Ag Ah : Polynomial ℝ}
    (hf : IsPP f (Polynomial.C cf * Polynomial.X ^ k) (Polynomial.C bf))
    (hg : IsPP g Ag (Polynomial.C cg)) (hAg0 : Ag.coeff 0 = 0) (hAg1 : Ag.coeff 1 = 0)
    (hh : IsPP h Ah (Polynomial.C ch)) (hAh0 : Ah.coeff 0 = 0) (hAh1 : Ah.coeff 1 = 0) :
    RI3 f g h = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ k)
        * (rp (fun z => g z * rp h z) y - cg * ch / 2 * y ^ 2))
      + cg * ch / 2 * Mstar f 3 + cf * Mstar (fun y => rp (fun z => g z * rp h z) y) (1 - k) := by
  have hrh := isPP_rp_C hh hAh0 hAh1
  have hgr0 := hg.mul hrh
  have eB : Polynomial.C cg * (Polynomial.C (-ch) * Polynomial.X ^ 1)
      = Polynomial.C (-(cg * ch)) * Polynomial.X ^ 1 := by
    rw [← mul_assoc, ← Polynomial.C_mul, show cg * -ch = -(cg * ch) by ring]
  rw [eB] at hgr0
  obtain ⟨cA0, cA1⟩ := coeff_mul_of_dvd_two hAg0 hAg1
    (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch)))
  have hG0 := isPP_rp_lin hgr0 cA0 cA1
  have eC : Polynomial.C (-(-(cg * ch)) / 2) * Polynomial.X ^ 2
      = Polynomial.C (cg * ch / 2) * Polynomial.X ^ 2 := by
    rw [neg_neg]
  rw [eC] at hG0
  have hF := hf.mul hG0
  have hAF0 := coeff_CXk_mul cf (intA (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
    + Polynomial.C (czero (fun y => g y * rp h y) (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
      (Polynomial.C (-(cg * ch)) * Polynomial.X ^ 1))) (show 0 < k by omega)
  have hAF1 := coeff_CXk_mul cf (intA (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
    + Polynomial.C (czero (fun y => g y * rp h y) (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
      (Polynomial.C (-(cg * ch)) * Polynomial.X ^ 1))) (show 1 < k by omega)
  have e0 : RI3 f g h = Mstar (fun y => f y * rp (fun z => g z * rp h z) y) 1 :=
    (hF.Mstar_one hAF0 hAF1).symm
  have hcore := I1_core3 (cf := cf) (c := cg * ch / 2) (k := k) hf hG0 hF
    (fun y _ => I1_top_id3 f _ cf bf (cg * ch / 2) k y) (fun y _ _ => I1_bot_id3 f _ cf (cg * ch / 2) k _ y)
  have hc := I1_consts3 bf cf (cg * ch / 2) k
    (intA (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
      + Polynomial.C (czero (fun y => g y * rp h y) (Ag * (intA Ah + Polynomial.C (czero h Ah (Polynomial.C ch))))
        (Polynomial.C (-(cg * ch)) * Polynomial.X ^ 1)))
  rw [e0, hF.Mstar_eq, hf.Mstar_eq, hG0.Mstar_eq]
  linear_combination hcore - hc

end Tower.C6
