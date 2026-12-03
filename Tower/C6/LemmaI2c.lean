import Mathlib
import Tower.C6.LemmaI2

/-!
# Wave C6-L70: (I2), the constants

Step 11, part 7 of the Gram rung (Lemma R′).  The polar constants left by `MsAB_rp_ibp` reduce to
`-[w = -1] cg` for every integer `w ≤ -1`: the `A_g` terms cancel termwise, the `czero` terms cancel,
and the `cg` terms leave only the resonance at `w = -1`.  Hence
`w M*(rp g, w) = M*(g, w+1) - [w = -1] cg` and `M*(rp g, 1-k) = M*(g, 2-k)/(1-k) + [k = 2] cg`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem polZero_zero (w : ℤ) : polZero 0 w = 0 := by simp [polZero]

theorem polZero_finsetSum (s : Finset ℕ) (p : ℕ → Polynomial ℝ) (w : ℤ) :
    polZero (∑ i ∈ s, p i) w = ∑ i ∈ s, polZero (p i) w := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact polZero_zero w
  | insert i t hi IH => rw [Finset.sum_insert hi, Finset.sum_insert hi, polZero_add, IH]

theorem polZero_intA (A : Polynomial ℝ) {w : ℤ} (hw : w ≤ -1) :
    polZero (intA A) w = ∑ j ∈ Finset.range (A.natDegree + 1),
      A.coeff (j + 1 + 1) / ((j : ℝ) + 1) / ((w - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
  unfold intA
  rw [polZero_finsetSum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [polZero_CX, if_neg (show ¬ (w - ((j + 1 : ℕ) : ℤ) = 0) by omega)]

theorem polZero_Ag_succ {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) {w : ℤ}
    (hw : w ≤ -1) :
    polZero A (w + 1) = ∑ j ∈ Finset.range (A.natDegree + 1),
      A.coeff (j + 1 + 1) / (((w + 1 : ℤ) : ℝ) - ((j + 1 + 1 : ℕ) : ℝ)) := by
  unfold polZero
  rw [Polynomial.sum_over_range' A _ (A.natDegree + 1 + 1 + 1) (by omega), Finset.sum_range_succ',
    Finset.sum_range_succ']
  · simp only [zero_add, hA0, hA1, zero_div, ite_self, add_zero]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [if_neg (show ¬ (w + 1 - ((j + 1 + 1 : ℕ) : ℤ) = 0) by omega)]
  · intro n
    simp

theorem i2_term (a : ℝ) (j : ℕ) {w : ℤ} (hw : w ≤ -1) :
    -(a / (((w + 1 : ℤ) : ℝ) - ((j + 1 + 1 : ℕ) : ℝ))) - a / ((j : ℝ) + 1) * 1 ^ (j + 1)
      + (w : ℝ) * (a / ((j : ℝ) + 1) / ((w - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = 0 := by
  have e1 : ((w + 1 : ℤ) : ℝ) - ((j + 1 + 1 : ℕ) : ℝ) = (w : ℝ) - j - 1 := by first | (push_cast; ring) | (push_cast; done) | simp
  have e2 : ((w - ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (w : ℝ) - j - 1 := by first | (push_cast; ring) | (push_cast; done) | simp
  have hw' : (w : ℝ) ≤ -1 := by exact_mod_cast hw
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hD : (w : ℝ) - j - 1 ≠ 0 := (show (w : ℝ) - j - 1 < 0 by linarith).ne
  have hJ : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [e1, e2, one_pow, mul_one]
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- The `A_g` part of the constants vanishes. -/
theorem i2_consts_A {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) {w : ℤ} (hw : w ≤ -1) :
    -polZero A (w + 1) - (intA A).eval 1 + w * polZero (intA A) w = 0 := by
  rw [polZero_Ag_succ hA0 hA1 hw, eval_intA, polZero_intA A hw, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun j _ => i2_term (A.coeff (j + 1 + 1)) j hw)

/-- The constants of `MsAB_rp_ibp` for `w ≤ -1`. -/
theorem i2_consts {A : Polynomial ℝ} (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) (cg cz : ℝ) {w : ℤ}
    (hw : w ≤ -1) :
    polInf (Polynomial.C cg) (w + 1) - polZero A (w + 1) - cg - (intA A + Polynomial.C cz).eval 1
      - w * polInf (Polynomial.C (-cg) * Polynomial.X ^ 1) w + w * polZero (intA A + Polynomial.C cz) w
      = -(if w = -1 then cg else 0) := by
  have hA := i2_consts_A hA0 hA1 hw
  have e2 : (Polynomial.C cg : Polynomial ℝ) = Polynomial.C cg * Polynomial.X ^ 0 := by
    rw [pow_zero, mul_one]
  have e3 : (Polynomial.C cz : Polynomial ℝ) = Polynomial.C cz * Polynomial.X ^ 0 := by
    rw [pow_zero, mul_one]
  rw [polZero_add, Polynomial.eval_add, Polynomial.eval_C]
  rw [e2, e3, polInf_CX, polInf_CX, polZero_CX]
  have hz : ¬ (w - ((0 : ℕ) : ℤ) = 0) := by omega
  rw [if_neg hz]
  have e4 : ((w - ((0 : ℕ) : ℤ) : ℤ) : ℝ) = (w : ℝ) := by first | (push_cast; ring) | (push_cast; done) | simp
  rw [e4]
  have hwr : (w : ℝ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
  have hcz : (w : ℝ) * (cz / (w : ℝ)) = cz := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  by_cases h1 : w = -1
  · have c1 : ((0 : ℕ) : ℤ) + (w + 1) = 0 := by omega
    have c2 : ((1 : ℕ) : ℤ) + w = 0 := by omega
    rw [if_pos c1, if_pos c2, if_pos h1]
    linear_combination hA + hcz
  · have c1 : ¬ (((0 : ℕ) : ℤ) + (w + 1) = 0) := by omega
    have c2 : ¬ (((1 : ℕ) : ℤ) + w = 0) := by omega
    rw [if_neg c1, if_neg c2, if_neg h1]
    have e5 : ((((0 : ℕ) : ℤ) + (w + 1) : ℤ) : ℝ) = (w : ℝ) + 1 := by first | (push_cast; ring) | (push_cast; done) | simp
    have e6 : ((((1 : ℕ) : ℤ) + w : ℤ) : ℝ) = (w : ℝ) + 1 := by first | (push_cast; ring) | (push_cast; done) | simp
    rw [e5, e6]
    have hw1 : (w : ℝ) + 1 ≠ 0 := by
      intro h
      apply h1
      exact_mod_cast (show (w : ℝ) = -1 by linarith)
    have hcg : cg / ((w : ℝ) + 1) - (w : ℝ) * (-cg / ((w : ℝ) + 1)) - cg = 0 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    linear_combination hA + hcz + hcg

/-- **(I2).**  `w M*(rp g, w) = M*(g, w+1) - [w = -1] cg` for every integer `w ≤ -1`. -/
theorem Mstar_rp_mul {g : ℝ → ℝ} {Ag : Polynomial ℝ} {cg : ℝ} (hg : IsPP g Ag (Polynomial.C cg))
    (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) {w : ℤ} (hw : w ≤ -1) :
    (w : ℝ) * Mstar (rp g) w = Mstar g (w + 1) - (if w = -1 then cg else 0) := by
  have hr := isPP_rp_C hg hA0 hA1
  rw [hr.Mstar_eq, hg.Mstar_eq]
  have h1 := MsAB_rp_ibp hg hA0 hA1 (show w ≤ 0 by omega)
  have h2 := i2_consts hA0 hA1 cg (czero g Ag (Polynomial.C cg)) hw
  linear_combination h1 + h2

/-- **(I2)** at `w = 1 - k`:  `M*(rp g, 1-k) = M*(g, 2-k)/(1-k) + [k = 2] cg`. -/
theorem Mstar_rp_eq {g : ℝ → ℝ} {Ag : Polynomial ℝ} {cg : ℝ} (hg : IsPP g Ag (Polynomial.C cg))
    (hA0 : Ag.coeff 0 = 0) (hA1 : Ag.coeff 1 = 0) {k : ℕ} (hk : 2 ≤ k) :
    Mstar (rp g) (1 - k) = Mstar g (2 - k) / (1 - (k : ℝ)) + (if k = 2 then cg else 0) := by
  have h := Mstar_rp_mul hg hA0 hA1 (w := 1 - k) (by omega)
  have e1 : (1 - (k : ℤ) + 1) = 2 - k := by ring
  have e2 : (((1 - (k : ℤ)) : ℤ) : ℝ) = 1 - (k : ℝ) := by first | (push_cast; ring) | (push_cast; done) | simp
  have e3 : (1 - (k : ℤ) = -1) ↔ k = 2 := by omega
  have hc : (if (1 - (k : ℤ)) = -1 then cg else 0) = (if k = 2 then cg else 0) := by
    by_cases h2 : k = 2
    · rw [if_pos (e3.mpr h2), if_pos h2]
    · rw [if_neg (fun h' => h2 (e3.mp h')), if_neg h2]
  rw [e1, e2, hc] at h
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (1 : ℝ) - k ≠ 0 := (show (1 : ℝ) - k < 0 by linarith).ne
  have hc2 : (if k = 2 then cg else 0) * (2 - (k : ℝ)) = 0 := by
    by_cases h2 : k = 2
    · subst h2
      norm_num
    · rw [if_neg h2, zero_mul]
  have key : (Mstar (rp g) (1 - k) - (if k = 2 then cg else 0)) * (1 - (k : ℝ)) = Mstar g (2 - k) := by
    linear_combination h - hc2
  have h3 := (eq_div_iff hk').mpr key
  linear_combination h3

end Tower.C6
