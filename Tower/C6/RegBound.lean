import Mathlib
import Tower.C6.RegIBP

/-!
# The Gram rung, step 7 (part 1): quantitative pure-power bounds

`PPB f A B E κ N`: `f` has the pure-power expansions `A(1/y)` at `0` and `B(y)` at `∞` with both remainders bounded by
`E e^{-κ/y}`, `E e^{-κy}`, the degrees at most `N` and every coefficient at most `E` in absolute value.  The size `E` is
multiplicative for products (`PPB.mul`, constant `cmul`) and the regularised primitive is bounded (`PPB.isPPB_rp`, constant `crp`),
so the regularised word is a bounded trilinear form: `|RI₃(a, b, c)| ≤ C E_a E_b E_c` (`RI3_bound`).  This is what makes a word
along differentiable curves of letters differentiable.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- Pure-power expansions with size `E`, rate `κ` and degree bound `N`. -/
def PPB (f : ℝ → ℝ) (A B : Polynomial ℝ) (E κ : ℝ) (N : ℕ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ 0 ≤ E ∧ 0 < κ ∧
    (∀ y : ℝ, 0 < y → y ≤ 1 → |f y - A.eval y⁻¹| ≤ E * Real.exp (-(κ / y))) ∧
    (∀ y : ℝ, 1 ≤ y → |f y - B.eval y| ≤ E * Real.exp (-(κ * y))) ∧
    A.natDegree ≤ N ∧ B.natDegree ≤ N ∧ (∀ j, |A.coeff j| ≤ E) ∧ (∀ j, |B.coeff j| ≤ E)

theorem PPB.isPP {f : ℝ → ℝ} {A B : Polynomial ℝ} {E κ : ℝ} {N : ℕ} (h : PPB f A B E κ N) : IsPP f A B := by
  obtain ⟨hc, hE, hκ, h0, hinf, -⟩ := h
  exact ⟨hc, E, κ, hE, hκ, h0, hinf⟩

theorem poly_eval_le {P : Polynomial ℝ} {N : ℕ} {E u : ℝ} (hd : P.natDegree ≤ N) (hc : ∀ j, |P.coeff j| ≤ E)
    (hu : 1 ≤ u) : |P.eval u| ≤ ((N : ℝ) + 1) * E * u ^ N := by
  have hu0 : 0 ≤ u := by linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans (hc 0)
  rw [Polynomial.eval_eq_sum_range' (p := P) (n := N + 1) (by omega) u]
  have h1 : ∀ i ∈ Finset.range (N + 1), |P.coeff i * u ^ i| ≤ E * u ^ N := by
    intro i hi
    have hi' : i ≤ N := by
      have := Finset.mem_range.mp hi
      omega
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 i)]
    exact mul_le_mul (hc i) (pow_le_pow_right₀ hu hi') (pow_nonneg hu0 i) hE
  calc |∑ i ∈ Finset.range (N + 1), P.coeff i * u ^ i|
      ≤ ∑ i ∈ Finset.range (N + 1), |P.coeff i * u ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (N + 1), E * u ^ N := Finset.sum_le_sum h1
    _ = ((N : ℝ) + 1) * E * u ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem intB_coeff_succ (B : Polynomial ℝ) (k : ℕ) : (intB B).coeff (k + 1) = B.coeff k / ((k : ℝ) + 1) := by
  rw [intB, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ B.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro j _ hj
      exact if_neg (fun h => hj (by omega))
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k), zero_div]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    exact if_neg (by omega)

theorem intA_coeff_succ (A : Polynomial ℝ) (k : ℕ) :
    (intA A).coeff (k + 1) = A.coeff (k + 1 + 1) / ((k : ℝ) + 1) := by
  rw [intA, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ A.natDegree
  · rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro j _ hj
      exact if_neg (fun h => hj (by omega))
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k + 1 + 1), zero_div]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    exact if_neg (by omega)

theorem coeff_mul_le {P Q : Polynomial ℝ} {N N' : ℕ} {E E' : ℝ} (hd : P.natDegree ≤ N) (hd' : Q.natDegree ≤ N')
    (hc : ∀ j, |P.coeff j| ≤ E) (hc' : ∀ j, |Q.coeff j| ≤ E') (k : ℕ) :
    |(P * Q).coeff k| ≤ ((N : ℝ) + N' + 1) * (E * E') := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (hc 0)
  have hE' : 0 ≤ E' := (abs_nonneg _).trans (hc' 0)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN0' : (0 : ℝ) ≤ N' := Nat.cast_nonneg N'
  by_cases hk : k ≤ N + N'
  · rw [Polynomial.coeff_mul]
    have h1 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff x.1 * Q.coeff x.2| ≤ E * E' := fun x _ => by
      rw [abs_mul]
      exact mul_le_mul (hc _) (hc' _) (abs_nonneg _) hE
    have hkR : (k : ℝ) + 1 ≤ (N : ℝ) + N' + 1 := by
      have h2 : (k : ℝ) ≤ ((N + N' : ℕ) : ℝ) := Nat.cast_le.mpr hk
      push_cast at h2
      linarith
    calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff x.1 * Q.coeff x.2|
        ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |P.coeff x.1 * Q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal k, E * E' := Finset.sum_le_sum h1
      _ = ((k : ℝ) + 1) * (E * E') := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ((N : ℝ) + N' + 1) * (E * E') := mul_le_mul_of_nonneg_right hkR (mul_nonneg hE hE')
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd hd')) (by omega)), abs_zero]
    exact mul_nonneg (by linarith) (mul_nonneg hE hE')

/-! ### Products -/

/-- The constant of `PPB.mul`. -/
noncomputable def cmul (κ κ' : ℝ) (N N' : ℕ) : ℝ :=
  ((N : ℝ) + N' + 3) * ((2 / min κ κ') ^ (N + N') * ((N + N').factorial : ℝ)) + ((N : ℝ) + N' + 1)

theorem PPB.mul {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} {E E' κ κ' : ℝ} {N N' : ℕ} (hf : PPB f A B E κ N)
    (hg : PPB g A' B' E' κ' N') :
    PPB (fun y => f y * g y) (A * A') (B * B') (cmul κ κ' N N' * E * E') (min κ κ' / 2) (N + N') := by
  obtain ⟨hcf, hE, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := hf
  obtain ⟨hcg, hE', hκ', h0', hinf', hdA', hdB', hcA', hcB'⟩ := hg
  have hm0 : 0 < min κ κ' := lt_min hκ hκ'
  have hEE : 0 ≤ E * E' := mul_nonneg hE hE'
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN0' : (0 : ℝ) ≤ N' := Nat.cast_nonneg N'
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 / min κ κ') ^ (N + N') * ((N + N').factorial : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (pow_nonneg (div_pos two_pos hm0).le _) (Nat.cast_nonneg _)
  have ecm : cmul κ κ' N N' = ((N : ℝ) + N' + 3) * c + ((N : ℝ) + N' + 1) := by
    rw [hc]
    rfl
  have hq : 0 ≤ ((N : ℝ) + N' + 3) * c := mul_nonneg (by linarith) hc0
  have hcm : (N : ℝ) + N' + 1 ≤ cmul κ κ' N N' := by
    rw [ecm]
    linarith
  have key : ∀ a b P Q u : ℝ, 1 ≤ u → |a - P| ≤ E * Real.exp (-(κ * u)) → |b - Q| ≤ E' * Real.exp (-(κ' * u)) →
      |P| ≤ ((N : ℝ) + 1) * E * u ^ N → |Q| ≤ ((N' : ℝ) + 1) * E' * u ^ N' →
      |a * b - P * Q| ≤ cmul κ κ' N N' * E * E' * Real.exp (-(min κ κ' / 2 * u)) := by
    intro a b P Q u hu ha hb hP hQ
    have hu0 : 0 ≤ u := by linarith
    have hpN : u ^ N ≤ u ^ (N + N') := pow_le_pow_right₀ hu (by omega)
    have hpN' : u ^ N' ≤ u ^ (N + N') := pow_le_pow_right₀ hu (by omega)
    have h1 : (1 : ℝ) ≤ u ^ (N + N') := one_le_pow₀ hu
    have he : Real.exp (-(κ' * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hκ'.le hu0
      linarith)
    have hNE' : 0 ≤ ((N' : ℝ) + 1) * E' := mul_nonneg (by linarith) hE'
    have hNE : 0 ≤ ((N : ℝ) + 1) * E := mul_nonneg (by linarith) hE
    have hbM : |b| ≤ (((N' : ℝ) + 2) * E') * u ^ (N + N') := by
      have t1 := abs_sub_abs_le_abs_sub b Q
      have t2 : E' * Real.exp (-(κ' * u)) ≤ E' * u ^ (N + N') := mul_le_mul_of_nonneg_left (he.trans h1) hE'
      have t3 : ((N' : ℝ) + 1) * E' * u ^ N' ≤ ((N' : ℝ) + 1) * E' * u ^ (N + N') :=
        mul_le_mul_of_nonneg_left hpN' hNE'
      have t4 : (((N' : ℝ) + 2) * E') * u ^ (N + N')
          = ((N' : ℝ) + 1) * E' * u ^ (N + N') + E' * u ^ (N + N') := by ring
      linarith
    have hPM : |P| ≤ (((N : ℝ) + 1) * E) * u ^ (N + N') := hP.trans (mul_le_mul_of_nonneg_left hpN hNE)
    have k0 := prod_rem_bound (N + N') hu hE hE' (mul_nonneg (by linarith : (0 : ℝ) ≤ (N' : ℝ) + 2) hE') hNE hκ hκ'
      ha hb hbM hPM
    have hX := (Real.exp_pos (-(min κ κ' / 2 * u))).le
    have e1 : (E * (((N' : ℝ) + 2) * E') + (((N : ℝ) + 1) * E) * E') * ((2 / min κ κ') ^ (N + N')
        * ((N + N').factorial : ℝ) * Real.exp (-(min κ κ' / 2 * u)))
        = ((N : ℝ) + N' + 3) * c * (E * E') * Real.exp (-(min κ κ' / 2 * u)) := by
      rw [hc]
      ring
    have e2 : cmul κ κ' N N' * E * E' * Real.exp (-(min κ κ' / 2 * u))
        = ((N : ℝ) + N' + 3) * c * (E * E') * Real.exp (-(min κ κ' / 2 * u))
          + ((N : ℝ) + N' + 1) * (E * E') * Real.exp (-(min κ κ' / 2 * u)) := by
      rw [ecm]
      ring
    have e3 : 0 ≤ ((N : ℝ) + N' + 1) * (E * E') * Real.exp (-(min κ κ' / 2 * u)) :=
      mul_nonneg (mul_nonneg (by linarith) hEE) hX
    rw [e1] at k0
    linarith
  have hle : ((N : ℝ) + N' + 1) * (E * E') ≤ cmul κ κ' N N' * E * E' := by
    have h1 := mul_le_mul_of_nonneg_right hcm hEE
    have e : cmul κ κ' N N' * E * E' = cmul κ κ' N N' * (E * E') := by ring
    rw [e]
    exact h1
  have hC0 : 0 ≤ cmul κ κ' N N' * E * E' := le_trans (mul_nonneg (by linarith) hEE) hle
  refine ⟨hcf.mul hcg, hC0, half_pos hm0, fun y hy hy1 => ?_, fun y hy => ?_,
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdA hdA'),
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdB hdB'),
    fun j => (coeff_mul_le hdA hdA' hcA hcA' j).trans hle, fun j => (coeff_mul_le hdB hdB' hcB hcB' j).trans hle⟩
  · have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy).mpr hy1
    have hdiv : ∀ c : ℝ, c / y = c * y⁻¹ := fun c => div_eq_mul_inv c y
    have ha : |f y - A.eval y⁻¹| ≤ E * Real.exp (-(κ * y⁻¹)) := by
      rw [← hdiv]
      exact h0 y hy hy1
    have hb : |g y - A'.eval y⁻¹| ≤ E' * Real.exp (-(κ' * y⁻¹)) := by
      rw [← hdiv]
      exact h0' y hy hy1
    have h := key (f y) (g y) (A.eval y⁻¹) (A'.eval y⁻¹) y⁻¹ hu ha hb (poly_eval_le hdA hcA hu)
      (poly_eval_le hdA' hcA' hu)
    show |f y * g y - (A * A').eval y⁻¹| ≤ cmul κ κ' N N' * E * E' * Real.exp (-(min κ κ' / 2 / y))
    rw [Polynomial.eval_mul, hdiv]
    exact h
  · have h := key (f y) (g y) (B.eval y) (B'.eval y) y hy (hinf y hy) (hinf' y hy) (poly_eval_le hdB hcB hy)
      (poly_eval_le hdB' hcB' hy)
    show |f y * g y - (B * B').eval y| ≤ cmul κ κ' N N' * E * E' * Real.exp (-(min κ κ' / 2 * y))
    rw [Polynomial.eval_mul]
    exact h

/-! ### The regularised primitive -/

/-- The constant of `PPB.isPPB_rp`. -/
noncomputable def crp (κ : ℝ) (N : ℕ) : ℝ := 2 / κ + 2 * N + 6

theorem PPB.isPPB_rp {f : ℝ → ℝ} {A B : Polynomial ℝ} {E κ : ℝ} {N : ℕ} (hf : PPB f A B E κ N) (hA0 : A.coeff 0 = 0)
    (hA1 : A.coeff 1 = 0) :
    PPB (rp f) (intA A + Polynomial.C (czero f A B)) (-intB B) (crp κ N * E) κ (N + 1) := by
  have hpp := hf.isPP
  obtain ⟨hc, hE, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := hf
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hEk : 0 ≤ E / κ := div_nonneg hE hκ.le
  have hNE : 0 ≤ (N : ℝ) * E := mul_nonneg hN0 hE
  have hbot : ∀ y : ℝ, 0 < y → y ≤ 1 →
      |rp f y - (intA A + Polynomial.C (czero f A B)).eval y⁻¹| ≤ (E + E / κ) * Real.exp (-(κ / y)) := by
    intro y hy0 hy1
    rw [hpp.rp_eq_of_le_one hA0 hA1 hy0 hy1, Polynomial.eval_add, Polynomial.eval_C]
    have e : czero f A B + (intA A).eval y⁻¹ - (∫ t in (0 : ℝ)..y, rzero f A t)
        - ((intA A).eval y⁻¹ + czero f A B) = -(∫ t in (0 : ℝ)..y, rzero f A t) := by ring
    rw [e, abs_neg]
    have hb : ‖∫ t in (0 : ℝ)..y, rzero f A t‖ ≤ E * Real.exp (-(κ / y)) * |y - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
      rw [uIoc_of_le hy0.le] at ht
      have ht0 : 0 < t := ht.1
      have hty : t ≤ y := ht.2
      rw [Real.norm_eq_abs]
      refine (h0 t ht0 (hty.trans hy1)).trans ?_
      have hd : κ / y ≤ κ / t := div_le_div_of_nonneg_left hκ.le ht0 hty
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hd)) hE
    rw [Real.norm_eq_abs] at hb
    have hy' : |y - 0| ≤ 1 := by
      rw [sub_zero, abs_of_pos hy0]
      exact hy1
    have hX := (Real.exp_pos (-(κ / y))).le
    have hKE : 0 ≤ E * Real.exp (-(κ / y)) := mul_nonneg hE hX
    calc |∫ t in (0 : ℝ)..y, rzero f A t| ≤ E * Real.exp (-(κ / y)) * |y - 0| := hb
      _ ≤ E * Real.exp (-(κ / y)) * 1 := mul_le_mul_of_nonneg_left hy' hKE
      _ ≤ (E + E / κ) * Real.exp (-(κ / y)) := by
          have h1 : (E + E / κ) * Real.exp (-(κ / y))
              = E * Real.exp (-(κ / y)) * 1 + E / κ * Real.exp (-(κ / y)) := by ring
          have h2 : 0 ≤ E / κ * Real.exp (-(κ / y)) := mul_nonneg hEk hX
          linarith
  have htop : ∀ y : ℝ, 1 ≤ y → |rp f y - (-intB B).eval y| ≤ (E + E / κ) * Real.exp (-(κ * y)) := by
    intro y hy
    rw [hpp.rp_eq_of_one_le hy, Polynomial.eval_neg]
    have e : (∫ t in Ioi y, rinf f B t) - (intB B).eval y - -(intB B).eval y = ∫ t in Ioi y, rinf f B t := by
      ring
    rw [e]
    have hI : IntegrableOn (fun t => E * Real.exp (-κ * t)) (Ioi y) :=
      Integrable.const_mul (exp_neg_integrableOn_Ioi y hκ) E
    have hb : ‖∫ t in Ioi y, rinf f B t‖ ≤ ∫ t in Ioi y, E * Real.exp (-κ * t) := by
      refine norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
      simp only [Real.norm_eq_abs, neg_mul]
      exact hinf t (hy.trans (le_of_lt ht))
    have hval : ∫ t in Ioi y, E * Real.exp (-κ * t) = E / κ * Real.exp (-(κ * y)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -κ) (by linarith) y, neg_div_neg_eq, neg_mul]
      ring
    rw [Real.norm_eq_abs, hval] at hb
    refine hb.trans ?_
    have hX := (Real.exp_pos (-(κ * y))).le
    have hKE : 0 ≤ E * Real.exp (-(κ * y)) := mul_nonneg hE hX
    have h1 : (E + E / κ) * Real.exp (-(κ * y)) = E * Real.exp (-(κ * y)) + E / κ * Real.exp (-(κ * y)) := by
      ring
    linarith
  have hdIB : (intB B).natDegree ≤ N + 1 := by
    unfold intB
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hdIA : (intA A).natDegree ≤ N + 1 := by
    unfold intA
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hcIB : ∀ j, |(intB B).coeff j| ≤ E := by
    intro j
    cases j with
    | zero =>
      rw [intB_coeff_zero, abs_zero]
      exact hE
    | succ k =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [intB_coeff_succ, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hcB k)
  have hcIA : ∀ j, |(intA A).coeff j| ≤ E := by
    intro j
    cases j with
    | zero =>
      rw [intA_coeff_zero, abs_zero]
      exact hE
    | succ k =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [intA_coeff_succ, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans (hcA (k + 1 + 1))
  have ecr : crp κ N * E = 2 * (E / κ) + 2 * ((N : ℝ) * E) + 6 * E := by
    unfold crp
    ring
  have hcz : |czero f A B| ≤ crp κ N * E := by
    have hIB1 := poly_eval_le hdIB hcIB (le_refl (1 : ℝ))
    have hIA1 := poly_eval_le hdIA hcIA (le_refl (1 : ℝ))
    have ht1 := htop 1 le_rfl
    have hb1 := hbot 1 one_pos le_rfl
    rw [Polynomial.eval_neg] at ht1
    rw [inv_one, Polynomial.eval_add, Polynomial.eval_C] at hb1
    have he1 : Real.exp (-(κ * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (-(κ / 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [div_one]
      linarith)
    have hS : 0 ≤ E + E / κ := by linarith
    have ht1' := ht1.trans (mul_le_of_le_one_right hS he1)
    have hb1' := hb1.trans (mul_le_of_le_one_right hS he2)
    rw [one_pow, mul_one] at hIB1 hIA1
    push_cast at hIB1 hIA1
    obtain ⟨a1, a2⟩ := abs_le.mp ht1'
    obtain ⟨b1, b2⟩ := abs_le.mp hb1'
    obtain ⟨c1, c2⟩ := abs_le.mp hIB1
    obtain ⟨d1, d2⟩ := abs_le.mp hIA1
    rw [ecr, abs_le]
    constructor <;> linarith
  have hcr : E + E / κ ≤ crp κ N * E := by
    rw [ecr]
    linarith
  have hEle : E ≤ crp κ N * E := by linarith
  have hE' : 0 ≤ crp κ N * E := le_trans hE hEle
  refine ⟨fun y hy => (hasDerivAt_rp hc hy).continuousAt.continuousWithinAt, hE', hκ, fun y hy hy1 => ?_,
    fun y hy => ?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · exact (hbot y hy hy1).trans (mul_le_mul_of_nonneg_right hcr (Real.exp_pos _).le)
  · exact (htop y hy).trans (mul_le_mul_of_nonneg_right hcr (Real.exp_pos _).le)
  · rw [Polynomial.natDegree_add_C]
    exact hdIA
  · rw [Polynomial.natDegree_neg]
    exact hdIB
  · rw [Polynomial.coeff_add]
    cases j with
    | zero =>
      rw [intA_coeff_zero, zero_add, Polynomial.coeff_C_zero]
      exact hcz
    | succ k =>
      rw [Polynomial.coeff_C_succ, add_zero]
      exact (hcIA _).trans hEle
  · rw [Polynomial.coeff_neg, abs_neg]
    exact (hcIB j).trans hEle

/-! ### The regularised word is a bounded trilinear form -/

theorem coeff_mul_zero_one {A P : Polynomial ℝ} (h0 : A.coeff 0 = 0) (h1 : A.coeff 1 = 0) :
    (A * P).coeff 0 = 0 ∧ (A * P).coeff 1 = 0 := by
  constructor
  · rw [Polynomial.mul_coeff_zero, h0, zero_mul]
  · rw [Polynomial.mul_coeff_one, h0, h1, zero_mul, zero_mul, add_zero]

theorem RI3_bound (κ : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a b c : ℝ → ℝ) (Aa Ba Ab Bb Ac Bc : Polynomial ℝ) (Ea Eb Ec : ℝ),
      PPB a Aa Ba Ea κ N → Aa.coeff 0 = 0 → Aa.coeff 1 = 0 →
      PPB b Ab Bb Eb κ N → Ab.coeff 0 = 0 → Ab.coeff 1 = 0 →
      PPB c Ac Bc Ec κ N → Ac.coeff 0 = 0 → Ac.coeff 1 = 0 →
      |RI3 a b c| ≤ C * Ea * Eb * Ec := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = crp (min κ (min κ κ / 2) / 2) (N + (N + (N + 1) + 1))
      * cmul κ (min κ κ / 2) N (N + (N + 1) + 1) * crp (min κ κ / 2) (N + (N + 1)) * cmul κ κ N (N + 1)
      * crp κ N := ⟨_, rfl⟩
  refine ⟨|K|, abs_nonneg _, ?_⟩
  intro a b c Aa Ba Ab Bb Ac Bc Ea Eb Ec ha ha0 ha1 hb hb0 hb1 hc hc0 hc1
  have hEa : 0 ≤ Ea := ha.2.1
  have hEb : 0 ≤ Eb := hb.2.1
  have hEc : 0 ≤ Ec := hc.2.1
  have r1 := hc.isPPB_rp hc0 hc1
  have m1 := hb.mul r1
  have r2 := m1.isPPB_rp (coeff_mul_zero_one hb0 hb1).1 (coeff_mul_zero_one hb0 hb1).2
  have m2 := ha.mul r2
  have r3 := m2.isPPB_rp (coeff_mul_zero_one ha0 ha1).1 (coeff_mul_zero_one ha0 ha1).2
  have hval := CTzero_eq r3.isPP.hasCTzero
  obtain ⟨-, -, -, -, -, -, -, hcA3, -⟩ := r3
  have h0 := hcA3 0
  have hRI : RI3 a b c = CTzero (rp (fun y => a y * rp (fun y => b y * rp c y) y)) := rfl
  rw [hRI, hval]
  refine h0.trans ?_
  calc _ = K * (Ea * Eb * Ec) := by
        rw [hK]
        ring
    _ ≤ |K| * (Ea * Eb * Ec) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (mul_nonneg (mul_nonneg hEa hEb) hEc)
    _ = |K| * Ea * Eb * Ec := by ring

end Tower.C6
