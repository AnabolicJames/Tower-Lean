import Mathlib
import Tower.C6.RIoneJump

/-!
# Wave C6-L132: soft-first words

For a soft letter `X` and hard letters `g`, `h`, the word `RI₃(X, g, h)` is the Mellin value `M*(X · G, 1)` with
`G = rp(g · rp h)` (`RI3_eq_Mstar`).  The pair `G` is uniform (`isPPc_G`), with expansion at `0`
`a_g a_h/((k_h-1)(k_g+k_h-2)) y^{-(k_g+k_h-2)} + a_g c_h/(k_g-1) y^{-(k_g-1)} + RI₂(g, h)` (`AG_eq`, `RI2_eq_czero_gh`), so the
single-soft theorem gives (**`soft_first_tendsto`**)
`RI₃(X_s, g_s, h_s) - [a_g a_h/((k_h-1)(k_g+k_h-2)) M*(X_s, 3-k_g-k_h) + a_g c_h/(k_g-1) M*(X_s, 2-k_g) + RI₂(g_s,h_s) M*(X_s, 1)] → 0`.
With the shuffle `RI₁(X) RI₂(f,h) = RI₃(X,f,h) + RI₃(f,X,h) + RI₃(f,h,X)` (L109) every single-soft word of `f_L` reduces to
soft-first words; no `T₁` integrals are needed.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem RI1_eq_Mstar {f : ℝ → ℝ} {A B : Polynomial ℝ} (hf : IsPP f A B) (hA0 : A.coeff 0 = 0) (hA1 : A.coeff 1 = 0) :
    RI1 f = Mstar f 1 := by
  rw [RI1_eq hf hA0 hA1, hf.Mstar_eq, MsAB_one_eq_czero hA0 hA1]

theorem RI3_eq_RI1 (f g h : ℝ → ℝ) : RI3 f g h = RI1 (fun y => f y * rp (fun z => g z * rp h z) y) := rfl

theorem RI2_eq_RI1 (g h : ℝ → ℝ) : RI2 g h = RI1 (fun y => g y * rp h y) := rfl

/-- The constant term `c_h = czero h` of a letter with a single power at `0`. -/
noncomputable def czH (h : ℝ → ℝ) (ah bh : ℝ) (kh : ℕ) : ℝ :=
  czero h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh)

/-- The expansion of `g · rp h` at `0`. -/
noncomputable def Agh (ag ah cz : ℝ) (kg kh : ℕ) : Polynomial ℝ :=
  Polynomial.C ag * Polynomial.X ^ kg * (Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1) + Polynomial.C cz)

/-- The expansion of `g · rp h` at `∞`. -/
noncomputable def Bgh (bg bh : ℝ) : Polynomial ℝ := Polynomial.C bg * (Polynomial.C (-bh) * Polynomial.X ^ 1)

theorem Agh_coeff_zero_one (ag ah cz : ℝ) {kg : ℕ} (hkg : 2 ≤ kg) (kh : ℕ) :
    (Agh ag ah cz kg kh).coeff 0 = 0 ∧ (Agh ag ah cz kg kh).coeff 1 = 0 :=
  coeff_mul_zero_one (coeff_CX_pow_lt ag (by omega)) (coeff_CX_pow_lt ag (by omega))

/-- `g · rp h` has pure-power expansions, and its constant term is `RI₂(g, h)`. -/
theorem isPP_gh {g h : ℝ → ℝ} {ag bg ah bh : ℝ} {kg kh : ℕ} (hkh : 2 ≤ kh)
    (hg : IsPP g (Polynomial.C ag * Polynomial.X ^ kg) (Polynomial.C bg))
    (hh : IsPP h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh)) :
    IsPP (fun y => g y * rp h y) (Agh ag ah (czH h ah bh kh) kg kh) (Bgh bg bh) := by
  have hr := hh.isPP_rp (coeff_CX_pow_lt ah (by omega)) (coeff_CX_pow_lt ah (by omega))
  rw [intA_CXpow ah hkh, neg_intB_C] at hr
  exact hg.mul hr

theorem RI2_eq_czero_gh {g h : ℝ → ℝ} {ag bg ah bh : ℝ} {kg kh : ℕ} (hkg : 2 ≤ kg) (hkh : 2 ≤ kh)
    (hg : IsPP g (Polynomial.C ag * Polynomial.X ^ kg) (Polynomial.C bg))
    (hh : IsPP h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh)) :
    RI2 g h = czero (fun y => g y * rp h y) (Agh ag ah (czH h ah bh kh) kg kh) (Bgh bg bh) := by
  obtain ⟨c0, c1⟩ := Agh_coeff_zero_one ag ah (czH h ah bh kh) hkg kh
  rw [RI2_eq_RI1]
  exact RI1_eq (isPP_gh hkh hg hh) c0 c1

/-! ### Polynomial bookkeeping -/

theorem AG_eq (ag ah cz : ℝ) {kg kh : ℕ} (hkg : 2 ≤ kg) (hkh : 2 ≤ kh) :
    intA (Agh ag ah cz kg kh)
      = Polynomial.C (ag * (ah / ((kh : ℝ) - 1)) / (((kg + (kh - 1) : ℕ) : ℝ) - 1)) * Polynomial.X ^ (kg + (kh - 1) - 1)
        + Polynomial.C (ag * cz / ((kg : ℝ) - 1)) * Polynomial.X ^ (kg - 1) := by
  have e : Agh ag ah cz kg kh = Polynomial.C (ag * (ah / ((kh : ℝ) - 1))) * Polynomial.X ^ (kg + (kh - 1))
      + Polynomial.C (ag * cz) * Polynomial.X ^ kg := by
    unfold Agh
    rw [Polynomial.C_mul, Polynomial.C_mul, pow_add]
    ring
  rw [e, intA_add, intA_CXpow (ag * (ah / ((kh : ℝ) - 1))) (m := kg + (kh - 1)) (by omega),
    intA_CXpow (ag * cz) (m := kg) hkg]

theorem BG_eq (bg bh : ℝ) : -intB (Bgh bg bh) = Polynomial.C (-(bg * -bh / 2)) * Polynomial.X ^ 2 := by
  unfold Bgh
  rw [← mul_assoc, ← Polynomial.C_mul, intB_CX1, ← neg_mul, ← Polynomial.C_neg]

theorem sum_coeff_three (a b c : ℝ) {m n N : ℕ} (hmN : m ≤ N) (hnN : n ≤ N) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n
      + Polynomial.C c).coeff j * F j = a * F m + b * F n + c * F 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range]
  simp [show m < N + 1 by omega, show n < N + 1 by omega]

theorem sum_abs_ite_le (v : ℝ) (p N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |(if j = p then v else 0)| ≤ |v| := by
  have e : ∀ j : ℕ, |(if j = p then v else 0)| = if j = p then |v| else 0 := fun j => by split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> simp

theorem sum_abs_coeff_one_le (a : ℝ) (m N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |(Polynomial.C a * Polynomial.X ^ m).coeff j| ≤ |a| := by
  simp only [Polynomial.coeff_C_mul_X_pow]
  exact sum_abs_ite_le a m N

theorem sum_abs_coeff_three_le (a b c : ℝ) (m n N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |(Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n
      + Polynomial.C c).coeff j| ≤ |a| + |b| + |c| := by
  have h1 := sum_abs_coeff_one_le a m N
  have h2 := sum_abs_coeff_one_le b n N
  have h3 : ∑ j ∈ Finset.range (N + 1), |(Polynomial.C c).coeff j| ≤ |c| := by
    have e : (Polynomial.C c : Polynomial ℝ) = Polynomial.C c * Polynomial.X ^ 0 := by rw [pow_zero, mul_one]
    rw [e]
    exact sum_abs_coeff_one_le c 0 N
  have hle : ∀ j ∈ Finset.range (N + 1), |(Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n
      + Polynomial.C c).coeff j| ≤ |(Polynomial.C a * Polynomial.X ^ m).coeff j|
        + |(Polynomial.C b * Polynomial.X ^ n).coeff j| + |(Polynomial.C c).coeff j| := by
    intro j _
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

theorem natDegree_three_le (a b c : ℝ) {m n N : ℕ} (hmN : m ≤ N) (hnN : n ≤ N) :
    (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n + Polynomial.C c).natDegree ≤ N := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact (Polynomial.natDegree_C_mul_X_pow_le a m).trans hmN
  · exact (Polynomial.natDegree_C_mul_X_pow_le b n).trans hnN
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le _

theorem abs_div_le_of_one_le {x d : ℝ} (hd : 1 ≤ d) : |x / d| ≤ |x| := by
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < d)]
  exact div_le_self (abs_nonneg x) hd

/-! ### The soft-first theorem -/

theorem soft_first_tendsto {X g h : ℝ → ℝ → ℝ} {AX : ℝ → Polynomial ℝ} {ag bg ah bh : ℝ → ℝ}
    {l : Filter ℝ} [l.IsCountablyGenerated] {k kg kh : ℕ} {CX c K κ Ca : ℝ}
    (hkg : 2 ≤ kg) (hkh : 2 ≤ kh) (hc : 0 < c) (hCX : 0 ≤ CX) (hK : 0 ≤ K) (hκ : 0 < κ) (hCa : 0 ≤ Ca)
    (hX : ∀ᶠ s in l, IsPP (X s) (AX s) 0)
    (hAX : ∀ᶠ s in l, (AX s).coeff 0 = 0 ∧ (AX s).coeff 1 = 0)
    (hX0 : ∀ᶠ s in l, ∀ y, 0 < y → y ≤ 1 → |X s y| ≤ CX * y⁻¹ ^ k)
    (hX1 : ∀ᶠ s in l, ∀ y, 1 ≤ y → |X s y| ≤ CX * Real.exp (-(c * y)))
    (hXlim : ∀ y, 0 < y → Tendsto (fun s => X s y) l (𝓝 0))
    (hg : ∀ᶠ s in l, IsPPc (g s) (Polynomial.C (ag s) * Polynomial.X ^ kg) (Polynomial.C (bg s)) K κ)
    (hh : ∀ᶠ s in l, IsPPc (h s) (Polynomial.C (ah s) * Polynomial.X ^ kh) (Polynomial.C (bh s)) K κ)
    (hb : ∀ᶠ s in l, |ag s| ≤ Ca ∧ |ah s| ≤ Ca ∧ |bg s| ≤ Ca ∧ |bh s| ≤ Ca
      ∧ |czH (h s) (ah s) (bh s) kh| ≤ Ca ∧ |RI2 (g s) (h s)| ≤ Ca) :
    Tendsto (fun s => RI3 (X s) (g s) (h s)
      - (ag s * (ah s / ((kh : ℝ) - 1)) / (((kg + (kh - 1) : ℕ) : ℝ) - 1)
            * Mstar (X s) (1 - ((kg + (kh - 1) - 1 : ℕ) : ℤ))
          + ag s * czH (h s) (ah s) (bh s) kh / ((kg : ℝ) - 1) * Mstar (X s) (1 - ((kg - 1 : ℕ) : ℤ))
          + RI2 (g s) (h s) * Mstar (X s) (1 - ((0 : ℕ) : ℤ)))) l (𝓝 0) := by
  have hKF : 0 ≤ KFp K κ Ca (kg + kh) := KFp_nonneg hK hκ hCa _
  have hm : 0 < min κ κ / 2 := by rw [min_self]; linarith
  have hK' : 0 ≤ KFp K κ Ca (kg + kh) + KFp K κ Ca (kg + kh) / (min κ κ / 2) :=
    add_nonneg hKF (div_nonneg hKF hm.le)
  have hkh1 : (1 : ℝ) ≤ (kh : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kh : ℝ) := by exact_mod_cast hkh
    linarith
  have hkg1 : (1 : ℝ) ≤ (kg : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kg : ℝ) := by exact_mod_cast hkg
    linarith
  have hkgh1 : (1 : ℝ) ≤ (((kg + (kh - 1) : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ((kg + (kh - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ kg + (kh - 1))
    linarith
  -- the uniform pair `G`
  have hP : ∀ᶠ s in l, IsPPc (fun y => rp (fun z => g s z * rp (h s) z) y)
      (intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s)))
      (-intB (Bgh (bg s) (bh s)))
      (KFp K κ Ca (kg + kh) + KFp K κ Ca (kg + kh) / (min κ κ / 2)) (min κ κ / 2) := by
    filter_upwards [hg, hh, hb] with s hgs hhs hbs
    have hG := isPPc_G hkg hkh hgs hhs hCa hbs.1 hbs.2.1 hbs.2.2.1 hbs.2.2.2.1 hbs.2.2.2.2.1
    rw [RI2_eq_czero_gh hkg hkh hgs.isPP hhs.isPP]
    exact hG
  have hNA : ∀ᶠ s in l, (intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh)
      + Polynomial.C (RI2 (g s) (h s))).natDegree ≤ kg + kh := by
    refine Eventually.of_forall (fun s => ?_)
    rw [AG_eq _ _ _ hkg hkh]
    exact natDegree_three_le _ _ _ (by omega) (by omega)
  have hNB : ∀ᶠ s in l, (-intB (Bgh (bg s) (bh s))).natDegree ≤ kg + kh := by
    refine Eventually.of_forall (fun s => ?_)
    rw [BG_eq]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega)
  have hSA : ∀ᶠ s in l, ∑ j ∈ Finset.range (kg + kh + 1),
      |(intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s))).coeff j|
        ≤ Ca * Ca + Ca * Ca + Ca := by
    filter_upwards [hb] with s hbs
    rw [AG_eq _ _ _ hkg hkh]
    refine (sum_abs_coeff_three_le _ _ _ _ _ _).trans ?_
    have h1 : |ag s * (ah s / ((kh : ℝ) - 1)) / (((kg + (kh - 1) : ℕ) : ℝ) - 1)| ≤ Ca * Ca := by
      refine (abs_div_le_of_one_le hkgh1).trans ?_
      rw [abs_mul]
      exact mul_le_mul hbs.1 ((abs_div_le_of_one_le hkh1).trans hbs.2.1) (abs_nonneg _) hCa
    have h2 : |ag s * czH (h s) (ah s) (bh s) kh / ((kg : ℝ) - 1)| ≤ Ca * Ca := by
      refine (abs_div_le_of_one_le hkg1).trans ?_
      rw [abs_mul]
      exact mul_le_mul hbs.1 hbs.2.2.2.2.1 (abs_nonneg _) hCa
    linarith [hbs.2.2.2.2.2]
  have hSB : ∀ᶠ s in l, ∑ j ∈ Finset.range (kg + kh + 1), |(-intB (Bgh (bg s) (bh s))).coeff j| ≤ Ca * Ca := by
    filter_upwards [hb] with s hbs
    rw [BG_eq]
    refine (sum_abs_coeff_one_le _ _ _).trans ?_
    rw [abs_neg, abs_div, abs_mul, abs_neg, abs_two]
    have h := mul_le_mul hbs.2.2.1 hbs.2.2.2.1 (abs_nonneg _) hCa
    have h0 : 0 ≤ |bg s| * |bh s| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hS := single_soft_tendsto (P := fun s y => rp (fun z => g s z * rp (h s) z) y)
    (AP := fun s => intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s)))
    (BP := fun s => -intB (Bgh (bg s) (bh s))) (N := kg + kh)
    (CA := Ca * Ca + Ca * Ca + Ca) (CB := Ca * Ca) hc hm hK' hCX
    (add_nonneg (add_nonneg (mul_nonneg hCa hCa) (mul_nonneg hCa hCa)) hCa) (mul_nonneg hCa hCa)
    hX hX0 hX1 hXlim hP hNA hNB hSA hSB 1
  refine hS.congr' ?_
  filter_upwards [hX, hAX, hg, hh] with s hXs hAXs hgs hhs
  have hGpp : IsPP (fun y => rp (fun z => g s z * rp (h s) z) y)
      (intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s)))
      (-intB (Bgh (bg s) (bh s))) := by
    have hF := isPP_gh hkh hgs.isPP hhs.isPP
    obtain ⟨c0, c1⟩ := Agh_coeff_zero_one (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) hkg kh
    have hr := hF.isPP_rp c0 c1
    rw [← RI2_eq_czero_gh hkg hkh hgs.isPP hhs.isPP] at hr
    exact hr
  have hXG := hXs.mul hGpp
  obtain ⟨e0, e1⟩ := coeff_mul_zero_one (P := intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh)
    + Polynomial.C (RI2 (g s) (h s))) hAXs.1 hAXs.2
  have hR : RI3 (X s) (g s) (h s) = Mstar (fun y => X s y * rp (fun z => g s z * rp (h s) z) y) 1 := by
    rw [RI3_eq_RI1]
    exact RI1_eq_Mstar hXG e0 e1
  have hsum : ∑ j ∈ Finset.range (kg + kh + 1),
      (intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s))).coeff j
        * Mstar (X s) (1 - (j : ℤ))
      = ag s * (ah s / ((kh : ℝ) - 1)) / (((kg + (kh - 1) : ℕ) : ℝ) - 1)
            * Mstar (X s) (1 - ((kg + (kh - 1) - 1 : ℕ) : ℤ))
          + ag s * czH (h s) (ah s) (bh s) kh / ((kg : ℝ) - 1) * Mstar (X s) (1 - ((kg - 1 : ℕ) : ℤ))
          + RI2 (g s) (h s) * Mstar (X s) (1 - ((0 : ℕ) : ℤ)) := by
    rw [AG_eq _ _ _ hkg hkh]
    exact sum_coeff_three _ _ _ (by omega) (by omega) (fun j => Mstar (X s) (1 - (j : ℤ)))
  show Mstar (fun y => X s y * rp (fun z => g s z * rp (h s) z) y) 1
      - ∑ j ∈ Finset.range (kg + kh + 1),
        (intA (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh) + Polynomial.C (RI2 (g s) (h s))).coeff j
          * Mstar (X s) (1 - (j : ℤ)) = _
  beta_reduce
  rw [hsum, hR]

end Tower.C6
