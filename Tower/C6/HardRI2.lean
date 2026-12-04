import Mathlib
import Tower.C6.SoftFirst

/-!
# Wave C6-L133: continuity of hard two-letter words

For families of letters `g_s`, `h_s` with uniform pure-power constants (`IsPPc`) converging pointwise, with converging leading
coefficients, the product `g_s · rp h_s` is uniformly `IsPPc` (**`isPPc_gh`**) and **`tendsto_RI2_letters`**:
`RI₂(g_s, h_s) → RI₂(g₀, h₀)` (constant terms through `tendsto_czero`, primitives through `tendsto_rp`).  This is the continuity
of the hard part `R(t)` of the single-soft groups at `t = 1/3`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The product `g · rp h` with explicit uniform constants. -/
theorem isPPc_gh {g h : ℝ → ℝ} {ag bg ah bh K κ Ca : ℝ} {kg kh : ℕ} (hkg : 2 ≤ kg) (hkh : 2 ≤ kh)
    (hg : IsPPc g (Polynomial.C ag * Polynomial.X ^ kg) (Polynomial.C bg) K κ)
    (hh : IsPPc h (Polynomial.C ah * Polynomial.X ^ kh) (Polynomial.C bh) K κ) (hCa : 0 ≤ Ca)
    (hag : |ag| ≤ Ca) (hah : |ah| ≤ Ca) (hbg : |bg| ≤ Ca) (hbh : |bh| ≤ Ca)
    (hcz : |czH h ah bh kh| ≤ Ca) :
    IsPPc (fun y => g y * rp h y) (Agh ag ah (czH h ah bh kh) kg kh) (Bgh bg bh) (KFp K κ Ca (kg + kh))
      (min κ κ / 2) := by
  have hr := isPPc_rp_letter hkh hh
  have hkh1 : (1 : ℝ) ≤ (kh : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (kh : ℝ) := by exact_mod_cast hkh
    linarith
  have hdiv : |ah / ((kh : ℝ) - 1)| ≤ Ca := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (kh : ℝ) - 1)]
    exact (div_le_self (abs_nonneg ah) hkh1).trans hah
  have hC2 : 0 ≤ 2 * Ca := by linarith
  have hA : ∀ y, 0 < y → y ≤ 1 → |(Polynomial.C ag * Polynomial.X ^ kg).eval y⁻¹| ≤ 2 * Ca * y⁻¹ ^ (kg + kh) := by
    intro y hy0 hy1
    have hU : 0 ≤ y⁻¹ ^ (kg + kh) := pow_nonneg (inv_pos.mpr hy0).le _
    refine (abs_eval_CX_inv_le ag (N := kg + kh) (m := kg) (by omega) hy0 hy1).trans ?_
    nlinarith
  have hA' : ∀ y, 0 < y → y ≤ 1 → |(Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)
      + Polynomial.C (czH h ah bh kh)).eval y⁻¹| ≤ 2 * Ca * y⁻¹ ^ (kg + kh) := by
    intro y hy0 hy1
    have hu : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
    have hU : 1 ≤ y⁻¹ ^ (kg + kh) := one_le_pow₀ hu
    have h1 := abs_eval_CX_inv_le (ah / ((kh : ℝ) - 1)) (N := kg + kh) (m := kh - 1) (by omega) hy0 hy1
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have h2 := abs_add_le ((Polynomial.C (ah / ((kh : ℝ) - 1)) * Polynomial.X ^ (kh - 1)).eval y⁻¹) (czH h ah bh kh)
    have h3 : |ah / ((kh : ℝ) - 1)| * y⁻¹ ^ (kg + kh) ≤ Ca * y⁻¹ ^ (kg + kh) :=
      mul_le_mul_of_nonneg_right hdiv (by linarith)
    nlinarith
  have hB : ∀ y, 1 ≤ y → |(Polynomial.C bg).eval y| ≤ 2 * Ca * y ^ (kg + kh) := by
    intro y hy
    have hY : 1 ≤ y ^ (kg + kh) := one_le_pow₀ hy
    rw [Polynomial.eval_C]
    nlinarith
  have hB' : ∀ y, 1 ≤ y → |(Polynomial.C (-bh) * Polynomial.X ^ 1).eval y| ≤ 2 * Ca * y ^ (kg + kh) := by
    intro y hy
    have h1 := abs_eval_CX_le (-bh) (N := kg + kh) (m := 1) (by omega) hy
    have hY : 0 ≤ y ^ (kg + kh) := pow_nonneg (by linarith) _
    rw [abs_neg] at h1
    nlinarith
  have hF := hg.mul hr hC2 hA hA' hB hB'
  unfold KFp
  exact hF

theorem Agh_eq (ag ah cz : ℝ) (kg kh : ℕ) :
    Agh ag ah cz kg kh = Polynomial.C (ag * (ah / ((kh : ℝ) - 1))) * Polynomial.X ^ (kg + (kh - 1))
      + Polynomial.C (ag * cz) * Polynomial.X ^ kg := by
  unfold Agh
  rw [Polynomial.C_mul, Polynomial.C_mul, pow_add]
  ring

theorem Bgh_eq (bg bh : ℝ) : Bgh bg bh = Polynomial.C (bg * -bh) * Polynomial.X ^ 1 := by
  unfold Bgh
  rw [← mul_assoc, ← Polynomial.C_mul]

theorem tendsto_coeff_one {a : ℝ → ℝ} {a0 : ℝ} {l : Filter ℝ} (ha : Tendsto a l (𝓝 a0)) (m j : ℕ) :
    Tendsto (fun s => (Polynomial.C (a s) * Polynomial.X ^ m).coeff j) l
      (𝓝 ((Polynomial.C a0 * Polynomial.X ^ m).coeff j)) := by
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j = m
  · simp only [if_pos hj]
    exact ha
  · simp only [if_neg hj]
    exact tendsto_const_nhds

theorem tendsto_coeff_two {a b : ℝ → ℝ} {a0 b0 : ℝ} {l : Filter ℝ} (ha : Tendsto a l (𝓝 a0))
    (hb : Tendsto b l (𝓝 b0)) (m n j : ℕ) :
    Tendsto (fun s => (Polynomial.C (a s) * Polynomial.X ^ m + Polynomial.C (b s) * Polynomial.X ^ n).coeff j) l
      (𝓝 ((Polynomial.C a0 * Polynomial.X ^ m + Polynomial.C b0 * Polynomial.X ^ n).coeff j)) := by
  simp only [Polynomial.coeff_add]
  exact (tendsto_coeff_one ha m j).add (tendsto_coeff_one hb n j)

theorem natDegree_two_le (a b : ℝ) {m n N : ℕ} (hmN : m ≤ N) (hnN : n ≤ N) :
    (Polynomial.C a * Polynomial.X ^ m + Polynomial.C b * Polynomial.X ^ n).natDegree ≤ N :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_X_pow_le a m).trans hmN)
    ((Polynomial.natDegree_C_mul_X_pow_le b n).trans hnN))

theorem tendsto_czH {h : ℝ → ℝ → ℝ} {h0 : ℝ → ℝ} {ah bh : ℝ → ℝ} {ah0 bh0 K κ : ℝ} {kh : ℕ} {l : Filter ℝ}
    [l.IsCountablyGenerated] (hkh : 2 ≤ kh) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hh : ∀ᶠ s in l, IsPPc (h s) (Polynomial.C (ah s) * Polynomial.X ^ kh) (Polynomial.C (bh s)) K κ)
    (hhlim : ∀ y, 0 < y → Tendsto (fun s => h s y) l (𝓝 (h0 y)))
    (hah : Tendsto ah l (𝓝 ah0)) (hbh : Tendsto bh l (𝓝 bh0)) :
    Tendsto (fun s => czH (h s) (ah s) (bh s) kh) l (𝓝 (czH h0 ah0 bh0 kh)) := by
  have hB : ∀ j, Tendsto (fun s => (Polynomial.C (bh s)).coeff j) l (𝓝 ((Polynomial.C bh0).coeff j)) := by
    intro j
    have h := tendsto_coeff_one hbh 0 j
    simpa only [pow_zero, mul_one] using h
  exact tendsto_czero (N := kh) hK hκ hh hhlim (tendsto_coeff_one hah kh) hB
    (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
    (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
    (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
    (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega)⟩))
    ⟨coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega)⟩

/-- **Continuity of hard two-letter words.** -/
theorem tendsto_RI2_letters {g h : ℝ → ℝ → ℝ} {g0 h0 : ℝ → ℝ} {ag bg ah bh : ℝ → ℝ} {ag0 bg0 ah0 bh0 K κ Ca : ℝ}
    {kg kh : ℕ} {l : Filter ℝ} [l.IsCountablyGenerated] (hkg : 2 ≤ kg) (hkh : 2 ≤ kh) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hCa : 0 ≤ Ca)
    (hg : ∀ᶠ s in l, IsPPc (g s) (Polynomial.C (ag s) * Polynomial.X ^ kg) (Polynomial.C (bg s)) K κ)
    (hh : ∀ᶠ s in l, IsPPc (h s) (Polynomial.C (ah s) * Polynomial.X ^ kh) (Polynomial.C (bh s)) K κ)
    (hg0 : IsPPc g0 (Polynomial.C ag0 * Polynomial.X ^ kg) (Polynomial.C bg0) K κ)
    (hh0 : IsPPc h0 (Polynomial.C ah0 * Polynomial.X ^ kh) (Polynomial.C bh0) K κ)
    (hb : ∀ᶠ s in l, |ag s| ≤ Ca ∧ |ah s| ≤ Ca ∧ |bg s| ≤ Ca ∧ |bh s| ≤ Ca ∧ |czH (h s) (ah s) (bh s) kh| ≤ Ca)
    (hglim : ∀ y, 0 < y → Tendsto (fun s => g s y) l (𝓝 (g0 y)))
    (hhlim : ∀ y, 0 < y → Tendsto (fun s => h s y) l (𝓝 (h0 y)))
    (hag : Tendsto ag l (𝓝 ag0)) (hbg : Tendsto bg l (𝓝 bg0)) (hah : Tendsto ah l (𝓝 ah0))
    (hbh : Tendsto bh l (𝓝 bh0)) :
    Tendsto (fun s => RI2 (g s) (h s)) l (𝓝 (RI2 g0 h0)) := by
  have hKF : 0 ≤ KFp K κ Ca (kg + kh) := KFp_nonneg hK hκ hCa _
  have hm : 0 < min κ κ / 2 := by rw [min_self]; linarith
  have hcz := tendsto_czH hkh hK hκ hh hhlim hah hbh
  -- pointwise convergence of the products
  have hB : ∀ j, Tendsto (fun s => (Polynomial.C (bh s)).coeff j) l (𝓝 ((Polynomial.C bh0).coeff j)) := by
    intro j
    have h := tendsto_coeff_one hbh 0 j
    simpa only [pow_zero, mul_one] using h
  have hrp : ∀ y, 0 < y → Tendsto (fun s => rp (h s) y) l (𝓝 (rp h0 y)) := fun y hy =>
    tendsto_rp (N := kh) hK hκ hh hh0 hhlim (tendsto_coeff_one hah kh) hB
      (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
      (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega)⟩))
      ⟨coeff_CX_pow_lt _ (by omega), coeff_CX_pow_lt _ (by omega)⟩ hy
  have hFlim : ∀ y, 0 < y → Tendsto (fun s => g s y * rp (h s) y) l (𝓝 (g0 y * rp h0 y)) :=
    fun y hy => (hglim y hy).mul (hrp y hy)
  have hF : ∀ᶠ s in l, IsPPc (fun y => g s y * rp (h s) y) (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh)
      (Bgh (bg s) (bh s)) (KFp K κ Ca (kg + kh)) (min κ κ / 2) := by
    filter_upwards [hg, hh, hb] with s hgs hhs hbs
    exact isPPc_gh hkg hkh hgs hhs hCa hbs.1 hbs.2.1 hbs.2.2.1 hbs.2.2.2.1 hbs.2.2.2.2
  have hAc : ∀ j, Tendsto (fun s => (Agh (ag s) (ah s) (czH (h s) (ah s) (bh s) kh) kg kh).coeff j) l
      (𝓝 ((Agh ag0 ah0 (czH h0 ah0 bh0 kh) kg kh).coeff j)) := by
    intro j
    simp only [Agh_eq]
    exact tendsto_coeff_two (hag.mul (hah.div_const _)) (hag.mul hcz) _ _ j
  have hBc : ∀ j, Tendsto (fun s => (Bgh (bg s) (bh s)).coeff j) l (𝓝 ((Bgh bg0 bh0).coeff j)) := by
    intro j
    simp only [Bgh_eq]
    exact tendsto_coeff_one (hbg.mul hbh.neg) 1 j
  have h := tendsto_czero (N := kg + kh) hKF hm hF hFlim hAc hBc
    (Eventually.of_forall (fun s => by rw [Agh_eq]; exact natDegree_two_le _ _ (by omega) (by omega)))
    (Eventually.of_forall (fun s => by rw [Bgh_eq]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)))
    (by rw [Agh_eq]; exact natDegree_two_le _ _ (by omega) (by omega))
    (by rw [Bgh_eq]; exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
    (Eventually.of_forall (fun s => Agh_coeff_zero_one _ _ _ hkg kh)) (Agh_coeff_zero_one _ _ _ hkg kh)
  rw [RI2_eq_czero_gh hkg hkh hg0.isPP hh0.isPP]
  refine h.congr' ?_
  filter_upwards [hg, hh] with s hgs hhs
  rw [RI2_eq_czero_gh hkg hkh hgs.isPP hhs.isPP]


theorem ev_abs_le_of_tendsto {f : ℝ → ℝ} {L : ℝ} {l : Filter ℝ} (h : Tendsto f l (𝓝 L)) :
    ∀ᶠ s in l, |f s| ≤ |L| + 1 := by
  filter_upwards [Metric.tendsto_nhds.mp h 1 one_pos] with s hs
  rw [Real.dist_eq] at hs
  have := abs_sub_abs_le_abs_sub (f s) L
  linarith

/-- Continuity of hard two-letter words, with separate constants for the two letters and the bounds derived from the limits. -/
theorem tendsto_RI2_pair {g h : ℝ → ℝ → ℝ} {g0 h0 : ℝ → ℝ} {ag bg ah bh : ℝ → ℝ}
    {ag0 bg0 ah0 bh0 Kg κg Kh κh : ℝ} {kg kh : ℕ} {l : Filter ℝ} [l.IsCountablyGenerated] (hkg : 2 ≤ kg)
    (hkh : 2 ≤ kh)
    (hg : ∀ᶠ s in l, IsPPc (g s) (Polynomial.C (ag s) * Polynomial.X ^ kg) (Polynomial.C (bg s)) Kg κg)
    (hh : ∀ᶠ s in l, IsPPc (h s) (Polynomial.C (ah s) * Polynomial.X ^ kh) (Polynomial.C (bh s)) Kh κh)
    (hg0 : IsPPc g0 (Polynomial.C ag0 * Polynomial.X ^ kg) (Polynomial.C bg0) Kg κg)
    (hh0 : IsPPc h0 (Polynomial.C ah0 * Polynomial.X ^ kh) (Polynomial.C bh0) Kh κh)
    (hglim : ∀ y, 0 < y → Tendsto (fun s => g s y) l (𝓝 (g0 y)))
    (hhlim : ∀ y, 0 < y → Tendsto (fun s => h s y) l (𝓝 (h0 y)))
    (hag : Tendsto ag l (𝓝 ag0)) (hbg : Tendsto bg l (𝓝 bg0)) (hah : Tendsto ah l (𝓝 ah0))
    (hbh : Tendsto bh l (𝓝 bh0)) :
    Tendsto (fun s => RI2 (g s) (h s)) l (𝓝 (RI2 g0 h0)) := by
  have hKg : 0 ≤ Kg := hg0.2.1
  have hKh : 0 ≤ Kh := hh0.2.1
  have hκ : 0 < min κg κh := lt_min hg0.2.2.1 hh0.2.2.1
  have hK : 0 ≤ Kg + Kh := add_nonneg hKg hKh
  have hg' : ∀ᶠ s in l, IsPPc (g s) (Polynomial.C (ag s) * Polynomial.X ^ kg) (Polynomial.C (bg s))
      (Kg + Kh) (min κg κh) :=
    hg.mono (fun s hs => hs.mono (le_add_of_nonneg_right hKh) hκ (min_le_left _ _))
  have hh' : ∀ᶠ s in l, IsPPc (h s) (Polynomial.C (ah s) * Polynomial.X ^ kh) (Polynomial.C (bh s))
      (Kg + Kh) (min κg κh) :=
    hh.mono (fun s hs => hs.mono (le_add_of_nonneg_left hKg) hκ (min_le_right _ _))
  have hg0' := hg0.mono (le_add_of_nonneg_right hKh) hκ (min_le_left _ _)
  have hh0' := hh0.mono (le_add_of_nonneg_left hKg) hκ (min_le_right _ _)
  have hcz := tendsto_czH hkh hK hκ hh' hhlim hah hbh
  have hb : ∀ᶠ s in l, |ag s| ≤ |ag0| + |ah0| + |bg0| + |bh0| + |czH h0 ah0 bh0 kh| + 1
      ∧ |ah s| ≤ |ag0| + |ah0| + |bg0| + |bh0| + |czH h0 ah0 bh0 kh| + 1
      ∧ |bg s| ≤ |ag0| + |ah0| + |bg0| + |bh0| + |czH h0 ah0 bh0 kh| + 1
      ∧ |bh s| ≤ |ag0| + |ah0| + |bg0| + |bh0| + |czH h0 ah0 bh0 kh| + 1
      ∧ |czH (h s) (ah s) (bh s) kh| ≤ |ag0| + |ah0| + |bg0| + |bh0| + |czH h0 ah0 bh0 kh| + 1 := by
    filter_upwards [ev_abs_le_of_tendsto hag, ev_abs_le_of_tendsto hah, ev_abs_le_of_tendsto hbg,
      ev_abs_le_of_tendsto hbh, ev_abs_le_of_tendsto hcz] with s h1 h2 h3 h4 h5
    have a1 := abs_nonneg ag0
    have a2 := abs_nonneg ah0
    have a3 := abs_nonneg bg0
    have a4 := abs_nonneg bh0
    have a5 := abs_nonneg (czH h0 ah0 bh0 kh)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  exact tendsto_RI2_letters hkg hkh hK hκ (by positivity) hg' hh' hg0' hh0' hb hglim hhlim hag hbg hah hbh

end Tower.C6
