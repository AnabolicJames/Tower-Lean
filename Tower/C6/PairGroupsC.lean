import Mathlib
import Tower.C6.PairGroupsB

/-!
# Wave C6-L147: the pair groups `(D3, D3) + lE₄` and `(D3, D4) + lO₃`

Soft data of `D₃ = lO₃(1 - 3s)` (`D3s_data`), `czH(lE₄) = 0` (L144).

* `(D3, D3) + lE₄`: `RI₃(X, X, f) = RI₃(f, X, X) + RI₁(X) RI₂(X, f)` (two shuffles and `RI₁(f) = 0`, `G33_eq`).  Per hard letter
  (`G33_piece`): `RI₃(f, X, X)` by `comp_soft_tendsto` + `pm_D3D3`, `RI₂(X, f)` by `single_soft_tendsto` (`czH = 0`) and
  `M*(D₃, -2)` by `tendsto_Mstar_lO_soft`.  **`tendsto_G33`**.
* `(D3, D4) + lO₃`: `RI₃(X, f, Y) = RI₁(X) RI₂(f, Y) - RI₃(f, X, Y) - RI₃(f, Y, X)` (`G34_eq`); pieces `piece_fXY`
  (`pm_D3D4`), `piece_fYX` (`pm_D4D3`), `piece_fY` (`M*(D₄, -1)` from `tendsto_Mstar_lE_soft` and `Mstar_lE_four_zero_neg`).
  **`tendsto_G34`**.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem czH_lE4_zero {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) : czH (lE 4 v) (aE4 v) bE4 4 = 0 := by
  rw [czH_lE4 hv0 hv1, RI1_lE4_zero_pt, Fbt_two_zero, sub_self]

/-- The constant of the polynomial bound of `hT₃`. -/
noncomputable def P3c : ℝ := ((3 + 1).factorial : ℝ) / (2 * π) ^ (3 + 1) * W2 (3 + 1)

theorem P3c_nonneg : 0 ≤ P3c := by
  unfold P3c
  have := W2_nonneg (3 + 1)
  positivity

theorem lO3_bot (x : ℝ) {y : ℝ} (hy0 : 0 < y) : |lO 3 x y| ≤ 2 * (P3c + lcA 3) * y⁻¹ ^ (3 + 1) := by
  have h1 := abs_lO_le_hT 3 x hy0
  have h3 := hT_one_le_poly 3 (by norm_num) hy0
  have h3' : hT 3 1 y ≤ P3c * y⁻¹ ^ (3 + 1) := by unfold P3c; exact h3
  have hU : 0 ≤ y⁻¹ ^ (3 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
  have hL := mul_nonneg (lcA_nonneg 3) hU
  nlinarith

theorem lO3_top (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lO 3 x y| ≤ 2 * (P3c + lcA 3) * Real.exp (-(π * y)) := by
  have h := abs_lO3_top_exp x hy
  have hE := (Real.exp_pos (-(π * y))).le
  have h2 : 2 * lcA 3 * Real.exp (-(π * y)) ≤ 2 * (P3c + lcA 3) * Real.exp (-(π * y)) :=
    mul_le_mul_of_nonneg_right (by linarith [P3c_nonneg]) hE
  linarith

theorem lO3_top' (x : ℝ) {y : ℝ} (hy : 1 ≤ y) : |lO 3 x y| ≤ 2 * (P3c + lcA 3) := by
  have h := lO3_top x hy
  have he : Real.exp (-(π * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have h0 : 0 ≤ 2 * (P3c + lcA 3) := by have := P3c_nonneg; have := lcA_nonneg 3; positivity
  have h2 : 2 * (P3c + lcA 3) * Real.exp (-(π * y)) ≤ 2 * (P3c + lcA 3) := mul_le_of_le_one_right h0 he
  linarith

theorem D3s_data :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (lO 3 (1 - 3 * s)) (Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3) 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), (Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3).coeff 0 = 0
        ∧ (Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3).coeff 1 = 0)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 0 < y → y ≤ 1 → |lO 3 (1 - 3 * s) y| ≤ 2 * (P3c + lcA 3) * y⁻¹ ^ (3 + 1))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y → |lO 3 (1 - 3 * s) y| ≤ 2 * (P3c + lcA 3))
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, 1 ≤ y →
        |lO 3 (1 - 3 * s) y| ≤ 2 * (P3c + lcA 3) * Real.exp (-(π * y)))
    ∧ (∀ y, 0 < y → Tendsto (fun s => lO 3 (1 - 3 * s) y) (𝓝[>] 0) (𝓝 0)) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 6) := Ioo_mem_nhdsGT (by norm_num)
  refine ⟨?_, Eventually.of_forall (fun s => ⟨?_, ?_⟩), Eventually.of_forall (fun s y hy0 _ => lO3_bot _ hy0),
    Eventually.of_forall (fun s y hy => lO3_top' _ hy), Eventually.of_forall (fun s y hy => lO3_top _ hy),
    fun y hy => tendsto_comp_three (tendsto_lO3_pt hy)⟩
  · filter_upwards [hev] with s hs
    have h := D3_pp (ε := 3 * s) (by linarith [hs.1]) (by linarith [hs.2])
    rwa [Polynomial.C_0] at h
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num
  · rw [Polynomial.coeff_C_mul_X_pow]
    norm_num

/-- A soft-first two-letter word as a regularised Mellin transform. -/
theorem RI2_eq_Mstar' {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) :
    RI2 f g = Mstar (fun y => f y * rp g y) 1 := by
  obtain ⟨A, B, hPP, c0, c1⟩ := hf.mul hg.hasPP_rp
  exact RI1_eq_Mstar hPP c0 c1

/-- A hard-first two-letter word with a soft second letter. -/
theorem RI2_eq_Mstar_swap {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) :
    RI2 f g = Mstar (fun y => rp g y * f y) 1 := by
  rw [RI2_eq_Mstar' hf hg]
  congr 1
  funext y
  ring

theorem tendsto_RI1D3 : Tendsto (fun s : ℝ => (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))
    (𝓝[>] 0) (𝓝 ((1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))) :=
  ((by fun_prop : Continuous fun s : ℝ => (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))).tendsto 0).mono_left
    nhdsWithin_le_nhds

/-! ### The group `(D3, D3) + lE₄` -/

/-- The words `(D3, D3, lE₄@a)`, `a ∈ {t, 2t}`. -/
noncomputable def G33 (t : ℝ) : ℝ :=
  147456 * RI3 (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 t) + 184320 * RI3 (lO 3 (3 * t)) (lO 3 (3 * t)) (lE 4 (2 * t))

/-- The explicit leading part of one hard letter. -/
noncomputable def L33 (a s : ℝ) : ℝ :=
  a / (1 - ((4 : ℕ) : ℝ)) * PMlead 1 (-1) 1 (-1) (aO3 (1 - 3 * s)) (aO3 (1 - 3 * s)) ((3 * s - 1 / 2) / 12) (3 * s) 3 4 1 3
    + (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
      * (a / (((4 : ℕ) : ℝ) - 1)
        * ((-1) ^ ((3 - 1) / 2) * (((2 + 3 - 1).factorial : ℝ) / (2 * π) ^ (2 + 3 - 1 + 1) * zr (2 + 3 - 1 + 1))
          * (3 * s) ^ (-((2 + 1 : ℕ) : ℤ))))

/-- The explicit leading function. -/
noncomputable def E33 (s : ℝ) : ℝ := 147456 * L33 (aE4 (1 / 3 - s)) s + 184320 * L33 (aE4 (2 * (1 / 3 - s))) s

theorem G33_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    G33 t = 147456 * (RI3 (lE 4 t) (lO 3 (3 * t)) (lO 3 (3 * t)) + RI1 (lO 3 (3 * t)) * RI2 (lO 3 (3 * t)) (lE 4 t))
      + 184320 * (RI3 (lE 4 (2 * t)) (lO 3 (3 * t)) (lO 3 (3 * t))
        + RI1 (lO 3 (3 * t)) * RI2 (lO 3 (3 * t)) (lE 4 (2 * t))) := by
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have h1 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have h2 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have z1 := RI1_lE4_zero (x := t) ht0 (by linarith)
  have z2 := RI1_lE4_zero (x := 2 * t) (by linarith) (by linarith)
  have s1a := RI3_shuffle hX hX h1
  have s2a := RI3_shuffle h1 hX hX
  have s1b := RI3_shuffle hX hX h2
  have s2b := RI3_shuffle h2 hX hX
  rw [z1] at s2a
  rw [z2] at s2b
  unfold G33
  linear_combination 147456 * s2a - 147456 * s1a + 184320 * s2b - 184320 * s1b

set_option maxHeartbeats 1000000 in
/-- **One hard letter of the `(D3, D3)` group.** -/
theorem G33_piece {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => (RI3 (lE 4 (u s)) (lO 3 (1 - 3 * s)) (lO 3 (1 - 3 * s))
        + RI1 (lO 3 (1 - 3 * s)) * RI2 (lO 3 (1 - 3 * s)) (lE 4 (u s))) - L33 (aE4 (u s)) s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨Fh, Fh0, -, Fhc⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hu hu1 hu0
  have hK4 : 0 ≤ KLet 4 (1 / 6) := Fh0.2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hD, hDc, hD0, hD1', hD1, hDlim⟩ := D3s_data
  have hKD : 0 ≤ 2 * (P3c + lcA 3) := by have := P3c_nonneg; have := lcA_nonneg 3; positivity
  -- the composite
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => lO 3 (1 - 3 * s)) (Y := fun s => lO 3 (1 - 3 * s))
    (AX := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3) (BX := fun _ => 0)
    (AY := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3)
    hpi hKD hKD hD hDc hD hDc hD0 hD1' hD0 hD1 hDlim
  have hKF : 0 ≤ 2 * (P3c + lcA 3) * (2 * (P3c + lcA 3) + 2 * (P3c + lcA 3) / π) :=
    mul_nonneg hKD (add_nonneg hKD (div_nonneg hKD hpi.le))
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (lE 4 (u s)) (Polynomial.C (aE4 (u s)) * Polynomial.X ^ 4)
      (Polynomial.C bE4) (KLet 4 (1 / 6)) (π * (1 / 6) / 2) := Fh
  obtain ⟨Ca, hCa⟩ : ∃ C : ℝ, C = |aE4 u0| + 1 + |bE4| := ⟨_, rfl⟩
  have hCa0 : 0 ≤ Ca := by rw [hCa]; positivity
  have hab : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE4 (u s)| ≤ Ca ∧ |bE4| ≤ Ca := by
    filter_upwards [ev_abs_le_of_tendsto Fhc] with s h
    have h' : |aE4 (u s)| ≤ |aE4 u0| + 1 := h
    have := abs_nonneg (aE4 u0)
    have := abs_nonneg bE4
    constructor
    · rw [hCa]; linarith
    · rw [hCa]; linarith
  have hcomp := comp_soft_tendsto (F := fun s y => lO 3 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y)
    (P := fun s => lE 4 (u s)) (a := fun s => aE4 (u s)) (b := fun _ => bE4) (k := 4)
    (by norm_num) hpi hKF hK4 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  -- the pair Mellin
  have hpm := tendsto_comp_three pm_D3D3
  have hb1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE4 (u s) / (1 - ((4 : ℕ) : ℝ))| ≤ Ca := by
    filter_upwards [hab] with s h
    rw [abs_div, show |(1 : ℝ) - ((4 : ℕ) : ℝ)| = 3 by norm_num]
    have := abs_nonneg (aE4 (u s))
    linarith [h.1]
  have hc2 := ev_bdd_mul_tendsto_zero hb1 hpm
  -- the single-soft word RI₂(X, f)
  have hKp : 0 ≤ KLet 4 (1 / 6) + KLet 4 (1 / 6) / (π * (1 / 6) / 2) := add_nonneg hK4 (div_nonneg hK4 hκ.le)
  have hPr : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => rp (lE 4 (u s)) y)
      (Polynomial.C (aE4 (u s) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
        + Polynomial.C (czH (lE 4 (u s)) (aE4 (u s)) bE4 4))
      (Polynomial.C (-bE4) * Polynomial.X ^ 1) (KLet 4 (1 / 6) + KLet 4 (1 / 6) / (π * (1 / 6) / 2))
      (π * (1 / 6) / 2) := by
    filter_upwards [Fh] with s hs
    exact isPPc_rp_letter (k := 4) (by norm_num) hs
  obtain ⟨CA2, hCA2⟩ : ∃ C : ℝ, C = |aE4 u0| + 1 := ⟨_, rfl⟩
  have hCA20 : 0 ≤ CA2 := by rw [hCA2]; positivity
  have hSA : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∑ j ∈ Finset.range (3 + 1),
      |(Polynomial.C (aE4 (u s) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
        + Polynomial.C (czH (lE 4 (u s)) (aE4 (u s)) bE4 4)).coeff j| ≤ CA2 := by
    filter_upwards [ev_abs_le_of_tendsto Fhc, hu1] with s h hus
    refine (sum_abs_coeff_two_le _ _ _ _).trans ?_
    rw [czH_lE4_zero (by linarith [hus.1]) (by linarith [hus.2]), abs_zero, add_zero, abs_div,
      show |((4 : ℕ) : ℝ) - 1| = 3 by norm_num, hCA2]
    have h' : |aE4 (u s)| ≤ |aE4 u0| + 1 := h
    have := abs_nonneg (aE4 (u s))
    linarith
  have hS := single_soft_tendsto (X := fun s => lO 3 (1 - 3 * s)) (P := fun s y => rp (lE 4 (u s)) y)
    (AX := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3)
    (AP := fun s => Polynomial.C (aE4 (u s) / (((4 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (4 - 1)
        + Polynomial.C (czH (lE 4 (u s)) (aE4 (u s)) bE4 4))
    (BP := fun _ => Polynomial.C (-bE4) * Polynomial.X ^ 1)
    (N := 3) (k := 3 + 1) (CX := 2 * (P3c + lcA 3)) (c := π)
    (K := KLet 4 (1 / 6) + KLet 4 (1 / 6) / (π * (1 / 6) / 2)) (κ := π * (1 / 6) / 2)
    (CA := CA2) (CB := |bE4|) hpi hκ hKp hKD hCA20 (abs_nonneg _) hD hD0 hD1 hDlim hPr
    (Eventually.of_forall (fun s => (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)) (by rw [Polynomial.natDegree_C]; norm_num))))
    (Eventually.of_forall (fun s => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)))
    hSA (Eventually.of_forall (fun s => (sum_abs_coeff_one_le _ _ _).trans (abs_neg _).le)) 1
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, R = |(1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| + 1 :=
    ⟨_, rfl⟩
  have hRb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| ≤ R0 := by
    filter_upwards [ev_abs_le_of_tendsto tendsto_RI1D3] with s h
    rw [hR0]
    exact h
  have hc3 := ev_bdd_mul_tendsto_zero hRb hS
  -- the soft Mellin transform
  have hM := tendsto_comp_three (tendsto_Mstar_lO_soft (l := 3) (by norm_num) (by decide) (r := 2) (by norm_num))
  have hRa : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
      * (aE4 (u s) / (((4 : ℕ) : ℝ) - 1))| ≤ R0 * Ca := by
    filter_upwards [hRb, hab] with s h1 h2
    rw [abs_mul, abs_div, show |((4 : ℕ) : ℝ) - 1| = 3 by norm_num]
    have h3 : |aE4 (u s)| / 3 ≤ Ca := by have := abs_nonneg (aE4 (u s)); linarith [h2.1]
    exact mul_le_mul h1 h3 (by positivity) (le_trans (abs_nonneg _) h1)
  have hc4 := ev_bdd_mul_tendsto_zero hRa hM
  have hsum := ((hcomp.add hc2).add hc3).add hc4
  rw [show (0 : ℝ) + 0 + 0 + 0 = 0 by norm_num] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hu1] with s hs hus
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) hx0 hx1
  have hf := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := u s) (by linarith [hus.1])
    (by linarith [hus.2])
  have e4 := RI3_hard_first hf hX hX
  have e5 := RI1_lO (k := 3) (by norm_num) (by decide) hx0 hx1
  have e6 := RI2_eq_Mstar' hX hf
  have e3 := czH_lE4_zero (v := u s) (by linarith [hus.1]) (by linarith [hus.2])
  have e1 : Mstar (fun y => lO 3 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (2 - ((4 : ℕ) : ℤ))
      = Mstar (fun y => lO 3 (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (1 - ((3 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have e2 : Mstar (lO 3 (1 - 3 * s)) (1 - ((4 - 1 : ℕ) : ℤ)) = Mstar (lO 3 (1 - 3 * s)) (-((2 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have hsc := sum_coeff_two (aE4 (u s) / (((4 : ℕ) : ℝ) - 1)) (czH (lE 4 (u s)) (aE4 (u s)) bE4 4)
    (m := 4 - 1) (N := 3) (by norm_num) (fun j => Mstar (lO 3 (1 - 3 * s)) (1 - (j : ℤ)))
  show _ = (RI3 (lE 4 (u s)) (lO 3 (1 - 3 * s)) (lO 3 (1 - 3 * s))
        + RI1 (lO 3 (1 - 3 * s)) * RI2 (lO 3 (1 - 3 * s)) (lE 4 (u s))) - L33 (aE4 (u s)) s
  rw [hsc]
  beta_reduce
  unfold L33
  linear_combination (-1 : ℝ) * e4
    - (RI1 (lO 3 (1 - 3 * s))) * e6
    - Mstar (fun y => lO 3 (1 - 3 * s) y * rp (lE 4 (u s)) y) 1 * e5
    - (aE4 (u s) / (1 - ((4 : ℕ) : ℝ))) * e1
    - ((1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)) * (aE4 (u s) / (((4 : ℕ) : ℝ) - 1))) * e2
    - ((1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
        * Mstar (lO 3 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ))) * e3

/-- **The `(D3, D3) + lE₄` group at the cusp.** -/
theorem tendsto_G33 : Tendsto (fun s => G33 (1 / 3 - s) - E33 s) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := ht.const_mul 2
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hp1 := G33_piece ht ht1 ⟨by norm_num, by norm_num⟩
  have hp2 := G33_piece h2t h2t1 ⟨by norm_num, by norm_num⟩
  have h := (hp1.const_mul 147456).add (hp2.const_mul 184320)
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  show _ = G33 (1 / 3 - s) - E33 s
  rw [G33_eq (by linarith [hs.2]) (by linarith [hs.1]), show 3 * (1 / 3 - s) = 1 - 3 * s by ring]
  unfold E33
  ring

/-! ### The group `(D3, D4) + lO₃` -/

theorem Mstar_D4f {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (w : ℤ) :
    Mstar (D4f x) w = Mstar (lE 4 x) w - Mstar (lE 4 0) w := by
  have h1 : HasPP (lE 4 x) := ⟨_, _, isPP_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1⟩
  have h0 : HasPP (lE 4 0) := ⟨_, _, isPP_lE_four_zero⟩
  have h0' : HasPP (fun y => (-1) * lE 4 0 y) := ⟨_, _, isPP_lE_four_zero.const_mul (-1)⟩
  unfold D4f
  rw [Mstar_add h1 h0' w, Mstar_const_mul h0 (-1) w]
  ring

/-- The pair Mellin `PM(D3, D4, -1)` leading part. -/
noncomputable def PL34 (s : ℝ) : ℝ :=
  PMlead 1 (-1) 1 (-1) (aO3 (1 - 3 * s)) (aE4 (1 - 3 * s) - (-1 / 120)) (-Fbt 2 0) (3 * s) 3 3 2 2

/-- The pair Mellin `PM(D4, D3, -1)` leading part. -/
noncomputable def PL43 (s : ℝ) : ℝ :=
  PMlead 1 (-1) 1 (-1) (aE4 (1 - 3 * s) - (-1 / 120)) (aO3 (1 - 3 * s)) ((3 * s - 1 / 2) / 12) (3 * s) 4 4 1 2

/-- The expansion of `M*(D₄, -1)` at the soft point. -/
noncomputable def LD4 (s : ℝ) : ℝ :=
  -((-1) ^ (4 / 2) * (((1 + 4 - 1).factorial : ℝ) / (2 * π) ^ (1 + 4 - 1 + 1) * zr (1 + 4 - 1 + 1))
      * (3 * s) ^ (-((1 + 1 : ℕ) : ℤ)))
    + -((-1) ^ (4 / 2)) * (((1 + 4 - 1).factorial : ℝ) / (2 * π) ^ (1 + 4 - 1 + 1) * zr (1 + 4 - 1 + 1))
      * (2 * zr (1 + 1))
    - -2 * (((1 + 3).factorial : ℝ) / (2 * π) ^ (1 + 3 + 1) * zr (1 + 1) * zr (1 + 3 + 1))

theorem lO3_fam_data {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    (∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (lO 3 (u s)) (Polynomial.C (aO3 (u s)) * Polynomial.X ^ 3) (Polynomial.C 0)
        (KLet 3 (1 / 6)) (π * (1 / 6) / 2))
    ∧ 0 ≤ KLet 3 (1 / 6)
    ∧ (∀ᶠ s in 𝓝[>] (0 : ℝ), |aO3 (u s)| ≤ |aO3 u0| + 1 ∧ |(0 : ℝ)| ≤ |aO3 u0| + 1) := by
  obtain ⟨Fh, Fh0, -, Fhc⟩ := fam_lO (k := 3) (by norm_num) (by decide) hu hu1 hu0
  refine ⟨Fh, Fh0.2.1, ?_⟩
  filter_upwards [ev_abs_le_of_tendsto Fhc] with s h
  have h' : |aO3 (u s)| ≤ |aO3 u0| + 1 := h
  refine ⟨h', ?_⟩
  rw [abs_zero]
  positivity

/-- **`RI₃(f, D₃, D₄)` for a hard odd letter `f`.** -/
theorem piece_fXY {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => RI3 (lO 3 (u s)) (lO 3 (1 - 3 * s)) (D4f (1 - 3 * s))
      - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * PL34 s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hP, hK3, hab⟩ := lO3_fam_data hu hu1 hu0
  have hCa0 : 0 ≤ |aO3 u0| + 1 := by positivity
  obtain ⟨hX, hXc, hX0, hX1', -, -⟩ := D3s_data
  obtain ⟨hD, hDc, hD0, -, hD1, hDlim⟩ := D4s_data
  have hK3' : 0 ≤ 2 * (P3c + lcA 3) := by have := P3c_nonneg; have := lcA_nonneg 3; positivity
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => lO 3 (1 - 3 * s)) (Y := fun s => D4f (1 - 3 * s))
    (AX := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3) (BX := fun _ => 0)
    (AY := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4)
    hpi hK3' hKD hX hXc hD hDc hX0 hX1' hD0 hD1 hDlim
  have hKF : 0 ≤ 2 * (P3c + lcA 3) * (4 * (P4c + lcA 4) + 4 * (P4c + lcA 4) / π) :=
    mul_nonneg hK3' (add_nonneg hKD (div_nonneg hKD hpi.le))
  have hcomp := comp_soft_tendsto (F := fun s y => lO 3 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y)
    (P := fun s => lO 3 (u s)) (a := fun s => aO3 (u s)) (b := fun _ => 0) (k := 3)
    (by norm_num) hpi hKF hK3 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  have hpm := tendsto_comp_three pm_D3D4
  have hb1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aO3 (u s) / (1 - ((3 : ℕ) : ℝ))| ≤ |aO3 u0| + 1 := by
    filter_upwards [hab] with s h
    rw [abs_div, show |(1 : ℝ) - ((3 : ℕ) : ℝ)| = 2 by norm_num]
    have := abs_nonneg (aO3 (u s))
    linarith [h.1]
  have hc2 := ev_bdd_mul_tendsto_zero hb1 hpm
  have hsum := hcomp.add hc2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hu1] with s hs hus
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have e4 := RI3_hard_first (isLetter_lO (k := 3) (by norm_num) (by decide) (x := u s) (by linarith [hus.1])
    (by linarith [hus.2])) (isLetter_lO (k := 3) (by norm_num) (by decide) hx0 hx1) (isLetter_D4f hx0 hx1)
  have e1 : Mstar (fun y => lO 3 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (2 - ((3 : ℕ) : ℤ))
      = Mstar (fun y => lO 3 (1 - 3 * s) y * rp (D4f (1 - 3 * s)) y) (1 - ((2 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  show _ = RI3 (lO 3 (u s)) (lO 3 (1 - 3 * s)) (D4f (1 - 3 * s)) - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * PL34 s
  unfold PL34
  linear_combination (-1 : ℝ) * e4 - (aO3 (u s) / (1 - ((3 : ℕ) : ℝ))) * e1

/-- **`RI₃(f, D₄, D₃)` for a hard odd letter `f`.** -/
theorem piece_fYX {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => RI3 (lO 3 (u s)) (D4f (1 - 3 * s)) (lO 3 (1 - 3 * s))
      - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * PL43 s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hP, hK3, hab⟩ := lO3_fam_data hu hu1 hu0
  have hCa0 : 0 ≤ |aO3 u0| + 1 := by positivity
  obtain ⟨hX, hXc, hX0, -, hX1, hXlim⟩ := D3s_data
  obtain ⟨hD, hDc, hD0, hD1', -, -⟩ := D4s_data
  have hK3' : 0 ≤ 2 * (P3c + lcA 3) := by have := P3c_nonneg; have := lcA_nonneg 3; positivity
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  obtain ⟨hF, hA01, h0, h1, hlim⟩ := comp_data (X := fun s => D4f (1 - 3 * s)) (Y := fun s => lO 3 (1 - 3 * s))
    (AX := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4) (BX := fun _ => 0)
    (AY := fun s => Polynomial.C (1 * aO3 (1 - 3 * s)) * Polynomial.X ^ 3)
    hpi hKD hK3' hD hDc hX hXc hD0 hD1' hX0 hX1 hXlim
  have hKF : 0 ≤ 4 * (P4c + lcA 4) * (2 * (P3c + lcA 3) + 2 * (P3c + lcA 3) / π) :=
    mul_nonneg hKD (add_nonneg hK3' (div_nonneg hK3' hpi.le))
  have hcomp := comp_soft_tendsto (F := fun s y => D4f (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y)
    (P := fun s => lO 3 (u s)) (a := fun s => aO3 (u s)) (b := fun _ => 0) (k := 3)
    (by norm_num) hpi hKF hK3 hκ hCa0 hF hA01 h0 h1 hlim hP hab
  have hpm := tendsto_comp_three pm_D4D3
  have hb1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aO3 (u s) / (1 - ((3 : ℕ) : ℝ))| ≤ |aO3 u0| + 1 := by
    filter_upwards [hab] with s h
    rw [abs_div, show |(1 : ℝ) - ((3 : ℕ) : ℝ)| = 2 by norm_num]
    have := abs_nonneg (aO3 (u s))
    linarith [h.1]
  have hc2 := ev_bdd_mul_tendsto_zero hb1 hpm
  have hsum := hcomp.add hc2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hu1] with s hs hus
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have e4 := RI3_hard_first (isLetter_lO (k := 3) (by norm_num) (by decide) (x := u s) (by linarith [hus.1])
    (by linarith [hus.2])) (isLetter_D4f hx0 hx1) (isLetter_lO (k := 3) (by norm_num) (by decide) hx0 hx1)
  have e1 : Mstar (fun y => D4f (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (2 - ((3 : ℕ) : ℤ))
      = Mstar (fun y => D4f (1 - 3 * s) y * rp (lO 3 (1 - 3 * s)) y) (1 - ((2 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  show _ = RI3 (lO 3 (u s)) (D4f (1 - 3 * s)) (lO 3 (1 - 3 * s)) - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * PL43 s
  unfold PL43
  linear_combination (-1 : ℝ) * e4 - (aO3 (u s) / (1 - ((3 : ℕ) : ℝ))) * e1

set_option maxHeartbeats 1000000 in
/-- **`RI₂(f, D₄)` for a hard odd letter `f`.** -/
theorem piece_fY {u : ℝ → ℝ} {u0 : ℝ} (hu : Tendsto u (𝓝[>] 0) (𝓝 u0))
    (hu1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), u s ∈ Icc (1 / 6 : ℝ) (5 / 6)) (hu0 : u0 ∈ Icc (1 / 6 : ℝ) (5 / 6)) :
    Tendsto (fun s => RI2 (lO 3 (u s)) (D4f (1 - 3 * s)) - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * LD4 s)
      (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  obtain ⟨hP, hK3, hab⟩ := lO3_fam_data hu hu1 hu0
  have hCa0 : 0 ≤ |aO3 u0| + 1 := by positivity
  obtain ⟨hD, hDc, hD0, -, hD1, hDlim⟩ := D4s_data
  have hKD : 0 ≤ 4 * (P4c + lcA 4) := by have := P4c_nonneg; have := lcA_nonneg 4; positivity
  have hD' : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPP (D4f (1 - 3 * s))
      (Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4) (Polynomial.C 0) := by
    filter_upwards [hD] with s h
    rwa [← Polynomial.C_0] at h
  have hcomp := comp_soft_tendsto (F := fun s => D4f (1 - 3 * s)) (P := fun s => lO 3 (u s))
    (AF := fun s => Polynomial.C (1 * (aE4 (1 - 3 * s) - (-1 / 120))) * Polynomial.X ^ 4)
    (a := fun s => aO3 (u s)) (b := fun _ => 0) (k := 3)
    (by norm_num) hpi hKD hK3 hκ hCa0 hD' hDc hD0 hD1 hDlim hP hab
  have hsoft := (tendsto_comp_three (tendsto_Mstar_lE_soft (l := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (r := 1)
    le_rfl)).sub_const (-((-1) ^ (4 / 2)) * (((1 + 4 - 1).factorial : ℝ) / (2 * π) ^ (1 + 4 - 1 + 1)
      * zr (1 + 4 - 1 + 1)) * (2 * zr (1 + 1)))
  rw [sub_self] at hsoft
  have hb1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aO3 (u s) / (1 - ((3 : ℕ) : ℝ))| ≤ |aO3 u0| + 1 := by
    filter_upwards [hab] with s h
    rw [abs_div, show |(1 : ℝ) - ((3 : ℕ) : ℝ)| = 2 by norm_num]
    have := abs_nonneg (aO3 (u s))
    linarith [h.1]
  have hc2 := ev_bdd_mul_tendsto_zero hb1 hsoft
  have hsum := hcomp.add hc2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hu1] with s hs hus
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have e6 := RI2_eq_Mstar_swap (isLetter_lO (k := 3) (by norm_num) (by decide) (x := u s) (by linarith [hus.1])
    (by linarith [hus.2])) (isLetter_D4f hx0 hx1)
  have e7 := Mstar_D4f hx0 hx1 (2 - ((3 : ℕ) : ℤ))
  have e8 : Mstar (lE 4 (1 - 3 * s)) (2 - ((3 : ℕ) : ℤ)) = Mstar (lE 4 (1 - 3 * s)) (-((1 : ℕ) : ℤ)) :=
    congrArg _ (by norm_num)
  have e9 : Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) = -2 * (((1 + 3).factorial : ℝ) / (2 * π) ^ (1 + 3 + 1)
      * zr (1 + 1) * zr (1 + 3 + 1)) := by
    rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num]
    exact Mstar_lE_four_zero_neg le_rfl
  show _ = RI2 (lO 3 (u s)) (D4f (1 - 3 * s)) - aO3 (u s) / (1 - ((3 : ℕ) : ℝ)) * LD4 s
  unfold LD4
  linear_combination (-1 : ℝ) * e6 - (aO3 (u s) / (1 - ((3 : ℕ) : ℝ))) * e7
    - (aO3 (u s) / (1 - ((3 : ℕ) : ℝ))) * e8 + (aO3 (u s) / (1 - ((3 : ℕ) : ℝ))) * e9

/-- The five words with the soft pair `(D3, D4)` and a hard `lO₃`. -/
noncomputable def G34 (t : ℝ) : ℝ :=
  -36864 * RI3 (lO 3 (3 * t)) (lO 3 t) (D4f (3 * t)) - 49152 * RI3 (lO 3 t) (lO 3 (3 * t)) (D4f (3 * t))
  + 24576 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (D4f (3 * t)) - 73728 * RI3 (lO 3 t) (D4f (3 * t)) (lO 3 (3 * t))
  - 73728 * RI3 (lO 3 (2 * t)) (D4f (3 * t)) (lO 3 (3 * t))

/-- The explicit leading function. -/
noncomputable def E34 (s : ℝ) : ℝ :=
  -36864 * ((1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
      * (aO3 (1 / 3 - s) / (1 - ((3 : ℕ) : ℝ)) * LD4 s))
    - 12288 * (aO3 (1 / 3 - s) / (1 - ((3 : ℕ) : ℝ)) * PL34 s)
    + 24576 * (aO3 (2 * (1 / 3 - s)) / (1 - ((3 : ℕ) : ℝ)) * PL34 s)
    - 36864 * (aO3 (1 / 3 - s) / (1 - ((3 : ℕ) : ℝ)) * PL43 s)
    - 73728 * (aO3 (2 * (1 / 3 - s)) / (1 - ((3 : ℕ) : ℝ)) * PL43 s)

theorem G34_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    G34 t = -36864 * (RI1 (lO 3 (3 * t)) * RI2 (lO 3 t) (D4f (3 * t)))
      - 12288 * RI3 (lO 3 t) (lO 3 (3 * t)) (D4f (3 * t)) + 24576 * RI3 (lO 3 (2 * t)) (lO 3 (3 * t)) (D4f (3 * t))
      - 36864 * RI3 (lO 3 t) (D4f (3 * t)) (lO 3 (3 * t)) - 73728 * RI3 (lO 3 (2 * t)) (D4f (3 * t)) (lO 3 (3 * t)) := by
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have hf := isLetter_lO (k := 3) (by norm_num) (by decide) (x := t) ht0 (by linarith)
  have hY := isLetter_D4f (x := 3 * t) (by linarith) (by linarith)
  have s1 := RI3_shuffle hX hf hY
  unfold G34
  linear_combination 36864 * s1

/-- **The `(D3, D4) + lO₃` group at the cusp.** -/
theorem tendsto_G34 : Tendsto (fun s => G34 (1 / 3 - s) - E34 s) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := ht.const_mul 2
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have q1 := piece_fY ht ht1 ht0
  have q2 := piece_fXY ht ht1 ht0
  have q3 := piece_fXY h2t h2t1 h2t0
  have q4 := piece_fYX ht ht1 ht0
  have q5 := piece_fYX h2t h2t1 h2t0
  obtain ⟨R0, hR0⟩ : ∃ R : ℝ, R = |(1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| + 1 :=
    ⟨_, rfl⟩
  have hRb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))| ≤ R0 := by
    filter_upwards [ev_abs_le_of_tendsto tendsto_RI1D3] with s h
    rw [hR0]
    exact h
  have q1' := ev_bdd_mul_tendsto_zero hRb q1
  have h := ((((q1'.const_mul (-36864)).add (q2.const_mul (-12288))).add (q3.const_mul 24576)).add
    (q4.const_mul (-36864))).add (q5.const_mul (-73728))
  rw [show (-36864 : ℝ) * 0 + -12288 * 0 + 24576 * 0 + -36864 * 0 + -73728 * 0 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  have e5 := RI1_lO (k := 3) (by norm_num) (by decide) hx0 hx1
  show _ = G34 (1 / 3 - s) - E34 s
  rw [G34_eq (by linarith [hs.2]) (by linarith [hs.1]), show 3 * (1 / 3 - s) = 1 - 3 * s by ring]
  unfold E34
  linear_combination (36864 * RI2 (lO 3 (1 / 3 - s)) (D4f (1 - 3 * s))) * e5

end Tower.C6
