import Mathlib
import Tower.C6.GroupD4

/-!
# Wave C6-L136: the (D3, D5) group of `f_L`

The three words of `f_L` with soft letters `D₃ = lO₃(3t)`, `D₅ = lO₅(3t)` and the hard letter `lE₂(t)` have equal coefficients
(shapes (D3,H,D5), (H,D3,D5), (H,D5,D3)), so one shuffle gives the product (**`G35_eq`**)
`G35 = 73728 RI₁(D₃) (RI₁(lE₂) RI₁(D₅) - RI₂(D₅, lE₂))`.  The soft-first word `RI₂(D₅, lE₂) = M*(D₅ · rp lE₂, 1)` is expanded by the
single-soft theorem: `rp lE₂ = a₂ y⁻¹ + RI₁(lE₂) + …`, so `RI₂(D₅, lE₂) - a₂ M*(D₅, 0) - RI₁(lE₂) RI₁(D₅) → 0`, and
`M*(lO₅(1-ε), 0) = C₅ π cot(πε)` (`Mstar_lO_zero`).  Hence (**`tendsto_G35`**) `G35(1/3 - s) - E(s) → 0` with
`E = -73728 RI₁(D₃) a₂ C₅ (3s)⁻¹` explicit; its constant term is `-256 ζ(5)/π⁵`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The three words with the soft pair `(D₃, D₅)`. -/
noncomputable def G35 (t : ℝ) : ℝ :=
  73728 * RI3 (lO 3 (3 * t)) (lE 2 t) (lO 5 (3 * t)) + 73728 * RI3 (lE 2 t) (lO 3 (3 * t)) (lO 5 (3 * t))
  + 73728 * RI3 (lE 2 t) (lO 5 (3 * t)) (lO 3 (3 * t))

/-- The constant of the `w = 0` Mellin transform of `lO₅`. -/
noncomputable def C5 : ℝ := ((5 - 1).factorial : ℝ) / (2 * π) ^ 5 * zr 5

/-- The explicit singular function. -/
noncomputable def E35 (s : ℝ) : ℝ :=
  -73728 * ((1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))
    * (aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)) * (C5 * (3 * s)⁻¹)

theorem G35_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    G35 t = 73728 * (RI1 (lO 3 (3 * t)) * (RI1 (lE 2 t) * RI1 (lO 5 (3 * t)) - RI2 (lO 5 (3 * t)) (lE 2 t))) := by
  have hX := isLetter_lO (k := 3) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have hE := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := t) ht0 (by linarith)
  have hY := isLetter_lO (k := 5) (by norm_num) (by decide) (x := 3 * t) (by linarith) (by linarith)
  have s1 := RI3_shuffle hX hE hY
  have s2 := RI2_shuffle hE hY
  unfold G35
  linear_combination (-73728) * s1 + (-73728 * RI1 (lO 3 (3 * t))) * s2

theorem sum_coeff_two (a c : ℝ) {m N : ℕ} (hmN : m ≤ N) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (N + 1), (Polynomial.C a * Polynomial.X ^ m + Polynomial.C c).coeff j * F j
      = a * F m + c * F 0 := by
  simp only [Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hj
      rw [Polynomial.coeff_C_mul_X_pow, if_neg hj, zero_mul]
    · intro hm
      exact absurd (Finset.mem_range.mpr (by omega)) hm
  · rw [Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_zero]
    · intro j _ hj
      rw [Polynomial.coeff_C_ne_zero hj, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr (by omega)) h0

theorem sum_abs_coeff_two_le (a c : ℝ) (m N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), |(Polynomial.C a * Polynomial.X ^ m + Polynomial.C c).coeff j| ≤ |a| + |c| := by
  have hle : ∀ j ∈ Finset.range (N + 1), |(Polynomial.C a * Polynomial.X ^ m + Polynomial.C c).coeff j|
      ≤ |(Polynomial.C a * Polynomial.X ^ m).coeff j| + |(Polynomial.C c).coeff j| := by
    intro j _
    rw [Polynomial.coeff_add]
    exact abs_add_le _ _
  have h1 := sum_abs_coeff_one_le a m N
  have h2 : ∑ j ∈ Finset.range (N + 1), |(Polynomial.C c).coeff j| ≤ |c| := by
    have e : (Polynomial.C c : Polynomial ℝ) = Polynomial.C c * Polynomial.X ^ 0 := by rw [pow_zero, mul_one]
    rw [e]
    exact sum_abs_coeff_one_le c 0 N
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_add_distrib]
  linarith

theorem cot_pi_one_sub (ε : ℝ) : Real.cot (π * (1 - ε)) = -Real.cot (π * ε) := by
  rw [show π * (1 - ε) = π - π * ε by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, neg_div]

/-- **The (D3, D5) group at the cusp**: `G35(1/3 - s) - E35(s) → 0`. -/
theorem tendsto_G35 : Tendsto (fun s => G35 (1 / 3 - s) - E35 s) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  obtain ⟨Fe, Fe0, Felim, Fec⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) ht ht1 ht0
  have hK2 : 0 ≤ KLet 2 (1 / 6) := Fe0.2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  -- the constant of lE₂ converges, so it is bounded
  have hcz := tendsto_czH (h := fun s => lE 2 (1 / 3 - s)) (by norm_num) hK2 hκ Fe Felim Fec tendsto_const_nhds
  -- the uniform primitive rp lE₂
  have hP : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => rp (lE 2 (1 / 3 - s)) y)
      (Polynomial.C (aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (2 - 1)
        + Polynomial.C (czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2))
      (Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) * Polynomial.X ^ 1)
      (KLet 2 (1 / 6) + KLet 2 (1 / 6) / (π * (1 / 6) / 2)) (π * (1 / 6) / 2) := by
    filter_upwards [Fe] with s hs
    exact isPPc_rp_letter (k := 2) (by norm_num) hs
  set P5 : ℝ := ((5 + 1).factorial : ℝ) / (2 * π) ^ (5 + 1) * W2 (5 + 1) with hP5
  have hP50 : 0 ≤ P5 := by rw [hP5]; have := W2_nonneg (5 + 1); positivity
  have hT0 : 0 ≤ hT 5 1 (1 / 2) := hT_nonneg 5 one_pos _
  set CA : ℝ := |aE2 (1 / 3)| + 1 + (|czH (lE 2 (1 / 3)) (aE2 (1 / 3)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2| + 1)
    with hCA
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  have hS := single_soft_tendsto (X := fun s => lO 5 (1 - 3 * s)) (P := fun s y => rp (lE 2 (1 / 3 - s)) y)
    (AX := fun s => Polynomial.C ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 (1 - 3 * s) / ((5 : ℕ) : ℝ)))
      * Polynomial.X ^ 5)
    (AP := fun s => Polynomial.C (aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (2 - 1)
        + Polynomial.C (czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2))
    (BP := fun _ => Polynomial.C (-((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ))) * Polynomial.X ^ 1)
    (N := 2) (k := 5 + 1) (CX := 2 * (P5 + hT 5 1 (1 / 2))) (c := π)
    (K := KLet 2 (1 / 6) + KLet 2 (1 / 6) / (π * (1 / 6) / 2)) (κ := π * (1 / 6) / 2)
    (CA := CA) (CB := |(bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)|)
    hpi hκ (add_nonneg hK2 (div_nonneg hK2 hκ.le)) (mul_nonneg zero_le_two (add_nonneg hP50 hT0)) hCA0
    (abs_nonneg _)
    (by
      filter_upwards [hev] with s hs
      have h := isPP_lO (k := 5) (by norm_num) (by decide) (x := 1 - 3 * s) (by linarith [hs.2]) (by linarith [hs.1])
      have hC : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
      rw [hC] at h
      exact h)
    (Eventually.of_forall (fun s y hy0 _ => by
      have h1 := abs_lO_le_hT 5 (1 - 3 * s) hy0
      have h2 := hT_one_le_poly 5 (by norm_num) hy0
      have hU : 0 ≤ y⁻¹ ^ (5 + 1) := pow_nonneg (inv_pos.mpr hy0).le _
      show |lO 5 (1 - 3 * s) y| ≤ 2 * (P5 + hT 5 1 (1 / 2)) * y⁻¹ ^ (5 + 1)
      rw [← hP5] at h2
      nlinarith))
    (Eventually.of_forall (fun s y hy => by
      have hy0 : 0 < y := by linarith
      have h1 := abs_lO_le_hT 5 (1 - 3 * s) hy0
      have h2 := hT_le 5 (x := 1) one_pos le_rfl hy
      rw [mul_one] at h2
      have hE := (Real.exp_pos (-(π * y))).le
      show |lO 5 (1 - 3 * s) y| ≤ 2 * (P5 + hT 5 1 (1 / 2)) * Real.exp (-(π * y))
      nlinarith))
    (fun y hy => (tendsto_lO_soft 5 (by norm_num) hy).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    hP
    (Eventually.of_forall (fun s => (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)) (by rw [Polynomial.natDegree_C]; norm_num))))
    (Eventually.of_forall (fun s => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)))
    (by
      filter_upwards [ev_abs_le_of_tendsto Fec, ev_abs_le_of_tendsto hcz] with s h1 h2
      refine (sum_abs_coeff_two_le _ _ _ _).trans ?_
      have h1' : |aE2 (1 / 3 - s)| ≤ |aE2 (1 / 3)| + 1 := h1
      have h2' : |czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2|
          ≤ |czH (lE 2 (1 / 3)) (aE2 (1 / 3)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2| + 1 := h2
      have e : |aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)| = |aE2 (1 / 3 - s)| := by norm_num
      rw [e, hCA]
      linarith)
    (Eventually.of_forall (fun s => (sum_abs_coeff_one_le _ _ _).trans (abs_neg _).le))
    1
  -- the explicit pieces
  have h3 : Tendsto (fun s : ℝ => 3 * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun s : ℝ => 3 * s) (𝓝 0) (𝓝 (3 * 0)) := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 3
      rw [mul_zero] at h
      exact h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (show (0 : ℝ) < s from hs))
  have hcot : Tendsto (fun s : ℝ => π * Real.cot (π * (3 * s)) - (3 * s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_pi_cot_sub_inv.comp h3
  have hR1 : Tendsto (fun s : ℝ => (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))
      (𝓝[>] 0) (𝓝 ((1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)))) :=
    ((by fun_prop : Continuous fun s : ℝ => (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ)
      / ((3 - 1 : ℕ) : ℝ))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ha2 : Tendsto (fun s => aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)) (𝓝[>] 0)
      (𝓝 (aE2 (1 / 3) / (((2 : ℕ) : ℝ) - 1))) := Fec.div_const _
  have hA := (hR1.mul (hS.add ((ha2.mul hcot).const_mul C5))).const_mul (-73728)
  rw [show (-73728 : ℝ) * ((1 / 2 - (1 - 3 * 0)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ))
      * (0 + C5 * (aE2 (1 / 3) / (((2 : ℕ) : ℝ) - 1) * 0))) = 0 by ring] at hA
  refine hA.congr' ?_
  filter_upwards [hev] with s hs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  have hx0 : 0 < 1 - 3 * s := by linarith [hs.2]
  have hx1 : 1 - 3 * s < 1 := by linarith [hs.1]
  -- the identities at s
  have hY := isPP_lO (k := 5) (by norm_num) (by decide) (x := 1 - 3 * s) hx0 hx1
  obtain ⟨y0, y1⟩ := coeff_CX_pow_zero_one ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 (1 - 3 * s) / ((5 : ℕ) : ℝ)))
    (k := 5) (by norm_num)
  have eY1 : Mstar (lO 5 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)) = RI1 (lO 5 (1 - 3 * s)) := by
    rw [RI1_eq_Mstar hY y0 y1]
    norm_num
  have hE := isPP_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 / 3 - s) hs0 (by linarith)
  obtain ⟨e0, e1⟩ := coeff_CX_pow_zero_one ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ)))
    (k := 2) (by norm_num)
  have eE : czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2 = RI1 (lE 2 (1 / 3 - s)) :=
    (RI1_eq hE e0 e1).symm
  have eR2 : RI2 (lO 5 (1 - 3 * s)) (lE 2 (1 / 3 - s))
      = Mstar (fun y => lO 5 (1 - 3 * s) y * rp (lE 2 (1 / 3 - s)) y) 1 := by
    have hr := hE.isPP_rp e0 e1
    have hF := hY.mul hr
    rw [RI2_eq_RI1]
    exact RI1_eq_Mstar hF (coeff_mul_zero_one y0 y1).1 (coeff_mul_zero_one y0 y1).2
  have eM0 : Mstar (lO 5 (1 - 3 * s)) (1 - ((2 - 1 : ℕ) : ℤ)) = C5 * (π * Real.cot (π * (3 * s))) := by
    rw [show (1 : ℤ) - ((2 - 1 : ℕ) : ℤ) = 0 by norm_num, Mstar_lO_zero (l := 5) (by norm_num) (by decide) hx0 hx1,
      cot_pi_one_sub]
    have e : ((-1 : ℝ) ^ ((5 - 1) / 2)) = 1 := by norm_num
    rw [e]
    unfold C5
    ring
  have eRI1X : RI1 (lO 3 (1 - 3 * s)) = (1 / 2 - (1 - 3 * s)) * ((bernoulli (3 - 1) : ℝ) / ((3 - 1 : ℕ) : ℝ)) :=
    RI1_lO (k := 3) (by norm_num) (by decide) hx0 hx1
  have hsum : ∑ j ∈ Finset.range (2 + 1), (Polynomial.C (aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1)) * Polynomial.X ^ (2 - 1)
      + Polynomial.C (czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2)).coeff j
        * Mstar (lO 5 (1 - 3 * s)) (1 - (j : ℤ))
      = aE2 (1 / 3 - s) / (((2 : ℕ) : ℝ) - 1) * Mstar (lO 5 (1 - 3 * s)) (1 - ((2 - 1 : ℕ) : ℤ))
        + czH (lE 2 (1 / 3 - s)) (aE2 (1 / 3 - s)) ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) 2
          * Mstar (lO 5 (1 - 3 * s)) (1 - ((0 : ℕ) : ℤ)) :=
    sum_coeff_two _ _ (by norm_num) (fun j => Mstar (lO 5 (1 - 3 * s)) (1 - (j : ℤ)))
  rw [G35_eq hs0 hs1, show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring, eRI1X, eR2]
  beta_reduce
  rw [hsum, eM0, eY1, eE]
  unfold E35
  ring

end Tower.C6
