import Mathlib
import Tower.C6.BoseT

/-!
# The decomposition of `f_L` into the eleven groups, and the hard-only remainder

**`fL_decomp`**: for `t ∈ (0, 1/3)`, `f_L(t) = FH(t) + GD3 + GD4 + GS2 + G35 + GDD + GSD + GTR + G33 + G34 + GDS` (each group at `t`),
where `FH` is the four hard words `55296[(E2,E4,E4) - (E2,E4,E4₂) - (E2,E4₂,E4) + (E2,E4₂,E4₂)]` (`E4₂ = lE₄(2t)`).  The proof expands the
`D4f = lE₄(3t) - lE₄(0)` slots by trilinearity (**`RI3_D4f_l`**, **`RI3_D4f_m`**, **`RI3_D4f_r`**) and closes by `ring`
(the identity was found by `gen/decomp.py`).  **`FH_eq`**: `FH(t) = 55296 RI3(lE₂(t), E4d t, E4d t)` with `E4d t = lE₄(t) - lE₄(2t)`, and
**`tendsto_FH`**: `FH(1/3 - s) → 0`, because `E4d(1/3) = 0` makes the uniform pair `rp(E4d rp E4d)` tend to `0` (as in `tendsto_GS2`) while
`lE₂(1/3 - s)` stays a uniform hard letter (`IsPPc.mul`, `tendsto_MsAB`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The four hard words of `f_L`. -/
noncomputable def FH (t : ℝ) : ℝ :=
  55296 * RI3 (lE 2 t) (lE 4 t) (lE 4 t) - 55296 * RI3 (lE 2 t) (lE 4 t) (lE 4 (2 * t))
  - 55296 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 t) + 55296 * RI3 (lE 2 t) (lE 4 (2 * t)) (lE 4 (2 * t))

theorem RI3_D4f_l {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {g h : ℝ → ℝ} (hg : IsLetter g) (hh : IsLetter h) :
    RI3 (D4f x) g h = RI3 (lE 4 x) g h - RI3 (lE 4 0) g h := by
  have hE := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx0 hx1
  have h1 := RI3_add_left hE (isLetter_lE_four_zero.const_mul (-1)) hg hh
  have h2 := RI3_const_mul_left isLetter_lE_four_zero hg hh (-1)
  have e : D4f x = fun y => lE 4 x y + (fun y => (-1) * lE 4 0 y) y := rfl
  rw [e, h1, h2]
  ring

theorem RI3_D4f_m {f h : ℝ → ℝ} (hf : IsLetter f) {x : ℝ} (hx : 0 < x ∧ x < 1) (hh : IsLetter h) :
    RI3 f (D4f x) h = RI3 f (lE 4 x) h - RI3 f (lE 4 0) h := by
  have hE := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx.1 hx.2
  have h1 := RI3_add_mid hf hE (isLetter_lE_four_zero.const_mul (-1)) hh
  have h2 := RI3_const_mul_mid hf isLetter_lE_four_zero hh (-1)
  have e : D4f x = fun y => lE 4 x y + (fun y => (-1) * lE 4 0 y) y := rfl
  rw [e, h1, h2]
  ring

theorem RI3_D4f_r {f g : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) {x : ℝ} (hx : 0 < x ∧ x < 1) :
    RI3 f g (D4f x) = RI3 f g (lE 4 x) - RI3 f g (lE 4 0) := by
  have hE := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) hx.1 hx.2
  have h1 := RI3_add_right hf hg hE (isLetter_lE_four_zero.const_mul (-1))
  have h2 := RI3_const_mul_right hf hg isLetter_lE_four_zero (-1)
  have e : D4f x = fun y => lE 4 x y + (fun y => (-1) * lE 4 0 y) y := rfl
  rw [e, h1, h2]
  ring

/-- **The decomposition of `f_L`.** -/
theorem fL_decomp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :
    fL t = FH t + GD3 t + GD4 t + GS2 t + G35 t + GDD t + GSD t + GTR t + G33 t + G34 t + GDS t := by
  have hE2t := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := t) ht0 (by linarith)
  have hE23 := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 3 * t) (by linarith) (by linarith)
  have hE4t := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have hE42 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have hE43 := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 3 * t) (by linarith) (by linarith)
  have hE40 := isLetter_lE_four_zero
  have hO3t := isLetter_lO (k := 3) (by norm_num) (⟨1, rfl⟩ : Odd 3) (x := t) ht0 (by linarith)
  have hO32 := isLetter_lO (k := 3) (by norm_num) (⟨1, rfl⟩ : Odd 3) (x := 2 * t) (by linarith) (by linarith)
  have hO33 := isLetter_lO (k := 3) (by norm_num) (⟨1, rfl⟩ : Odd 3) (x := 3 * t) (by linarith) (by linarith)
  have h3 : 0 < 3 * t ∧ 3 * t < 1 := ⟨by linarith, by linarith⟩
  have hD := isLetter_D4f h3.1 h3.2
  unfold fL FH GD3 GD4 GS2 G35 GDD GSD GTR G33 G34 GDS
  rw [RI3_D4f_m hE2t h3 hE4t,
    RI3_D4f_m hE2t h3 hE42,
    RI3_D4f_m hE23 h3 hE4t,
    RI3_D4f_m hE23 h3 hE42,
    RI3_D4f_m hO3t h3 hO33,
    RI3_D4f_m hO32 h3 hO33,
    RI3_D4f_m hE2t h3 hD,
    RI3_D4f_m hE23 h3 hD,
    RI3_D4f_r hE2t hE4t h3,
    RI3_D4f_r hE2t hE42 h3,
    RI3_D4f_r hE23 hE4t h3,
    RI3_D4f_r hE23 hE42 h3,
    RI3_D4f_r hO33 hO3t h3,
    RI3_D4f_r hO3t hO33 h3,
    RI3_D4f_r hO32 hO33 h3,
    RI3_D4f_r hE2t hE43 h3,
    RI3_D4f_r hE2t hE40 h3,
    RI3_D4f_r hE23 hE43 h3,
    RI3_D4f_r hE23 hE40 h3]
  ring

/-- `FH = 55296 RI3(lE₂(t), E4d t, E4d t)`. -/
theorem FH_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : FH t = 55296 * RI3 (lE 2 t) (E4d t) (E4d t) := by
  have hS := isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := t) ht0 (by linarith)
  have hg := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := t) ht0 (by linarith)
  have hh := isLetter_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) (x := 2 * t) (by linarith) (by linarith)
  have hE := isLetter_E4d ht0 (by linarith)
  unfold FH
  unfold E4d at hE ⊢
  rw [RI3_add_mid hS hg (hh.const_mul (-1)) hE, RI3_const_mul_mid hS hh hE (-1),
    RI3_add_right hS hg hg (hh.const_mul (-1)), RI3_const_mul_right hS hg hh (-1),
    RI3_add_right hS hh hg (hh.const_mul (-1)), RI3_const_mul_right hS hh hh (-1)]
  ring

theorem abs_eval_CX_inv_le_of {a C : ℝ} {k N : ℕ} (hkN : k ≤ N) (ha : |a| ≤ C) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |(Polynomial.C a * Polynomial.X ^ k).eval y⁻¹| ≤ C * y⁻¹ ^ N := by
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have h1 : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1
  have hy' : 0 < y⁻¹ := inv_pos.mpr hy0
  rw [abs_mul, abs_pow, abs_of_pos hy']
  have h2 : y⁻¹ ^ k ≤ y⁻¹ ^ N := pow_le_pow_right₀ h1 hkN
  have hC : 0 ≤ C := le_trans (abs_nonneg a) ha
  exact mul_le_mul ha h2 (by positivity) hC

set_option maxHeartbeats 4000000 in
/-- **The hard-only remainder vanishes at the cusp**: `FH(1/3 - s) → 0`. -/
theorem tendsto_FH : Tendsto (fun s => FH (1 / 3 - s)) (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 18) := Ioo_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun s : ℝ => 1 / 3 - s) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 1 / 3 - s).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have h2t : Tendsto (fun s : ℝ => 2 * (1 / 3 - s)) (𝓝[>] 0) (𝓝 (2 * (1 / 3))) := by
    have h := ((by fun_prop : Continuous fun s : ℝ => 2 * (1 / 3 - s)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [sub_zero] at h
  have ht1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 / 3 - s) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2t1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (2 * (1 / 3 - s)) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
    filter_upwards [hev] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht0 : (1 / 3 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  have h2t0 : (2 * (1 / 3) : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by norm_num, by norm_num⟩
  -- the coefficient difference tends to 0
  obtain ⟨-, -, E4l, E4c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) ht ht1 ht0
  obtain ⟨-, -, E42l, E42c⟩ := fam_lE (k := 4) (by norm_num) (⟨2, rfl⟩ : Even 4) h2t h2t1 h2t0
  have hΔ : Tendsto (fun s => aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (𝓝[>] 0) (𝓝 0) := by
    have h := E4c.sub E42c
    rw [bernoulliFun_four_two_thirds, sub_self] at h
    exact h
  have ha1 : Tendsto a1S2 (𝓝[>] 0) (𝓝 0) := by
    have h := (hΔ.mul (hΔ.div_const (((4 : ℕ) : ℝ) - 1))).div_const ((((4 + (4 - 1) : ℕ) : ℝ) - 1))
    rw [zero_div, mul_zero, zero_div] at h
    exact h
  have hΔ1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), |aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))| ≤ 1 := by
    filter_upwards [ev_abs_le_of_tendsto hΔ] with s hs
    simpa using hs
  -- the uniform pair P and its limit 0
  have hPc : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
      (Polynomial.C (a1S2 s) * Polynomial.X ^ 6) 0
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    filter_upwards [ht1, h2t1, hΔ1] with s hs h2s hd
    exact isPPc_PE hs h2s hd
  have hK4 : 0 ≤ KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6) := (isPPc_E4d ht0 h2t0).2.1
  have hκ : 0 < π * (1 / 6) / 2 := by positivity
  have hm : 0 < min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2 := by rw [min_self]; linarith
  have hKF := KFp_nonneg hK4 hκ zero_le_one (4 + 4)
  have hKP : 0 ≤ KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := add_nonneg hKF (div_nonneg hKF hm.le)
  -- pointwise: E → 0, rp E converges, so E · rp E → 0 and P = rp(E · rp E) → 0
  have hE0 := isPPc_E4d ht0 h2t0
  have hEf : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (E4d (1 / 3 - s))
      (Polynomial.C (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) * Polynomial.X ^ 4) (Polynomial.C 0)
      (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) := by
    filter_upwards [ht1, h2t1] with s hs h2s
    exact isPPc_E4d hs h2s
  have hElim : ∀ y, 0 < y → Tendsto (fun s => E4d (1 / 3 - s) y) (𝓝[>] 0) (𝓝 (E4d (1 / 3) y)) := by
    intro y hy
    unfold E4d
    exact (E4l y hy).add ((E42l y hy).const_mul (-1))
  have hEc : Tendsto (fun s => aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (𝓝[>] 0)
      (𝓝 (aE4 (1 / 3) - aE4 (2 * (1 / 3)))) := E4c.sub E42c
  have hrpE : ∀ y, 0 < y → Tendsto (fun s => rp (E4d (1 / 3 - s)) y) (𝓝[>] 0) (𝓝 (rp (E4d (1 / 3)) y)) :=
    fun y hy => tendsto_rp (N := 4) hK4 hκ hEf hE0 hElim (tendsto_coeff_one hEc 4)
      (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => Polynomial.natDegree_C_mul_X_pow_le _ _))
      (Eventually.of_forall (fun s => by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
      (Polynomial.natDegree_C_mul_X_pow_le _ _) (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      (Eventually.of_forall (fun s => ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩))
      ⟨coeff_CX_pow_lt _ (by norm_num), coeff_CX_pow_lt _ (by norm_num)⟩ hy
  have hFlim : ∀ y, 0 < y → Tendsto (fun s => E4d (1 / 3 - s) y * rp (E4d (1 / 3 - s)) y) (𝓝[>] 0)
      (𝓝 ((fun _ => (0 : ℝ)) y)) := by
    intro y hy
    have h := (hElim y hy).mul (hrpE y hy)
    rw [E4d_third, zero_mul] at h
    exact h
  have hFc : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => E4d (1 / 3 - s) y * rp (E4d (1 / 3 - s)) y)
      (Agh (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) 0 4 4) (Bgh 0 0)
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    filter_upwards [ht1, h2t1, hΔ1] with s hs h2s hd
    have h := isPPc_gh (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 4) (isPPc_E4d hs h2s) (isPPc_E4d hs h2s)
      zero_le_one hd hd (by simp) (by simp) (by rw [czH_E4d hs h2s]; simp)
    rw [czH_E4d hs h2s] at h
    exact h
  have hA0 : Agh 0 0 0 4 4 = 0 := by simp [Agh]
  have hB0 : Bgh 0 0 = 0 := by simp [Bgh]
  have hF0 : IsPPc (fun _ => (0 : ℝ)) (Agh 0 0 0 4 4) (Bgh 0 0)
      (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4))
      (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
    rw [hA0, hB0]
    exact isPPc_zero_fun hKF hm
  have hFA : ∀ j, Tendsto (fun s => (Agh (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s)))
      (aE4 (1 / 3 - s) - aE4 (2 * (1 / 3 - s))) 0 4 4).coeff j) (𝓝[>] 0) (𝓝 ((Agh 0 0 0 4 4).coeff j)) := by
    intro j
    rw [hA0, Polynomial.coeff_zero]
    have h := tendsto_coeff_two (hΔ.mul (hΔ.div_const (((4 : ℕ) : ℝ) - 1)))
      (hΔ.mul (tendsto_const_nhds (x := (0 : ℝ)))) (4 + (4 - 1)) 4 j
    have e : (Polynomial.C (0 * (0 / (((4 : ℕ) : ℝ) - 1))) * Polynomial.X ^ (4 + (4 - 1))
        + Polynomial.C (0 * 0) * Polynomial.X ^ 4).coeff j = 0 := by simp
    rw [e] at h
    refine h.congr (fun s => ?_)
    rw [Agh_eq]
  have hPlim : ∀ y, 0 < y → Tendsto (fun s => rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
      (𝓝[>] 0) (𝓝 0) := by
    intro y hy
    have h := tendsto_rp (N := 4 + 4) hKF hm hFc hF0 hFlim hFA (fun j => tendsto_const_nhds)
      (Eventually.of_forall (fun s => by rw [Agh_eq]; exact natDegree_two_le _ _ (by norm_num) (by norm_num)))
      (Eventually.of_forall (fun s => by rw [hB0]; simp))
      (by rw [hA0]; simp) (by rw [hB0]; simp)
      (Eventually.of_forall (fun s => Agh_coeff_zero_one _ _ _ (by norm_num) 4)) (by rw [hA0]; simp) hy
    rw [rp_zero_fun hy] at h
    exact h
  -- the hard letter lE₂ at t = 1/3 - s
  obtain ⟨X2c, X20, X2l, X2a⟩ := fam_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) ht ht1 ht0
  have hK2 : 0 ≤ KLet 2 (1 / 6) := X20.2.1
  have hκ2 : 0 < π * (1 / 6) / 2 := X20.2.2.1
  have haX0 : |(-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3) / ((2 : ℕ) : ℝ))| ≤ 1 := by
    rw [bernoulliFun_two_poly']
    norm_num
  have hXb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ))| ≤ 2 := by
    filter_upwards [ev_abs_le_of_tendsto X2a] with s hs
    beta_reduce at hs ⊢
    linarith
  have hPb : ∀ᶠ s in 𝓝[>] (0 : ℝ), |a1S2 s| ≤ 2 := by
    filter_upwards [ev_abs_le_of_tendsto ha1] with s hs
    rw [abs_zero] at hs
    linarith
  have hb2 : |((bernoulli 2 : ℚ) : ℝ) / ((2 : ℕ) : ℝ)| ≤ 2 := by
    rw [bernoulli_two]
    norm_num
  -- the product is a uniform family
  have hFc : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsPPc (fun y => lE 2 (1 / 3 - s) y * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y)
      (Polynomial.C ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ))) * Polynomial.X ^ 2
        * (Polynomial.C (a1S2 s) * Polynomial.X ^ 6))
      (Polynomial.C ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) * 0)
      (KLet 2 (1 / 6) * (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))
        + (KLet 2 (1 / 6) + (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
            / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))) * 2
          * ((2 / min (π * (1 / 6) / 2) (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2)) ^ 6 * (Nat.factorial 6)))
      (min (π * (1 / 6) / 2) (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) / 2) := by
    filter_upwards [X2c, hPc, hXb, hPb] with s hXs hPs hxb hpb
    refine IsPPc.mul (N := 6) hXs hPs zero_le_two
      (fun y hy0 hy1 => abs_eval_CX_inv_le_of (by norm_num) hxb hy0 hy1)
      (fun y hy0 hy1 => abs_eval_CX_inv_le_of (by norm_num) hpb hy0 hy1)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [Polynomial.eval_C]
      have : (1 : ℝ) ≤ y ^ 6 := one_le_pow₀ hy
      linarith [hb2]
    · rw [Polynomial.eval_zero, abs_zero]
      positivity
  have hm2 : 0 < min (π * (1 / 6) / 2) (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) / 2 := by
    rw [min_self]
    have : 0 < min (π * (1 / 6) / 2) (π * (1 / 6) / 2 / 2) := lt_min hκ2 (by linarith)
    linarith
  have hKp : 0 ≤ KLet 2 (1 / 6) * (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
        + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))
        + (KLet 2 (1 / 6) + (KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
          + KFp (KLet 4 (1 / 6) + |(-1 : ℝ)| * KLet 4 (1 / 6)) (π * (1 / 6) / 2) 1 (4 + 4)
            / (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2))) * 2
          * ((2 / min (π * (1 / 6) / 2) (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2)) ^ 6 * (Nat.factorial 6)) := by
    have hmin : 0 < min (π * (1 / 6) / 2) (min (π * (1 / 6) / 2) (π * (1 / 6) / 2) / 2) := by
      rw [min_self]
      exact lt_min hκ2 (by linarith)
    positivity
  have hFlim2 : ∀ y, 0 < y → Tendsto (fun s => lE 2 (1 / 3 - s) y
      * rp (fun z => E4d (1 / 3 - s) z * rp (E4d (1 / 3 - s)) z) y) (𝓝[>] 0) (𝓝 ((fun _ => (0 : ℝ)) y)) := by
    intro y hy
    have h := (X2l y hy).mul (hPlim y hy)
    rw [mul_zero] at h
    exact h
  have hAc : ∀ j, Tendsto (fun s => (Polynomial.C ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ)))
      * Polynomial.X ^ 2 * (Polynomial.C (a1S2 s) * Polynomial.X ^ 6)).coeff j) (𝓝[>] 0)
      (𝓝 ((0 : Polynomial ℝ).coeff j)) := by
    intro j
    have h := tendsto_coeff_one (X2a.mul ha1) 8 j
    rw [mul_zero, Polynomial.C_0, zero_mul] at h
    refine h.congr (fun s => ?_)
    congr 1
    rw [Polynomial.C_mul]
    ring
  have hBc : ∀ j, Tendsto (fun s : ℝ => (Polynomial.C ((bernoulli 2 : ℝ) / ((2 : ℕ) : ℝ)) * (0 : Polynomial ℝ)).coeff j)
      (𝓝[>] 0) (𝓝 ((0 : Polynomial ℝ).coeff j)) := by
    intro j
    rw [mul_zero]
    exact tendsto_const_nhds
  have hNA : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Polynomial.C ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ)))
      * Polynomial.X ^ 2 * (Polynomial.C (a1S2 s) * Polynomial.X ^ 6)).natDegree ≤ 8 := by
    refine Eventually.of_forall (fun s => ?_)
    have e : Polynomial.C ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ)))
        * Polynomial.X ^ 2 * (Polynomial.C (a1S2 s) * Polynomial.X ^ 6)
        = Polynomial.C ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ)) * a1S2 s) * Polynomial.X ^ 8 := by
      simp only [Polynomial.C_mul]
      ring
    rw [e]
    exact Polynomial.natDegree_C_mul_X_pow_le _ _
  have hlimM := tendsto_MsAB (N := 8) (A0 := 0) (B0 := 0) hKp hm2 hFc hFlim2 hAc hBc hNA
    (Eventually.of_forall (fun s => by rw [mul_zero]; simp)) (by simp) (by simp) 1
  rw [MsAB_zero] at hlimM
  have hsum := hlimM.const_mul 55296
  rw [show (55296 : ℝ) * 0 = 0 from mul_zero _] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev, hFc] with s hs hFs
  have hs0 : 0 < 1 / 3 - s := by linarith [hs.2]
  have hs1 : 1 / 3 - s < 1 / 3 := by linarith [hs.1]
  obtain ⟨c0, c1⟩ := coeff_mul_zero_one (P := Polynomial.C (a1S2 s) * Polynomial.X ^ 6)
    (coeff_CX_pow_zero_one ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ))) (k := 2) (by norm_num)).1
    (coeff_CX_pow_zero_one ((-1) ^ (2 / 2) * (bernoulliFun 2 (1 / 3 - s) / ((2 : ℕ) : ℝ))) (k := 2) (by norm_num)).2
  rw [FH_eq hs0 hs1, RI3_eq_RI1, RI1_eq_Mstar hFs.isPP c0 c1, hFs.isPP.Mstar_eq 1]

end Tower.C6
