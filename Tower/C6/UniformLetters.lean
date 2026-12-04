import Mathlib
import Tower.C6.UniformPP

/-!
# Wave C6-L125: letters at hard points with uniform constants; products (design v4, U2)

**`isPPc_of_bounds`** is `isPP_of_bounds` with its constants `(c (2/β)^k k! + d, β/2)` kept.  The tower at `Y = 1/2` is bounded
uniformly for `x ∈ [δ, 1]` by `δ^{1-k} hT_k(δ, 1/2)` (**`hT_half_le_unif`**), so the letters `lE k x`, `lO k x` are `IsPPc` with
constants depending only on `δ` for `x ∈ [δ, 1 - δ]` (**`isPPc_lE`**, **`isPPc_lO`**).  Polynomials with bounded coefficients are
bounded by `C u^N` on `[1, ∞)` (**`abs_eval_le`**); products keep explicit constants (**`IsPPc.mul`**); the constant term of the
regularised primitive is bounded by the constants (**`abs_czero_le`**).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem isPPc_of_bounds {f : ℝ → ℝ} {a b c d β : ℝ} {k : ℕ} (hc : ContinuousOn f (Ioi 0)) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hβ : 0 < β) (hβπ : β ≤ π)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |f y - a * y⁻¹ ^ k| ≤ c * (y⁻¹ ^ k * Real.exp (-(β * y⁻¹))))
    (hinf : ∀ y, 1 ≤ y → |f y - b| ≤ d * Real.exp (-(π * y))) :
    IsPPc f (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b) (c * ((2 / β) ^ k * k.factorial) + d) (β / 2) := by
  have hK : 0 ≤ c * ((2 / β) ^ k * k.factorial) + d := by positivity
  refine ⟨hc, hK, half_pos hβ, fun y hy hy1 => ?_, fun y hy => ?_⟩
  · have hu : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
    have hp := pow_mul_exp_neg_le k hβ hu
    have e : Real.exp (-(β / 2 * y⁻¹)) = Real.exp (-(β / 2 / y)) := by rw [div_eq_mul_inv (β / 2) y]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 := h0 y hy hy1
    have h2 : c * (y⁻¹ ^ k * Real.exp (-(β * y⁻¹)))
        ≤ c * ((2 / β) ^ k * k.factorial * Real.exp (-(β / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left hp hc0
    rw [e] at h2
    have hE := (Real.exp_pos (-(β / 2 / y))).le
    have h3 : c * ((2 / β) ^ k * k.factorial * Real.exp (-(β / 2 / y)))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 / y)) := by ring
    have h4 : (c * ((2 / β) ^ k * k.factorial) + d) * Real.exp (-(β / 2 / y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 / y)) + d * Real.exp (-(β / 2 / y)) := by ring
    have h5 : 0 ≤ d * Real.exp (-(β / 2 / y)) := mul_nonneg hd0 hE
    linarith
  · have hy0 : 0 ≤ y := by linarith
    rw [Polynomial.eval_C]
    have h1 := hinf y hy
    have e1 : Real.exp (-(π * y)) ≤ Real.exp (-(β / 2 * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hy0))
    have hE := (Real.exp_pos (-(β / 2 * y))).le
    have h2 : d * Real.exp (-(π * y)) ≤ d * Real.exp (-(β / 2 * y)) := mul_le_mul_of_nonneg_left e1 hd0
    have h3 : (c * ((2 / β) ^ k * k.factorial) + d) * Real.exp (-(β / 2 * y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) + d * Real.exp (-(β / 2 * y)) := by ring
    have h4 : 0 ≤ c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) := by positivity
    linarith

/-! ### The tower at `Y = 1/2`, uniformly in `x` -/

theorem hT_half_le_unif (k : ℕ) {δ x : ℝ} (hδ0 : 0 < δ) (hδx : δ ≤ x) (hx1 : x ≤ 1) :
    hT k x (1 / 2) ≤ δ⁻¹ ^ (k - 1) * hT k δ (1 / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ0 hδx
  have hδ1 : δ ≤ 1 := hδx.trans hx1
  have hs1 := summable_hT_term k hx0 hx1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hs2 := summable_hT_term k hδ0 hδ1 (by norm_num : (0 : ℝ) < 1 / 2)
  unfold hT
  rw [← tsum_mul_left]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_left _)
  have hm : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hJ : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have hb1 : (p.2 : ℝ) + x ≤ δ⁻¹ * ((p.2 : ℝ) + δ) := by
    rw [mul_add, inv_mul_cancel₀ hδ0.ne']
    have h1 : (p.2 : ℝ) ≤ δ⁻¹ * (p.2 : ℝ) := by
      have : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
      nlinarith
    linarith
  have hpow : ((p.2 : ℝ) + x) ^ (k - 1) ≤ δ⁻¹ ^ (k - 1) * ((p.2 : ℝ) + δ) ^ (k - 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hb1 _
  have he : Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2)))
      ≤ Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + δ) * (1 / 2))) := by
    apply Real.exp_le_exp.mpr
    have : 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + δ) * (1 / 2) ≤ 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2) := by
      have h2 : 0 ≤ 2 * π * ((p.1 : ℝ) + 1) * (1 / 2) := by positivity
      nlinarith
    linarith
  calc ((p.2 : ℝ) + x) ^ (k - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * (1 / 2)))
      ≤ (δ⁻¹ ^ (k - 1) * ((p.2 : ℝ) + δ) ^ (k - 1))
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + δ) * (1 / 2))) :=
        mul_le_mul hpow he (Real.exp_pos _).le (by positivity)
    _ = δ⁻¹ ^ (k - 1) * (((p.2 : ℝ) + δ) ^ (k - 1)
          * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + δ) * (1 / 2)))) := by ring

/-- The `δ`-uniform constant of the towers. -/
noncomputable def cTow (k : ℕ) (δ : ℝ) : ℝ := 2 * (δ⁻¹ ^ (k - 1) * hT k δ (1 / 2))

theorem cTow_nonneg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ cTow k δ := by
  unfold cTow
  have := hT_nonneg k hδ (1 / 2)
  positivity

/-- The two towers at a point of `[δ, 1 - δ]`, uniformly. -/
theorem tower_rem_le_unif {k : ℕ} {δ x : ℝ} (hδ0 : 0 < δ) (hδx : δ ≤ x) (hx1 : x ≤ 1 - δ) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    hT k x (1 / y) + hT k (1 - x) (1 / y) ≤ cTow k δ * Real.exp (-(π * δ * y⁻¹)) := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ0 hδx
  have hx1' : x < 1 := by linarith
  have h := tower_rem_le (k := k) hx0 hx1' hy hy1
  have h1 := hT_half_le_unif k hδ0 hδx (by linarith)
  have h2 := hT_half_le_unif k hδ0 (by linarith : δ ≤ 1 - x) (by linarith)
  have hm : δ ≤ min x (1 - x) := le_min hδx (by linarith)
  have he : Real.exp (-(π * min x (1 - x) * y⁻¹)) ≤ Real.exp (-(π * δ * y⁻¹)) := by
    apply Real.exp_le_exp.mpr
    have hpi := Real.pi_pos
    have hu : 0 ≤ y⁻¹ := (inv_pos.mpr hy).le
    have : π * δ * y⁻¹ ≤ π * min x (1 - x) * y⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hpi.le) hu
    linarith
  have hE := (Real.exp_pos (-(π * min x (1 - x) * y⁻¹))).le
  have hc : hT k x (1 / 2) + hT k (1 - x) (1 / 2) ≤ cTow k δ := by
    unfold cTow
    linarith
  calc hT k x (1 / y) + hT k (1 - x) (1 / y)
      ≤ (hT k x (1 / 2) + hT k (1 - x) (1 / 2)) * Real.exp (-(π * min x (1 - x) * y⁻¹)) := h
    _ ≤ cTow k δ * Real.exp (-(π * δ * y⁻¹)) :=
        mul_le_mul hc he hE (cTow_nonneg k hδ0)

/-- The uniform constant of the letters. -/
noncomputable def KLet (k : ℕ) (δ : ℝ) : ℝ := cTow k δ * ((2 / (π * δ)) ^ k * k.factorial) + 2 * lcA k

theorem isPPc_lE {k : ℕ} (hk : 2 ≤ k) (he : Even k) {δ x : ℝ} (hδ0 : 0 < δ) (hδx : δ ≤ x) (hx1 : x ≤ 1 - δ) :
    IsPPc (lE k x) (Polynomial.C ((-1) ^ (k / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k)
      (Polynomial.C ((bernoulli k : ℝ) / k)) (KLet k δ) (π * δ / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ0 hδx
  have hx1' : x < 1 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hβ0 : 0 < π * δ := mul_pos Real.pi_pos hδ0
  have hβπ : π * δ ≤ π := by
    have := mul_le_mul_of_nonneg_left hδ1 Real.pi_pos.le
    linarith
  have hcont : ContinuousOn (lE k x) (Ioi 0) := by
    show ContinuousOn (fun y => (bernoulli k : ℝ) / k - 2 * lc k x y) (Ioi 0)
    exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_lc (by omega) x))
  have h0 : ∀ y, 0 < y → y ≤ 1 → |lE k x y - (-1) ^ (k / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k|
      ≤ cTow k δ * (y⁻¹ ^ k * Real.exp (-(π * δ * y⁻¹))) := by
    intro y hy hy1
    have hs := sigma_map_even_two_le hk he hx0 hx1' hy
    have key : lE k x y - (-1) ^ (k / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k
        = -((-1) ^ (k / 2) * y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y))) := by
      unfold lE
      rw [hs, div_eq_mul_inv ((-1 : ℝ) ^ (k / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ (k / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have hT0 : 0 ≤ hT k x (1 / y) + hT k (1 - x) (1 / y) :=
      add_nonneg (hT_nonneg k hx0 _) (hT_nonneg k (by linarith) _)
    rw [key, abs_neg, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU, abs_of_nonneg hT0]
    calc y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y))
        ≤ y⁻¹ ^ k * (cTow k δ * Real.exp (-(π * δ * y⁻¹))) :=
          mul_le_mul_of_nonneg_left (tower_rem_le_unif hδ0 hδx hx1 hy hy1) hU
      _ = cTow k δ * (y⁻¹ ^ k * Real.exp (-(π * δ * y⁻¹))) := by ring
  have hinf : ∀ y, 1 ≤ y → |lE k x y - (bernoulli k : ℝ) / k| ≤ 2 * lcA k * Real.exp (-(π * y)) := by
    intro y hy
    have h := abs_lc_le k x hy
    show |(bernoulli k : ℝ) / k - 2 * lc k x y - (bernoulli k : ℝ) / k| ≤ 2 * lcA k * Real.exp (-(π * y))
    rw [show (bernoulli k : ℝ) / k - 2 * lc k x y - (bernoulli k : ℝ) / k = -2 * lc k x y by ring, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  unfold KLet
  exact isPPc_of_bounds hcont (cTow_nonneg k hδ0) (mul_nonneg zero_le_two (lcA_nonneg k)) hβ0 hβπ h0 hinf

theorem isPPc_lO {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {δ x : ℝ} (hδ0 : 0 < δ) (hδx : δ ≤ x) (hx1 : x ≤ 1 - δ) :
    IsPPc (lO k x) (Polynomial.C ((-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k)) * Polynomial.X ^ k)
      (Polynomial.C 0) (KLet k δ) (π * δ / 2) := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ0 hδx
  have hx1' : x < 1 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hβ0 : 0 < π * δ := mul_pos Real.pi_pos hδ0
  have hβπ : π * δ ≤ π := by
    have := mul_le_mul_of_nonneg_left hδ1 Real.pi_pos.le
    linarith
  have hcont : ContinuousOn (lO k x) (Ioi 0) := by
    show ContinuousOn (fun y => -2 * ls k x y) (Ioi 0)
    exact continuousOn_const.mul (continuousOn_ls (by omega) x)
  have h0 : ∀ y, 0 < y → y ≤ 1 → |lO k x y - (-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k|
      ≤ cTow k δ * (y⁻¹ ^ k * Real.exp (-(π * δ * y⁻¹))) := by
    intro y hy hy1
    have hs := sigma_map_odd hk ho hx0 hx1' hy
    have key : lO k x y - (-1) ^ ((k - 1) / 2) * (bernoulliFun k x / k) * y⁻¹ ^ k
        = (-1) ^ ((k - 1) / 2) * y⁻¹ ^ k * (hT k (1 - x) (1 / y) - hT k x (1 / y)) := by
      unfold lO
      rw [hs, div_eq_mul_inv ((-1 : ℝ) ^ ((k - 1) / 2)) (y ^ k), ← inv_pow]
      ring
    have hs1 : |((-1 : ℝ) ^ ((k - 1) / 2))| = 1 := by simp
    have hU : 0 ≤ y⁻¹ ^ k := pow_nonneg (inv_pos.mpr hy).le k
    have hn1 := hT_nonneg k hx0 (1 / y)
    have hn2 := hT_nonneg k (by linarith : 0 < 1 - x) (1 / y)
    have hd : |hT k (1 - x) (1 / y) - hT k x (1 / y)| ≤ hT k x (1 / y) + hT k (1 - x) (1 / y) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [key, abs_mul, abs_mul, hs1, one_mul, abs_of_nonneg hU]
    calc y⁻¹ ^ k * |hT k (1 - x) (1 / y) - hT k x (1 / y)|
        ≤ y⁻¹ ^ k * (hT k x (1 / y) + hT k (1 - x) (1 / y)) := mul_le_mul_of_nonneg_left hd hU
      _ ≤ y⁻¹ ^ k * (cTow k δ * Real.exp (-(π * δ * y⁻¹))) :=
          mul_le_mul_of_nonneg_left (tower_rem_le_unif hδ0 hδx hx1 hy hy1) hU
      _ = cTow k δ * (y⁻¹ ^ k * Real.exp (-(π * δ * y⁻¹))) := by ring
  have hinf : ∀ y, 1 ≤ y → |lO k x y - 0| ≤ 2 * lcA k * Real.exp (-(π * y)) := by
    intro y hy
    have h := abs_ls_le k x hy
    show |-2 * ls k x y - 0| ≤ 2 * lcA k * Real.exp (-(π * y))
    rw [sub_zero, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  unfold KLet
  exact isPPc_of_bounds hcont (cTow_nonneg k hδ0) (mul_nonneg zero_le_two (lcA_nonneg k)) hβ0 hβπ h0 hinf

/-! ### Polynomial bounds and products -/

theorem abs_eval_le {A : Polynomial ℝ} {N : ℕ} {C : ℝ} (hN : A.natDegree ≤ N)
    (hC : ∑ j ∈ Finset.range (N + 1), |A.coeff j| ≤ C) {u : ℝ} (hu : 1 ≤ u) : |A.eval u| ≤ C * u ^ N := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  have hu0 : 0 ≤ u := by linarith
  calc |∑ j ∈ Finset.range (N + 1), A.coeff j * u ^ j| ≤ ∑ j ∈ Finset.range (N + 1), |A.coeff j * u ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (N + 1), |A.coeff j| * u ^ N := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 j)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (abs_nonneg _)
    _ = (∑ j ∈ Finset.range (N + 1), |A.coeff j|) * u ^ N := by rw [Finset.sum_mul]
    _ ≤ C * u ^ N := mul_le_mul_of_nonneg_right hC (pow_nonneg hu0 N)

theorem IsPPc.mul {f g : ℝ → ℝ} {A B A' B' : Polynomial ℝ} {K κ K' κ' C : ℝ} {N : ℕ}
    (hf : IsPPc f A B K κ) (hg : IsPPc g A' B' K' κ') (hC : 0 ≤ C)
    (hA : ∀ y, 0 < y → y ≤ 1 → |A.eval y⁻¹| ≤ C * y⁻¹ ^ N)
    (hA' : ∀ y, 0 < y → y ≤ 1 → |A'.eval y⁻¹| ≤ C * y⁻¹ ^ N)
    (hB : ∀ y, 1 ≤ y → |B.eval y| ≤ C * y ^ N) (hB' : ∀ y, 1 ≤ y → |B'.eval y| ≤ C * y ^ N) :
    IsPPc (fun y => f y * g y) (A * A') (B * B')
      (K * K' + (K + K') * C * ((2 / min κ κ') ^ N * N.factorial)) (min κ κ' / 2) := by
  obtain ⟨hcf, hK, hκ, hf0, hf1⟩ := hf
  obtain ⟨hcg, hK', hκ', hg0, hg1⟩ := hg
  have hm : 0 < min κ κ' := lt_min hκ hκ'
  have hF : 0 ≤ (2 / min κ κ') ^ N * (N.factorial : ℝ) := by positivity
  refine ⟨hcf.mul hcg, by positivity, half_pos hm, fun y hy0 hy1 => ?_, fun y hy => ?_⟩
  · have hu : 0 ≤ y⁻¹ := (inv_pos.mpr hy0).le
    have e1 := hf0 y hy0 hy1
    have e2 := hg0 y hy0 hy1
    have a1 := hA y hy0 hy1
    have a2 := hA' y hy0 hy1
    have x1 : Real.exp (-(κ / y)) ≤ Real.exp (-(min κ κ' * y⁻¹)) := by
      rw [div_eq_mul_inv]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hu))
    have x2 : Real.exp (-(κ' / y)) ≤ Real.exp (-(min κ κ' * y⁻¹)) := by
      rw [div_eq_mul_inv]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hu))
    have x3 : Real.exp (-(min κ κ' * y⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hm.le hu
      linarith)
    have hE := (Real.exp_pos (-(min κ κ' * y⁻¹))).le
    have hp := pow_mul_exp_neg_le N hm hu
    have hE2 : Real.exp (-(min κ κ' / 2 * y⁻¹)) = Real.exp (-(min κ κ' / 2 / y)) := by
      rw [div_eq_mul_inv (min κ κ' / 2) y]
    have hsplit : f y * g y - (A * A').eval y⁻¹
        = (f y - A.eval y⁻¹) * (g y - A'.eval y⁻¹) + (f y - A.eval y⁻¹) * A'.eval y⁻¹
          + A.eval y⁻¹ * (g y - A'.eval y⁻¹) := by
      rw [Polynomial.eval_mul]
      ring
    have b1 : |f y - A.eval y⁻¹| ≤ K * Real.exp (-(min κ κ' * y⁻¹)) :=
      e1.trans (mul_le_mul_of_nonneg_left x1 hK)
    have b2 : |g y - A'.eval y⁻¹| ≤ K' * Real.exp (-(min κ κ' * y⁻¹)) :=
      e2.trans (mul_le_mul_of_nonneg_left x2 hK')
    have hPN : 0 ≤ C * y⁻¹ ^ N := mul_nonneg hC (pow_nonneg hu N)
    have t1 : |(f y - A.eval y⁻¹) * (g y - A'.eval y⁻¹)| ≤ K * K' * Real.exp (-(min κ κ' * y⁻¹)) := by
      rw [abs_mul]
      calc |f y - A.eval y⁻¹| * |g y - A'.eval y⁻¹|
          ≤ (K * Real.exp (-(min κ κ' * y⁻¹))) * (K' * Real.exp (-(min κ κ' * y⁻¹))) :=
            mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        _ = K * K' * Real.exp (-(min κ κ' * y⁻¹)) * Real.exp (-(min κ κ' * y⁻¹)) := by ring
        _ ≤ K * K' * Real.exp (-(min κ κ' * y⁻¹)) * 1 :=
            mul_le_mul_of_nonneg_left x3 (by positivity)
        _ = K * K' * Real.exp (-(min κ κ' * y⁻¹)) := by ring
    have t2 : |(f y - A.eval y⁻¹) * A'.eval y⁻¹| ≤ K * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹))) := by
      rw [abs_mul]
      calc |f y - A.eval y⁻¹| * |A'.eval y⁻¹| ≤ K * Real.exp (-(min κ κ' * y⁻¹)) * (C * y⁻¹ ^ N) :=
            mul_le_mul b1 a2 (abs_nonneg _) (by positivity)
        _ = K * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹))) := by ring
    have t3 : |A.eval y⁻¹ * (g y - A'.eval y⁻¹)| ≤ K' * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹))) := by
      rw [abs_mul]
      calc |A.eval y⁻¹| * |g y - A'.eval y⁻¹| ≤ C * y⁻¹ ^ N * (K' * Real.exp (-(min κ κ' * y⁻¹))) :=
            mul_le_mul a1 b2 (abs_nonneg _) hPN
        _ = K' * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹))) := by ring
    have t4 : Real.exp (-(min κ κ' * y⁻¹)) ≤ Real.exp (-(min κ κ' / 2 * y⁻¹)) := by
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm.le hu
      nlinarith
    have hp' : y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹))
        ≤ (2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹)) := hp
    rw [hsplit, ← hE2]
    have hE3 := (Real.exp_pos (-(min κ κ' / 2 * y⁻¹))).le
    have s1 := abs_add_le ((f y - A.eval y⁻¹) * (g y - A'.eval y⁻¹) + (f y - A.eval y⁻¹) * A'.eval y⁻¹)
      (A.eval y⁻¹ * (g y - A'.eval y⁻¹))
    have s2 := abs_add_le ((f y - A.eval y⁻¹) * (g y - A'.eval y⁻¹)) ((f y - A.eval y⁻¹) * A'.eval y⁻¹)
    have u1 : K * K' * Real.exp (-(min κ κ' * y⁻¹)) ≤ K * K' * Real.exp (-(min κ κ' / 2 * y⁻¹)) :=
      mul_le_mul_of_nonneg_left t4 (by positivity)
    have u2 : K * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹)))
        ≤ K * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    have u3 : K' * C * (y⁻¹ ^ N * Real.exp (-(min κ κ' * y⁻¹)))
        ≤ K' * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹))) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    have v : (K * K' + (K + K') * C * ((2 / min κ κ') ^ N * N.factorial)) * Real.exp (-(min κ κ' / 2 * y⁻¹))
        = K * K' * Real.exp (-(min κ κ' / 2 * y⁻¹))
          + K * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹)))
          + K' * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y⁻¹))) := by ring
    linarith
  · have hy0 : 0 ≤ y := by linarith
    have e1 := hf1 y hy
    have e2 := hg1 y hy
    have a1 := hB y hy
    have a2 := hB' y hy
    have x1 : Real.exp (-(κ * y)) ≤ Real.exp (-(min κ κ' * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hy0))
    have x2 : Real.exp (-(κ' * y)) ≤ Real.exp (-(min κ κ' * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hy0))
    have x3 : Real.exp (-(min κ κ' * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_nonneg hm.le hy0
      linarith)
    have hp := pow_mul_exp_neg_le N hm hy0
    have hsplit : f y * g y - (B * B').eval y
        = (f y - B.eval y) * (g y - B'.eval y) + (f y - B.eval y) * B'.eval y + B.eval y * (g y - B'.eval y) := by
      rw [Polynomial.eval_mul]
      ring
    have b1 : |f y - B.eval y| ≤ K * Real.exp (-(min κ κ' * y)) := e1.trans (mul_le_mul_of_nonneg_left x1 hK)
    have b2 : |g y - B'.eval y| ≤ K' * Real.exp (-(min κ κ' * y)) := e2.trans (mul_le_mul_of_nonneg_left x2 hK')
    have hPN : 0 ≤ C * y ^ N := mul_nonneg hC (pow_nonneg hy0 N)
    have t1 : |(f y - B.eval y) * (g y - B'.eval y)| ≤ K * K' * Real.exp (-(min κ κ' * y)) := by
      rw [abs_mul]
      calc |f y - B.eval y| * |g y - B'.eval y|
          ≤ (K * Real.exp (-(min κ κ' * y))) * (K' * Real.exp (-(min κ κ' * y))) :=
            mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
        _ = K * K' * Real.exp (-(min κ κ' * y)) * Real.exp (-(min κ κ' * y)) := by ring
        _ ≤ K * K' * Real.exp (-(min κ κ' * y)) * 1 := mul_le_mul_of_nonneg_left x3 (by positivity)
        _ = K * K' * Real.exp (-(min κ κ' * y)) := by ring
    have t2 : |(f y - B.eval y) * B'.eval y| ≤ K * C * (y ^ N * Real.exp (-(min κ κ' * y))) := by
      rw [abs_mul]
      calc |f y - B.eval y| * |B'.eval y| ≤ K * Real.exp (-(min κ κ' * y)) * (C * y ^ N) :=
            mul_le_mul b1 a2 (abs_nonneg _) (by positivity)
        _ = K * C * (y ^ N * Real.exp (-(min κ κ' * y))) := by ring
    have t3 : |B.eval y * (g y - B'.eval y)| ≤ K' * C * (y ^ N * Real.exp (-(min κ κ' * y))) := by
      rw [abs_mul]
      calc |B.eval y| * |g y - B'.eval y| ≤ C * y ^ N * (K' * Real.exp (-(min κ κ' * y))) :=
            mul_le_mul a1 b2 (abs_nonneg _) hPN
        _ = K' * C * (y ^ N * Real.exp (-(min κ κ' * y))) := by ring
    have t4 : Real.exp (-(min κ κ' * y)) ≤ Real.exp (-(min κ κ' / 2 * y)) := by
      apply Real.exp_le_exp.mpr
      have := mul_nonneg hm.le hy0
      nlinarith
    rw [hsplit]
    have s1 := abs_add_le ((f y - B.eval y) * (g y - B'.eval y) + (f y - B.eval y) * B'.eval y)
      (B.eval y * (g y - B'.eval y))
    have s2 := abs_add_le ((f y - B.eval y) * (g y - B'.eval y)) ((f y - B.eval y) * B'.eval y)
    have u1 : K * K' * Real.exp (-(min κ κ' * y)) ≤ K * K' * Real.exp (-(min κ κ' / 2 * y)) :=
      mul_le_mul_of_nonneg_left t4 (by positivity)
    have u2 : K * C * (y ^ N * Real.exp (-(min κ κ' * y)))
        ≤ K * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y))) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    have u3 : K' * C * (y ^ N * Real.exp (-(min κ κ' * y)))
        ≤ K' * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y))) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    have v : (K * K' + (K + K') * C * ((2 / min κ κ') ^ N * N.factorial)) * Real.exp (-(min κ κ' / 2 * y))
        = K * K' * Real.exp (-(min κ κ' / 2 * y))
          + K * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y)))
          + K' * C * ((2 / min κ κ') ^ N * N.factorial * Real.exp (-(min κ κ' / 2 * y))) := by ring
    linarith

/-! ### The constant term of the regularised primitive -/

theorem abs_czero_le {f : ℝ → ℝ} {A B : Polynomial ℝ} {K κ : ℝ} (hf : IsPPc f A B K κ) :
    |czero f A B| ≤ K / κ + |(intB B).eval 1| + |(intA A).eval 1| + K := by
  have hf' : IsPP f A B := hf.isPP
  obtain ⟨hc, hK, hκ, h0, hinf⟩ := hf
  have hI : IntegrableOn (fun t => K * Real.exp (-κ * t)) (Ioi 1) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 1 hκ) K
  have hb1 : |∫ t in Ioi 1, rinf f B t| ≤ K / κ := by
    have hb : ‖∫ t in Ioi 1, rinf f B t‖ ≤ ∫ t in Ioi 1, K * Real.exp (-κ * t) := by
      refine norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
      simp only [Real.norm_eq_abs, neg_mul]
      exact hinf t (le_of_lt ht)
    have hval : ∫ t in Ioi 1, K * Real.exp (-κ * t) = K / κ * Real.exp (-(κ * 1)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (a := -κ) (by linarith) 1, neg_div_neg_eq, neg_mul]
      ring
    rw [Real.norm_eq_abs, hval] at hb
    have he : Real.exp (-(κ * 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hKk : 0 ≤ K / κ := div_nonneg hK hκ.le
    calc |∫ t in Ioi 1, rinf f B t| ≤ K / κ * Real.exp (-(κ * 1)) := hb
      _ ≤ K / κ * 1 := mul_le_mul_of_nonneg_left he hKk
      _ = K / κ := mul_one _
  have hb2 : |∫ t in (0 : ℝ)..1, rzero f A t| ≤ K := by
    have hb : ‖∫ t in (0 : ℝ)..1, rzero f A t‖ ≤ K * |(1 : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      refine (h0 t ht.1 ht.2).trans ?_
      have he : Real.exp (-(κ / t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := div_pos hκ ht.1
        linarith)
      exact mul_le_of_le_one_right hK he
    rw [Real.norm_eq_abs] at hb
    simpa using hb
  unfold czero cinf
  have s1 := abs_add_le ((∫ t in Ioi 1, rinf f B t) - (intB B).eval 1 - (intA A).eval 1)
    (∫ t in (0 : ℝ)..1, rzero f A t)
  have s2 := abs_sub ((∫ t in Ioi 1, rinf f B t) - (intB B).eval 1) ((intA A).eval 1)
  have s3 := abs_sub (∫ t in Ioi 1, rinf f B t) ((intB B).eval 1)
  linarith

end Tower.C6
