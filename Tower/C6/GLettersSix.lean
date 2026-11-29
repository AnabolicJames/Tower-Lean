import Mathlib
import Tower.C6.GTwoSigma
import Tower.RV6.C4
import Tower.RV6.ModAxis
import Tower.RV6.QSeries
import Tower.RV6.EisAxis
import Tower.RV6.Fricke6

/-!
# The Gram rung, step G4: the letters `P` and `g₄` as line letters at `t = 1/6`

* `sum_cos_div`: `Σ_{j<d} cos(2π(m+1)j/d) = d·[d ∣ m+1]` (a geometric sum of a power of `e^{2πi/d}`);
* `lc_distribution`: `Σ_{j<d} lc_k(j/d, y) = d·lc_k(0, d y)`;
* `tsum_sig_eq_lc`: `Σ_n σ_k(n+1) e^{-2π(n+1)y} = lc_{k+1}(0, y)` (Mathlib's `tsum_prod_pow_eq_tsum_sigma`), so
  `E₂(iy) = 1 - 24 lc₂(0,y)` and `E₄(iy) = 1 + 240 lc₄(0,y)`;
* **`Pax_eq_lc`**: `P(iy) = 4 - 48 (lc₂(1/6, y) + lc₂(1/2, y))`;
* **`g4_eq_lc`**: `g₄(iy) = 96 lc₄(1/6, y) - 96 lc₄(1/3, y) + 32 lc₄(1/2, y) - 32 lc₄(0, y)`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-! ## Characters of `ℤ/d` -/

/-- `Σ_{j<d} cos(2π(m+1)j/d) = d` if `d ∣ m+1` and `0` otherwise. -/
theorem sum_cos_div {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ∑ j ∈ Finset.range d, Real.cos (2 * π * ((m : ℝ) + 1) * ((j : ℝ) / d)) = if d ∣ m + 1 then (d : ℝ) else 0 := by
  have hω := Complex.isPrimitiveRoot_exp d hd.ne'
  set ω : ℂ := Complex.exp (2 * π * Complex.I / d) with hωdef
  have hterm : ∀ j : ℕ, ((ω ^ (m + 1)) ^ j).re = Real.cos (2 * π * ((m : ℝ) + 1) * ((j : ℝ) / d)) := by
    intro j
    rw [← pow_mul, hωdef, ← Complex.exp_nat_mul]
    rw [show (((m + 1) * j : ℕ) : ℂ) * (2 * π * Complex.I / d)
        = ((2 * π * ((m : ℝ) + 1) * ((j : ℝ) / d) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  have hsum : ∑ j ∈ Finset.range d, Real.cos (2 * π * ((m : ℝ) + 1) * ((j : ℝ) / d))
      = (∑ j ∈ Finset.range d, (ω ^ (m + 1)) ^ j).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl (fun j _ => (hterm j).symm)
  rw [hsum]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd (m + 1)).mpr h]
    simp
  · have h1 : ω ^ (m + 1) ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd (m + 1)).mp h')
    have h2 : (ω ^ (m + 1)) ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, Complex.zero_re]

/-! ## Symmetry and the distribution relation -/

theorem lc_one_sub (k : ℕ) (x y : ℝ) : lc k (1 - x) y = lc k x y := by
  unfold lc
  refine tsum_congr (fun p => ?_)
  rw [show 2 * π * ((p.1 : ℝ) + 1) * (1 - x) = ((p.1 + 1 : ℕ) : ℝ) * (2 * π) - 2 * π * ((p.1 : ℝ) + 1) * x by
    push_cast; ring, Real.cos_nat_mul_two_pi_sub]

/-- **The distribution relation**: `Σ_{j<d} lc_k(j/d, y) = d·lc_k(0, d y)`. -/
theorem lc_distribution (k : ℕ) {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 0 < y) :
    ∑ j ∈ Finset.range d, lc k ((j : ℝ) / d) y = d * lc k 0 (d * y) := by
  have hsw : ∑ j ∈ Finset.range d, lc k ((j : ℝ) / d) y
      = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p
          * ∑ j ∈ Finset.range d, Real.cos (2 * π * ((p.1 : ℝ) + 1) * ((j : ℝ) / d)) := by
    unfold lc
    rw [← Summable.tsum_finsetSum (s := Finset.range d)
      (fun (j : ℕ) _ => summable_lc_term (k - 1) hy ((j : ℝ) / d))]
    refine tsum_congr (fun p => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hsw]
  simp only [sum_cos_div hd]
  have hinj : Function.Injective (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h1)) h2
  have hsupp : Function.support
      (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p * (if d ∣ p.1 + 1 then (d : ℝ) else 0))
      ⊆ Set.range (fun c : ℕ × ℕ => (d * c.1 + (d - 1), c.2)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases h : d ∣ p.1 + 1
    · obtain ⟨c, hc⟩ := h
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, mul_zero] at hc
          omega
        · exact h0
      refine ⟨(c - 1, p.2), Prod.ext ?_ rfl⟩
      show d * (c - 1) + (d - 1) = p.1
      have h4 : d * (c - 1) + d = d * c := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc1]
      omega
    · exfalso
      exact hp (by simp [h])
  rw [← hinj.tsum_eq hsupp]
  unfold lc
  rw [← tsum_mul_left]
  refine tsum_congr (fun c => ?_)
  have hdiv : d ∣ d * c.1 + (d - 1) + 1 := ⟨c.1 + 1, by
    have := Nat.sub_add_cancel (show 1 ≤ d by omega)
    rw [Nat.mul_add, mul_one]
    omega⟩
  have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have hcast : ((d * c.1 + (d - 1) : ℕ) : ℝ) + 1 = (d : ℝ) * ((c.1 : ℝ) + 1) := by
    push_cast [h1]
    ring
  unfold ew
  dsimp only
  rw [if_pos hdiv, hcast, mul_zero, Real.cos_zero,
    show 2 * π * ((d : ℝ) * ((c.1 : ℝ) + 1)) * ((c.2 : ℝ) + 1) * y
      = 2 * π * ((c.1 : ℝ) + 1) * ((c.2 : ℝ) + 1) * ((d : ℝ) * y) by ring]
  ring

/-! ## The Eisenstein series as line letters at `x = 0` -/

/-- `Σ_n σ_k(n+1) e^{-2π(n+1)y} = lc_{k+1}(0, y)`. -/
theorem tsum_sig_eq_lc (k : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑' n : ℕ, RV6.sig k (n + 1) * Real.exp (-(2 * π * ((n + 1 : ℕ) : ℝ) * y)) = lc (k + 1) 0 y := by
  have hr0 : 0 ≤ Real.exp (-(2 * π * y)) := (Real.exp_pos _).le
  have hr1 : ‖Real.exp (-(2 * π * y))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact RV6.exp_axis_lt_one hy
  have hM := tsum_prod_pow_eq_tsum_sigma k hr1
  have h1 : ∑' e : ℕ+, ((ArithmeticFunction.sigma k e : ℕ) : ℝ) * Real.exp (-(2 * π * y)) ^ (e : ℕ)
      = ∑' n : ℕ, RV6.sig k (n + 1) * Real.exp (-(2 * π * ((n + 1 : ℕ) : ℝ) * y)) := by
    rw [tsum_pnat_eq_tsum_succ
      (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℝ) * Real.exp (-(2 * π * y)) ^ n)]
    refine tsum_congr (fun n => ?_)
    rw [← RV6.exp_nat_axis y (n + 1)]
    simp [RV6.sig, ArithmeticFunction.sigma_apply]
  have hin : ∀ d : ℕ, ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ k * Real.exp (-(2 * π * y)) ^ ((d + 1) * (c : ℕ))
      = ∑' c : ℕ, ((c : ℝ) + 1) ^ k * Real.exp (-(2 * π * ((d : ℝ) + 1) * ((c : ℝ) + 1) * y)) := by
    intro d
    rw [tsum_pnat_eq_tsum_succ (f := fun c : ℕ => ((c : ℝ)) ^ k * Real.exp (-(2 * π * y)) ^ ((d + 1) * c))]
    refine tsum_congr (fun c => ?_)
    rw [← RV6.exp_nat_axis y ((d + 1) * (c + 1))]
    push_cast
    first
      | (ring_nf; done)
      | (congr 2; ring)
  have h2 : ∑' d : ℕ+, ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ k * Real.exp (-(2 * π * y)) ^ ((d : ℕ) * (c : ℕ))
      = lc (k + 1) 0 y := by
    rw [tsum_pnat_eq_tsum_succ
      (f := fun d : ℕ => ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ k * Real.exp (-(2 * π * y)) ^ (d * (c : ℕ))),
      tsum_congr hin, lc_succ, (summable_lc_term k hy 0).tsum_prod]
    refine tsum_congr (fun d => tsum_congr (fun c => ?_))
    unfold ew
    dsimp only
    simp only [mul_zero, Real.cos_zero, mul_one]
  calc ∑' n : ℕ, RV6.sig k (n + 1) * Real.exp (-(2 * π * ((n + 1 : ℕ) : ℝ) * y))
      = ∑' e : ℕ+, ((ArithmeticFunction.sigma k e : ℕ) : ℝ) * Real.exp (-(2 * π * y)) ^ (e : ℕ) := h1.symm
    _ = ∑' d : ℕ+, ∑' c : ℕ+, ((c : ℕ) : ℝ) ^ k * Real.exp (-(2 * π * y)) ^ ((d : ℕ) * (c : ℕ)) := hM.symm
    _ = lc (k + 1) 0 y := h2

theorem E2im_eq_lc {y : ℝ} (hy : 0 < y) : RV6.E2im y = 1 - 24 * lc 2 0 y := by
  unfold RV6.E2im
  exact congrArg (fun t => 1 - 24 * t) (tsum_sig_eq_lc 1 hy)

theorem E4im_eq_lc {y : ℝ} (hy : 0 < y) : RV6.E4im y = 1 + 240 * lc 4 0 y := by
  unfold RV6.E4im
  exact congrArg (fun t => 1 + 240 * t) (tsum_sig_eq_lc 3 hy)

/-! ## The letters at `t = 1/6` -/

theorem lc_six_relations (k : ℕ) {y : ℝ} (hy : 0 < y) :
    lc k 0 y + lc k (1 / 2) y = 2 * lc k 0 (2 * y)
      ∧ lc k 0 y + 2 * lc k (1 / 3) y = 3 * lc k 0 (3 * y)
      ∧ lc k 0 y + 2 * lc k (1 / 6) y + 2 * lc k (1 / 3) y + lc k (1 / 2) y = 6 * lc k 0 (6 * y) := by
  have d2 := lc_distribution k (by norm_num : 0 < 2) hy
  have d3 := lc_distribution k (by norm_num : 0 < 3) hy
  have d6 := lc_distribution k (by norm_num : 0 < 6) hy
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_div] at d2 d3 d6
  have s23 : lc k (2 / 3) y = lc k (1 / 3) y := by
    rw [show (2 : ℝ) / 3 = 1 - 1 / 3 by norm_num, lc_one_sub]
  have s26 : lc k (2 / 6) y = lc k (1 / 3) y := by norm_num
  have s36 : lc k (3 / 6) y = lc k (1 / 2) y := by norm_num
  have s46 : lc k (4 / 6) y = lc k (1 / 3) y := by
    rw [show (4 : ℝ) / 6 = 1 - 1 / 3 by norm_num, lc_one_sub]
  have s56 : lc k (5 / 6) y = lc k (1 / 6) y := by
    rw [show (5 : ℝ) / 6 = 1 - 1 / 6 by norm_num, lc_one_sub]
  refine ⟨d2, ?_, ?_⟩
  · linear_combination d3 - s23
  · linear_combination d6 - s26 - s36 - s46 - s56

/-- **`P(iy) = 4 - 48 (lc₂(1/6, y) + lc₂(1/2, y))`**. -/
theorem Pax_eq_lc {y : ℝ} (hy : 0 < y) :
    RV6.Pax y = 4 - 48 * (lc 2 (1 / 6) y + lc 2 (1 / 2) y) := by
  obtain ⟨d2, d3, d6⟩ := lc_six_relations 2 hy
  unfold RV6.Pax
  rw [E2im_eq_lc hy, E2im_eq_lc (by positivity : (0 : ℝ) < 2 * y), E2im_eq_lc (by positivity : (0 : ℝ) < 3 * y),
    E2im_eq_lc (by positivity : (0 : ℝ) < 6 * y)]
  linear_combination 24 * d2 - 24 * d3 + 24 * d6

/-- **`g₄(iy) = 96 lc₄(1/6, y) - 96 lc₄(1/3, y) + 32 lc₄(1/2, y) - 32 lc₄(0, y)`**. -/
theorem g4_eq_lc {y : ℝ} (hy : 0 < y) :
    RV6.g4 y = 96 * lc 4 (1 / 6) y - 96 * lc 4 (1 / 3) y + 32 * lc 4 (1 / 2) y - 32 * lc 4 0 y := by
  obtain ⟨d2, d3, d6⟩ := lc_six_relations 4 hy
  rw [RV6.g4_eq_g4E hy]
  unfold RV6.g4E
  rw [E4im_eq_lc hy, E4im_eq_lc (by positivity : (0 : ℝ) < 2 * y), E4im_eq_lc (by positivity : (0 : ℝ) < 3 * y),
    E4im_eq_lc (by positivity : (0 : ℝ) < 6 * y)]
  linear_combination 16 * d2 + 96 * d3 - 48 * d6

end Tower.C6
