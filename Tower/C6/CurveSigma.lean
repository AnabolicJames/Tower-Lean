import Mathlib
import Tower.C6.CurveBot

/-!
# The Gram rung, step 7 (part 5): the `x`-derivative of the σ-map; rates, degrees, `LDx`

Rates and degrees of pure-power data can be weakened (`PPB.mono_rate`, `PPB.mono_deg`), every `IsPP` function has such data
(`IsPP.exists_PPB`), so curves of letters can be brought to a common rate and degree: `LDx t F dF` (some rate, some degree) and
the Leibniz rule `RI3_hasDerivAt'`.  The series `dS`, `dC` are continuous in `y` (`continuousOn_dS`, `continuousOn_dC`), and the
`x`-derivative of the σ-map gives their expansion at `0`:
`-2 dS_{k-1}(x, y) = (-1)^{k/2} y^{-k} (B_{k-1}(x) - twrx(x, 1/y) + twrx(1 - x, 1/y))` for even `k` (`dsigma_even`), and
`-2 dC_{k-1}(x, y) = (-1)^{(k-1)/2} y^{-k} (B_{k-1}(x) - twrx(x, 1/y) - twrx(1 - x, 1/y))` for odd `k` (`dsigma_odd`).
`ppb_of_bounds` is the quantitative form of `isPP_of_bounds`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Rates and degrees -/

theorem PPB.mono_rate {f : ℝ → ℝ} {A B : Polynomial ℝ} {E κ κ' : ℝ} {N : ℕ} (h : PPB f A B E κ N) (hκ' : 0 < κ')
    (hle : κ' ≤ κ) : PPB f A B E κ' N := by
  obtain ⟨hc, hE, hκ, h0, hinf, hrest⟩ := h
  refine ⟨hc, hE, hκ', fun y hy hy1 => ?_, fun y hy => ?_, hrest⟩
  · refine (h0 y hy hy1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hE)
    exact div_le_div_of_nonneg_right hle hy.le
  · refine (hinf y hy).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hE)
    exact mul_le_mul_of_nonneg_right hle (by linarith)

theorem PPB.mono_deg {f : ℝ → ℝ} {A B : Polynomial ℝ} {E κ : ℝ} {N N' : ℕ} (h : PPB f A B E κ N) (hN : N ≤ N') :
    PPB f A B E κ N' := by
  obtain ⟨hc, hE, hκ, h0, hinf, hdA, hdB, hcA, hcB⟩ := h
  exact ⟨hc, hE, hκ, h0, hinf, hdA.trans hN, hdB.trans hN, hcA, hcB⟩

theorem coeff_abs_le_sum (P : Polynomial ℝ) (j : ℕ) : |P.coeff j| ≤ ∑ i ∈ P.support, |P.coeff i| := by
  by_cases hj : j ∈ P.support
  · exact Finset.single_le_sum (f := fun i => |P.coeff i|) (fun i _ => abs_nonneg _) hj
  · rw [Polynomial.notMem_support_iff.mp hj, abs_zero]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem IsPP.exists_PPB {f : ℝ → ℝ} {A B : Polynomial ℝ} (h : IsPP f A B) : ∃ E κ N, PPB f A B E κ N := by
  obtain ⟨hc, K, κ, hK, hκ, h0, hinf⟩ := h
  have hSA : 0 ≤ ∑ i ∈ A.support, |A.coeff i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hSB : 0 ≤ ∑ i ∈ B.support, |B.coeff i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨K + (∑ i ∈ A.support, |A.coeff i| + ∑ i ∈ B.support, |B.coeff i|), κ, max A.natDegree B.natDegree, hc,
    by linarith, hκ, fun y hy hy1 => ?_, fun y hy => ?_, le_max_left _ _, le_max_right _ _, fun j => ?_,
    fun j => ?_⟩
  · exact (h0 y hy hy1).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact (hinf y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have h1 := coeff_abs_le_sum A j
    linarith
  · have h1 := coeff_abs_le_sum B j
    linarith

theorem LB.rate_pos {f : ℝ → ℝ} {E κ : ℝ} {N : ℕ} (h : LB f E κ N) : 0 < κ := by
  obtain ⟨A, B, hp, -, -⟩ := h
  exact hp.2.2.1

theorem LB.mono_rate {f : ℝ → ℝ} {E κ κ' : ℝ} {N : ℕ} (h : LB f E κ N) (hκ' : 0 < κ') (hle : κ' ≤ κ) :
    LB f E κ' N := by
  obtain ⟨A, B, hp, h0, h1⟩ := h
  exact ⟨A, B, hp.mono_rate hκ' hle, h0, h1⟩

theorem LB.mono_deg {f : ℝ → ℝ} {E κ : ℝ} {N N' : ℕ} (h : LB f E κ N) (hN : N ≤ N') : LB f E κ N' := by
  obtain ⟨A, B, hp, h0, h1⟩ := h
  exact ⟨A, B, hp.mono_deg hN, h0, h1⟩

theorem IsLetter.exists_LB {f : ℝ → ℝ} (h : IsLetter f) : ∃ E κ N, LB f E κ N := by
  obtain ⟨A, B, hp, h0, h1⟩ := h
  obtain ⟨E, κ, N, hppb⟩ := hp.exists_PPB
  exact ⟨E, κ, N, A, B, hppb, h0, h1⟩

theorem ppb_zero {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 < κ) (N : ℕ) : PPB (fun _ => (0 : ℝ)) 0 0 E κ N := by
  refine ⟨continuousOn_const, hE, hκ, fun y _ _ => ?_, fun y _ => ?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp only [Polynomial.eval_zero, sub_zero, abs_zero]
    exact mul_nonneg hE (Real.exp_pos _).le
  · simp only [Polynomial.eval_zero, sub_zero, abs_zero]
    exact mul_nonneg hE (Real.exp_pos _).le
  · rw [Polynomial.natDegree_zero]
    exact Nat.zero_le N
  · rw [Polynomial.natDegree_zero]
    exact Nat.zero_le N
  · rw [Polynomial.coeff_zero, abs_zero]
    exact hE
  · rw [Polynomial.coeff_zero, abs_zero]
    exact hE

theorem lb_zero {E κ : ℝ} (hE : 0 ≤ E) (hκ : 0 < κ) (N : ℕ) : LB (fun _ => (0 : ℝ)) E κ N :=
  ⟨0, 0, ppb_zero hE hκ N, Polynomial.coeff_zero 0, Polynomial.coeff_zero 1⟩

theorem LD.rate_pos {t κ : ℝ} {N : ℕ} {F : ℝ → ℝ → ℝ} {dF : ℝ → ℝ} (h : LD t F dF κ N) : 0 < κ := by
  obtain ⟨δ, E, -, -, hF, -, -⟩ := h
  exact hF.rate_pos

theorem LD.mono {t κ κ' : ℝ} {N N' : ℕ} {F : ℝ → ℝ → ℝ} {dF : ℝ → ℝ} (h : LD t F dF κ N) (hκ' : 0 < κ')
    (hle : κ' ≤ κ) (hN : N ≤ N') : LD t F dF κ' N' := by
  obtain ⟨δ, E, hδ, hδ1, hF, hdF, hρ⟩ := h
  exact ⟨δ, E, hδ, hδ1, (hF.mono_rate hκ' hle).mono_deg hN, (hdF.mono_rate hκ' hle).mono_deg hN,
    fun s hs => ((hρ s hs).mono_rate hκ' hle).mono_deg hN⟩

/-- A curve of letters differentiable in size at `t`, for some rate and some degree. -/
def LDx (t : ℝ) (F : ℝ → ℝ → ℝ) (dF : ℝ → ℝ) : Prop := ∃ (κ : ℝ) (N : ℕ), LD t F dF κ N

/-- The Leibniz rule for a regularised word along `LDx` curves. -/
theorem RI3_hasDerivAt' {t : ℝ} {F G H : ℝ → ℝ → ℝ} {dF dG dH : ℝ → ℝ} (hF : LDx t F dF) (hG : LDx t G dG)
    (hH : LDx t H dH) :
    HasDerivAt (fun s => RI3 (F s) (G s) (H s))
      (RI3 dF (G t) (H t) + RI3 (F t) dG (H t) + RI3 (F t) (G t) dH) t := by
  obtain ⟨κ1, N1, h1⟩ := hF
  obtain ⟨κ2, N2, h2⟩ := hG
  obtain ⟨κ3, N3, h3⟩ := hH
  have hκ : 0 < min κ1 (min κ2 κ3) := lt_min h1.rate_pos (lt_min h2.rate_pos h3.rate_pos)
  exact RI3_hasDerivAt (h1.mono hκ (min_le_left _ _) (le_max_left N1 (max N2 N3)))
    (h2.mono hκ ((min_le_right _ _).trans (min_le_left _ _)) ((le_max_left N2 N3).trans (le_max_right N1 _)))
    (h3.mono hκ ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right N2 N3).trans (le_max_right N1 _)))

/-- A constant curve of letters. -/
theorem ldx_const {f : ℝ → ℝ} (hf : IsLetter f) (t : ℝ) : LDx t (fun _ => f) (fun _ => 0) := by
  obtain ⟨E, κ, N, hLB⟩ := hf.exists_LB
  have hE := hLB.nonneg
  have hκ := hLB.rate_pos
  refine ⟨κ, N, 1, E, one_pos, le_rfl, hLB, lb_zero hE hκ N, fun s _ => ?_⟩
  exact (lb_zero (mul_nonneg hE (pow_nonneg (abs_nonneg _) 2)) hκ N).congr (fun y _ => by simp)

/-! ### Continuity of `dS`, `dC` in `y` -/

theorem continuous_ew (p : ℕ × ℕ) : Continuous (fun y : ℝ => ew y p) :=
  continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_ew p y).continuousAt)

theorem continuousOn_dS (k : ℕ) (x : ℝ) : ContinuousOn (fun y => dS k x y) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0 : ℝ) < y0 := hy0
  have hy2 : 0 < y0 / 2 := by linarith
  have hu := (summable_mn 1 k hy2).mul_left (2 * π)
  have hcont : ContinuousOn (fun y => ∑' p : ℕ × ℕ, -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) (Ioi (y0 / 2)) := by
    refine continuousOn_tsum
      (f := fun (p : ℕ × ℕ) (y : ℝ) => -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (fun p => (continuous_const.mul (continuous_ew p)).continuousOn) hu (fun p y hy => ?_)
    refine (dS_term_le k x y p).trans ?_
    have hy' : y0 / 2 ≤ y := le_of_lt hy
    have h1 := ew_anti hy' p
    have hA : 0 ≤ ((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k := by positivity
    have h2π : (0 : ℝ) ≤ 2 * π := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA) h2π
  have hat : ContinuousAt (fun y => ∑' p : ℕ × ℕ, -(2 * π) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) y0 :=
    hcont.continuousAt (Ioi_mem_nhds (by linarith))
  exact hat.continuousWithinAt

theorem continuousOn_dC (k : ℕ) (x : ℝ) : ContinuousOn (fun y => dC k x y) (Ioi 0) := by
  intro y0 hy0
  have hy0' : (0 : ℝ) < y0 := hy0
  have hy2 : 0 < y0 / 2 := by linarith
  have hu := (summable_mn 1 k hy2).mul_left (2 * π)
  have hcont : ContinuousOn (fun y => ∑' p : ℕ × ℕ, 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) (Ioi (y0 / 2)) := by
    refine continuousOn_tsum
      (f := fun (p : ℕ × ℕ) (y : ℝ) => 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p)
      (fun p => (continuous_const.mul (continuous_ew p)).continuousOn) hu (fun p y hy => ?_)
    refine (dC_term_le k x y p).trans ?_
    have hy' : y0 / 2 ≤ y := le_of_lt hy
    have h1 := ew_anti hy' p
    have hA : 0 ≤ ((p.1 : ℝ) + 1) ^ 1 * ((p.2 : ℝ) + 1) ^ k := by positivity
    have h2π : (0 : ℝ) ≤ 2 * π := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA) h2π
  have hat : ContinuousAt (fun y => ∑' p : ℕ × ℕ, 2 * π * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ k) * Real.cos (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p) y0 :=
    hcont.continuousAt (Ioi_mem_nhds (by linarith))
  exact hat.continuousWithinAt

/-! ### The `x`-derivative of the σ-map -/

theorem hasDerivAt_bernoulliFun_div {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun x => bernoulliFun k x / k) (bernoulliFun (k - 1) x) x := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := (hasDerivAt_bernoulliFun k x).div_const (k : ℝ)
  have e : (k : ℝ) * bernoulliFun (k - 1) x / k = bernoulliFun (k - 1) x := by
    rw [mul_comm, mul_div_assoc, div_self hkR, mul_one]
  rwa [e] at h

theorem hasDerivAt_hT_x (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun x => hT k x Y) (twrx 0 (k - 1) x Y) x := by
  have e : (fun x => hT k x Y) = fun x => twr 0 (k - 1) x Y := funext (fun x => hT_eq_tw k x Y)
  rw [e]
  exact hasDerivAt_tw 0 (k - 1) hx0 hx1 hY

theorem hasDerivAt_hT_one_sub (k : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun x => hT k (1 - x) Y) (twrx 0 (k - 1) (1 - x) Y * (-1)) x := by
  have h := hasDerivAt_hT_x k (x := 1 - x) (by linarith) (by linarith) hY
  have hid : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  exact HasDerivAt.comp x h hid

theorem dsigma_even {k : ℕ} (hk : 2 ≤ k) (he : Even k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ}
    (hy : 0 < y) :
    -2 * dS (k - 1) x y = (-1) ^ (k / 2) / y ^ k
      * (bernoulliFun (k - 1) x - twrx 0 (k - 1) x (1 / y) + twrx 0 (k - 1) (1 - x) (1 / y)) := by
  have hY : 0 < 1 / y := one_div_pos.mpr hy
  have hk1 : k - 1 + 1 = k := by omega
  have hL : HasDerivAt (fun x => (bernoulli k : ℝ) / k - 2 * lc k x y) (-(2 * dS (k - 1) x y)) x := by
    have h := hasDerivAt_lc_x (k - 1) hy x
    rw [hk1] at h
    exact (h.const_mul 2).const_sub _
  have hR := (((hasDerivAt_bernoulliFun_div (by omega : 1 ≤ k) x).fun_sub
    (hasDerivAt_hT_x k hx0 hx1 hY)).fun_sub (hasDerivAt_hT_one_sub k hx0 hx1 hY)).const_mul
    ((-1 : ℝ) ^ (k / 2) / y ^ k)
  have hev : (fun x => (bernoulli k : ℝ) / k - 2 * lc k x y) =ᶠ[𝓝 x] fun x => (-1 : ℝ) ^ (k / 2) / y ^ k
      * (bernoulliFun k x / k - hT k x (1 / y) - hT k (1 - x) (1 / y)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with x' hx'
    exact sigma_map_even_two_le hk he hx'.1 hx'.2 hy
  have h := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [show -2 * dS (k - 1) x y = -(2 * dS (k - 1) x y) by ring, h]
  ring

theorem dsigma_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ}
    (hy : 0 < y) :
    -2 * dC (k - 1) x y = (-1) ^ ((k - 1) / 2) / y ^ k
      * (bernoulliFun (k - 1) x - twrx 0 (k - 1) x (1 / y) - twrx 0 (k - 1) (1 - x) (1 / y)) := by
  have hY : 0 < 1 / y := one_div_pos.mpr hy
  have hk1 : k - 1 + 1 = k := by omega
  have hL : HasDerivAt (fun x => -2 * ls k x y) (-2 * dC (k - 1) x y) x := by
    have h := hasDerivAt_ls_x (k - 1) hy x
    rw [hk1] at h
    exact h.const_mul (-2)
  have hR := (((hasDerivAt_bernoulliFun_div (by omega : 1 ≤ k) x).fun_sub
    (hasDerivAt_hT_x k hx0 hx1 hY)).fun_add (hasDerivAt_hT_one_sub k hx0 hx1 hY)).const_mul
    ((-1 : ℝ) ^ ((k - 1) / 2) / y ^ k)
  have hev : (fun x => -2 * ls k x y) =ᶠ[𝓝 x] fun x => (-1 : ℝ) ^ ((k - 1) / 2) / y ^ k
      * (bernoulliFun k x / k - hT k x (1 / y) + hT k (1 - x) (1 / y)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with x' hx'
    exact sigma_map_odd hk ho hx'.1 hx'.2 hy
  have h := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [h]
  ring

/-! ### Quantitative pure-power data from bounds -/

/-- The quantitative form of `isPP_of_bounds`. -/
theorem ppb_of_bounds {f : ℝ → ℝ} {a b c d β : ℝ} {k : ℕ} (hc : ContinuousOn f (Ioi 0)) (hc0 : 0 ≤ c)
    (hd0 : 0 ≤ d) (hβ : 0 < β) (hβπ : β ≤ π)
    (h0 : ∀ y, 0 < y → y ≤ 1 → |f y - a * y⁻¹ ^ k| ≤ c * (y⁻¹ ^ k * Real.exp (-(β * y⁻¹))))
    (hinf : ∀ y, 1 ≤ y → |f y - b| ≤ d * Real.exp (-(π * y))) :
    PPB f (Polynomial.C a * Polynomial.X ^ k) (Polynomial.C b)
      (c * ((2 / β) ^ k * k.factorial) + d + |a| + |b|) (β / 2) k := by
  have hq : 0 ≤ c * ((2 / β) ^ k * k.factorial) :=
    mul_nonneg hc0 (mul_nonneg (pow_nonneg (div_pos two_pos hβ).le k) (Nat.cast_nonneg _))
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  refine ⟨hc, by linarith, half_pos hβ, fun y hy hy1 => ?_, fun y hy => ?_,
    Polynomial.natDegree_C_mul_X_pow_le a k, ?_, fun j => ?_, fun j => ?_⟩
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
    have h4 : (c * ((2 / β) ^ k * k.factorial) + d + |a| + |b|) * Real.exp (-(β / 2 / y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 / y)) + d * Real.exp (-(β / 2 / y))
          + |a| * Real.exp (-(β / 2 / y)) + |b| * Real.exp (-(β / 2 / y)) := by ring
    have h5 : 0 ≤ d * Real.exp (-(β / 2 / y)) := mul_nonneg hd0 hE
    have h6 : 0 ≤ |a| * Real.exp (-(β / 2 / y)) := mul_nonneg ha hE
    have h7 : 0 ≤ |b| * Real.exp (-(β / 2 / y)) := mul_nonneg hb hE
    linarith
  · have hy0 : 0 ≤ y := by linarith
    rw [Polynomial.eval_C]
    have h1 := hinf y hy
    have e1 : Real.exp (-(π * y)) ≤ Real.exp (-(β / 2 * y)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hy0))
    have hE := (Real.exp_pos (-(β / 2 * y))).le
    have h2 : d * Real.exp (-(π * y)) ≤ d * Real.exp (-(β / 2 * y)) := mul_le_mul_of_nonneg_left e1 hd0
    have h3 : (c * ((2 / β) ^ k * k.factorial) + d + |a| + |b|) * Real.exp (-(β / 2 * y))
        = c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) + d * Real.exp (-(β / 2 * y))
          + |a| * Real.exp (-(β / 2 * y)) + |b| * Real.exp (-(β / 2 * y)) := by ring
    have h4 : 0 ≤ c * ((2 / β) ^ k * k.factorial) * Real.exp (-(β / 2 * y)) := mul_nonneg hq hE
    have h6 : 0 ≤ |a| * Real.exp (-(β / 2 * y)) := mul_nonneg ha hE
    have h7 : 0 ≤ |b| * Real.exp (-(β / 2 * y)) := mul_nonneg hb hE
    linarith
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le k
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · linarith
    · rw [abs_zero]
      linarith
  · rw [Polynomial.coeff_C]
    split_ifs
    · linarith
    · rw [abs_zero]
      linarith

end Tower.C6
