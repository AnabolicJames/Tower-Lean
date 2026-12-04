import Mathlib
import Tower.C6.BoseWeight7

/-!
# Wave C6-L117: word 2, part 1 — the split and uniform letter bounds

The fL side of the anchor, word 2 `= 73728 RI₃(lE₂@t, lO₃@3t, lO₅@3t)` (design v3, A1/A2).

* `|ls_k(x,y)| ≤ hT_k(1,y)`, `|lO_k(x,y)| ≤ 2 hT_k(1,y)` for every `x`; `ls_k(1,y) = 0`; `x ↦ ls_k(x,y)` is continuous, so
  `lO_k(1-3s, y) → 0` (**`tendsto_lO_soft`**);
* `hT_k(1,Y) ≤ hT_k(1,u) e^{2πu} e^{-2πY}` (`Y ≥ u > 0`) and `|rp(lO_k x)(y)| ≤ hT_k(1,y)/π` (**`abs_rp_lO_le`**);
* **`RI3_eq_T1_zero`**: for `f` with `A_f = c X²` and `g, h` with `B = 0`,
  `RI₃(f,g,h) = ∫₀^∞ (f - c y^{-2}) rp(g rp h) - c M*(g rp h, 0)`; **`word2_split`** is its instance.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem abs_ls_le_hT (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : |ls k x y| ≤ hT k 1 y := by
  have hs1 := summable_absTerm k hy
  have hb : ∀ p : ℕ × ℕ, ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖
      ≤ ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by
    intro p
    rw [Real.norm_eq_abs]
    have h := abs_term_le (c := 1) (A := ((p.2 : ℝ) + 1) ^ (k - 1)) zero_le_one (by positivity)
      (Real.abs_sin_le_one (2 * π * ((p.1 : ℝ) + 1) * x)) (ew_pos y p).le
    calc |((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p|
        = |1 * ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p| := by
          rw [one_mul]
      _ ≤ 1 * ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := h
      _ = ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := by ring
  have hsn : Summable fun p : ℕ × ℕ =>
      ‖((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * x) * ew y p‖ :=
    hs1.of_nonneg_of_le (fun p => norm_nonneg _) hb
  have e : hT k 1 y = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * ew y p := rfl
  unfold ls
  rw [← Real.norm_eq_abs, e]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb hs1)

theorem abs_lO_le_hT (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) : |lO k x y| ≤ 2 * hT k 1 y := by
  unfold lO
  rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (abs_ls_le_hT k x hy) zero_le_two

theorem ls_one (k : ℕ) (y : ℝ) : ls k 1 y = 0 := by
  unfold ls
  have h : ∀ p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((p.1 : ℝ) + 1) * 1) * ew y p = 0 := by
    intro p
    have hs : Real.sin (2 * π * ((p.1 : ℝ) + 1) * 1) = 0 := by
      have h0 := Real.sin_nat_mul_pi (2 * (p.1 + 1))
      rw [← h0]
      congr 1
      push_cast
      ring
    rw [hs, mul_zero, zero_mul]
  simp only [h, tsum_zero]

theorem continuous_ls_x (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) : Continuous (fun x => ls k x y) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_ls_x j hy x).continuousAt)

/-- **The soft odd letter vanishes in the limit**: `lO_k(1 - 3s, y) → 0`. -/
theorem tendsto_lO_soft (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ => lO k (1 - 3 * s) y) (𝓝 0) (𝓝 0) := by
  have h1 : Continuous (fun s : ℝ => ls k (1 - 3 * s) y) :=
    (continuous_ls_x k hk hy).comp (by fun_prop : Continuous fun s : ℝ => 1 - 3 * s)
  have hc : Continuous (fun s : ℝ => lO k (1 - 3 * s) y) := by
    unfold lO
    exact continuous_const.mul h1
  have h := hc.tendsto 0
  have e : lO k (1 - 3 * 0) y = 0 := by
    unfold lO
    rw [mul_zero, sub_zero, ls_one, mul_zero]
  rwa [e] at h

theorem hT_one_le_shift (k : ℕ) {u Y : ℝ} (hu : 0 < u) (hY : u ≤ Y) :
    hT k 1 Y ≤ hT k 1 u * Real.exp (2 * π * u) * Real.exp (-(2 * π) * Y) := by
  have hs1 : Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * Y)) :=
    summable_absTerm k (lt_of_lt_of_le hu hY)
  have hs2 : Summable fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ (k - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * u)) :=
    summable_absTerm k hu
  rw [hT_one_eq, hT_one_eq, mul_assoc, ← tsum_mul_right]
  refine hs1.tsum_le_tsum (fun p => ?_) (hs2.mul_right _)
  have hm1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.1; linarith
  have hn1 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) p.2; linarith
  have hP : 0 ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) - 1 := by nlinarith
  have hPY : 0 ≤ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) - 1) * (Y - u) := mul_nonneg hP (by linarith)
  rw [mul_assoc (((p.2 : ℝ) + 1) ^ (k - 1)), ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg Real.pi_pos.le hPY]

/-- `|rp(lO_k x)(y)| ≤ hT_k(1,y)/π`. -/
theorem abs_rp_lO_le {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ}
    (hy : 0 < y) : |rp (lO k x) y| ≤ hT k 1 y / π := by
  have hf := isPP_lO hk ho hx0 hx1
  have hC : (Polynomial.C (0 : ℝ)) = 0 := map_zero _
  rw [hC] at hf
  have hpi := Real.pi_pos
  have ha : -(2 * π) < 0 := by linarith
  set C := hT k 1 y * Real.exp (2 * π * y) with hCdef
  have hg : IntegrableOn (fun z : ℝ => 2 * C * Real.exp (-(2 * π) * z)) (Ioi y) :=
    (integrableOn_exp_mul_Ioi ha y).const_mul _
  rw [hf.rp_eq_integral_Ioi hy, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg ?_).trans ?_
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun z hz => ?_)
    have hz' : y < z := hz
    have hz0 : 0 < z := lt_trans hy hz'
    rw [Real.norm_eq_abs]
    calc |lO k x z| ≤ 2 * hT k 1 z := abs_lO_le_hT k x hz0
      _ ≤ 2 * (hT k 1 y * Real.exp (2 * π * y) * Real.exp (-(2 * π) * z)) :=
          mul_le_mul_of_nonneg_left (hT_one_le_shift k hy hz'.le) zero_le_two
      _ = 2 * C * Real.exp (-(2 * π) * z) := by rw [hCdef]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi ha y]
    have he : Real.exp (2 * π * y) * Real.exp (-(2 * π) * y) = 1 := by
      rw [← Real.exp_add, show 2 * π * y + -(2 * π) * y = 0 by ring, Real.exp_zero]
    have e : 2 * C * (-Real.exp (-(2 * π) * y) / -(2 * π))
        = hT k 1 y * (Real.exp (2 * π * y) * Real.exp (-(2 * π) * y)) / π := by
      rw [hCdef, neg_div_neg_eq]
      ring
    rw [e, he, mul_one]

/-- **RI₃ with a hard first letter `A_f = c X²` and two letters with `B = 0`.** -/
theorem RI3_eq_T1_zero {f g h : ℝ → ℝ} {cf bf : ℝ} {Ag Ah : Polynomial ℝ}
    (hf : IsPP f (Polynomial.C cf * Polynomial.X ^ 2) (Polynomial.C bf))
    (hg : IsPP g Ag (Polynomial.C 0)) (hAg0 : Ag.coeff 0 = 0) (hAg1 : Ag.coeff 1 = 0)
    (hh : IsPP h Ah (Polynomial.C 0)) (hAh0 : Ah.coeff 0 = 0) (hAh1 : Ah.coeff 1 = 0) :
    RI3 f g h = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ 2) * rp (fun z => g z * rp h z) y)
      - cf * Mstar (fun z => g z * rp h z) 0 := by
  have h1 := RI3_eq_T1 (le_refl 2) hf hg hAg0 hAg1 hh hAh0 hAh1
  have hrh := isPP_rp_C hh hAh0 hAh1
  have hgr0 := hg.mul hrh
  have eB : Polynomial.C (0 : ℝ) * (Polynomial.C (-0) * Polynomial.X ^ 1) = Polynomial.C 0 := by simp
  rw [eB] at hgr0
  obtain ⟨cA0, cA1⟩ := coeff_mul_of_dvd_two hAg0 hAg1
    (intA Ah + Polynomial.C (czero h Ah (Polynomial.C 0)))
  have hM : Mstar (fun y => rp (fun z => g z * rp h z) y) (1 - ((2 : ℕ) : ℤ))
      = -Mstar (fun z => g z * rp h z) 0 := by
    have h2 := Mstar_rp_eq hgr0 cA0 cA1 (le_refl 2)
    have e2 : ((2 : ℤ) - ((2 : ℕ) : ℤ)) = 0 := by norm_num
    have e3 : (1 - ((2 : ℕ) : ℝ)) = -1 := by norm_num
    rw [e2, e3, if_pos rfl] at h2
    have h2' : Mstar (fun y => rp (fun z => g z * rp h z) y) (1 - ((2 : ℕ) : ℤ))
        = Mstar (fun z => g z * rp h z) 0 / -1 + 0 := h2
    rw [h2']
    ring
  have hI : (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ 2) * (rp (fun z => g z * rp h z) y - 0 * 0 / 2 * y ^ 2))
      = ∫ y in Ioi 0, (f y - cf * y⁻¹ ^ 2) * rp (fun z => g z * rp h z) y := by
    congr 1
    funext y
    ring
  have h3 : RI3 f g h = (∫ y in Ioi 0, (f y - cf * y⁻¹ ^ 2) * (rp (fun z => g z * rp h z) y - 0 * 0 / 2 * y ^ 2))
      + 0 * 0 / 2 * Mstar f 3 + cf * Mstar (fun y => rp (fun z => g z * rp h z) y) (1 - ((2 : ℕ) : ℤ)) := h1
  rw [h3, hI, hM]
  ring

theorem coeff_CX_pow_zero_one (a : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (Polynomial.C a * Polynomial.X ^ k).coeff 0 = 0 ∧ (Polynomial.C a * Polynomial.X ^ k).coeff 1 = 0 := by
  constructor
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

/-- **The split of word 2.** -/
theorem word2_split {t x : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    RI3 (lE 2 t) (lO 3 x) (lO 5 x)
      = (∫ y in Ioi 0, (lE 2 t y - (-1) ^ (2 / 2) * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * y⁻¹ ^ 2)
          * rp (fun z => lO 3 x z * rp (lO 5 x) z) y)
        - (-1) ^ (2 / 2) * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * Mstar (fun z => lO 3 x z * rp (lO 5 x) z) 0 := by
  obtain ⟨c30, c31⟩ := coeff_CX_pow_zero_one ((-1) ^ ((3 - 1) / 2) * (bernoulliFun 3 x / ((3 : ℕ) : ℝ)))
    (k := 3) (by norm_num)
  obtain ⟨c50, c51⟩ := coeff_CX_pow_zero_one ((-1) ^ ((5 - 1) / 2) * (bernoulliFun 5 x / ((5 : ℕ) : ℝ)))
    (k := 5) (by norm_num)
  exact RI3_eq_T1_zero (isPP_lE (k := 2) (by norm_num) (by decide) ht0 ht1)
    (isPP_lO (k := 3) (by norm_num) (by decide) hx0 hx1) c30 c31
    (isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1) c50 c51

end Tower.C6
