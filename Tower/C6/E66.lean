import Mathlib
import Tower.C6.Defs
import Tower.RV6.EtaRec

/-!
# Rung E66: Broadhurst's (135) as a divisor sum

**`c66_eq_conv`**: `a(n) = Σ_{i+j=n} psiW(i) pq(j)`.  That is, the newform (135) is `f₄,₆ · P/4`, where
`f₄,₆ = (η(τ)η(2τ)η(3τ)η(6τ))²` has the divisor-sum coefficients `psiW` (rung E″ of the six-step
theorem, `Tower/RV6/EtaRec.lean`) and `P/4 = -(1/4)E₂(τ) + (1/2)E₂(2τ) - (3/4)E₂(3τ) + (3/2)E₂(6τ)`
has the coefficients `pq`.

The proof uses no modular forms; it is the method of rung E″.  Put
`T_A = η(2τ)⁷η(3τ)⁷/(η(τ)⁵η(6τ)⁵)` and `T_B = η(τ)⁷η(6τ)⁷/(η(2τ)⁵η(3τ)⁵)`.  Counting exponents,
`T_A T_B = f₄,₆` and `T_A² T_B + T_A T_B² = (135)`, so `(135) = f₄,₆ (T_A + T_B)`.

* `thetaTA_scaled`, `thetaTB_scaled`: the divisor-sum series `TAs`, `TBs` with
  `24 TAs = -5E₂(X) + 2E₂(X²) - 3E₂(X³) + 30E₂(X⁶)` and `24 TBs = -E₂(X) + 10E₂(X²) - 15E₂(X³) + 6E₂(X⁶)`
  satisfy the first-order equations `θT = T Σ_d r_d d E₂(X^d)/24` of the two eta quotients.  The
  proof uses Ramanujan's identities (`ram6`) and the level-six relations `Rf1`–`Rf4`, `Rf9` of
  `Level6.lean`.  The multipliers of the two `linear_combination`s are integers, computed by
  `tools/gen_e66.py`.
* `theta_TAN`, `theta_TBN`: the truncated eta quotients satisfy the same equations up to `X^N`, so
  their coefficients satisfy the same recurrences (`rec_TAN`, `rec_TBN`).  Each recurrence has only
  one solution (`recA_unique`, `recB_unique`).
* `piq_main`: modulo `X^{n+1}` the truncated geometric series of `Defs.lean` are `1/(1 - X^m)`
  (`piq_geomTrunc`), and the two products of `a66 n` are `T_A² T_B` and `T_A T_B²`.
-/

namespace Tower.C6

open Tower.RV6

/-! ## The divisor sums -/

/-- Coefficients of `T_A`: `24 T_A = -5E₂(τ) + 2E₂(2τ) - 3E₂(3τ) + 30E₂(6τ)`. -/
noncomputable def tA (n : ℕ) : ℝ :=
  (if n = 0 then 1 else 0) + 5 * sig 1 n - 2 * (if 2 ∣ n then sig 1 (n / 2) else 0)
    + 3 * (if 3 ∣ n then sig 1 (n / 3) else 0) - 30 * (if 6 ∣ n then sig 1 (n / 6) else 0)

/-- Coefficients of `T_B`: `24 T_B = -E₂(τ) + 10E₂(2τ) - 15E₂(3τ) + 6E₂(6τ)`. -/
noncomputable def tB (n : ℕ) : ℝ :=
  sig 1 n - 10 * (if 2 ∣ n then sig 1 (n / 2) else 0)
    + 15 * (if 3 ∣ n then sig 1 (n / 3) else 0) - 6 * (if 6 ∣ n then sig 1 (n / 6) else 0)

/-- Coefficients of the logarithmic `θ`-derivative of `T_A`, `(-5E₂(τ) + 14E₂(2τ) + 21E₂(3τ) - 30E₂(6τ))/24`. -/
noncomputable def lA (n : ℕ) : ℝ :=
  5 * sig 1 n - 14 * (if 2 ∣ n then sig 1 (n / 2) else 0)
    - 21 * (if 3 ∣ n then sig 1 (n / 3) else 0) + 30 * (if 6 ∣ n then sig 1 (n / 6) else 0)

/-- Coefficients of the logarithmic `θ`-derivative of `T_B` minus one,
`(7E₂(τ) - 10E₂(2τ) - 15E₂(3τ) + 42E₂(6τ))/24 - 1`. -/
noncomputable def lB (n : ℕ) : ℝ :=
  10 * (if 2 ∣ n then sig 1 (n / 2) else 0) + 15 * (if 3 ∣ n then sig 1 (n / 3) else 0)
    - 7 * sig 1 n - 42 * (if 6 ∣ n then sig 1 (n / 6) else 0)

/-- Coefficients of `P/4 = T_A + T_B`. -/
noncomputable def pq (n : ℕ) : ℝ := tA n + tB n

noncomputable def TAs : PowerSeries ℝ := PowerSeries.mk tA
noncomputable def TBs : PowerSeries ℝ := PowerSeries.mk tB
noncomputable def LAs : PowerSeries ℝ := PowerSeries.mk lA
noncomputable def LBs : PowerSeries ℝ := PowerSeries.mk lB

theorem coeff_TAs (n : ℕ) : PowerSeries.coeff n TAs = tA n := PowerSeries.coeff_mk n _
theorem coeff_TBs (n : ℕ) : PowerSeries.coeff n TBs = tB n := PowerSeries.coeff_mk n _
theorem coeff_LAs (n : ℕ) : PowerSeries.coeff n LAs = lA n := PowerSeries.coeff_mk n _
theorem coeff_LBs (n : ℕ) : PowerSeries.coeff n LBs = lB n := PowerSeries.coeff_mk n _

theorem coeff_TAs_LAs (n : ℕ) : PowerSeries.coeff n (TAs * LAs) = conv tA lA n :=
  coeff_mk_mul_mk tA lA n

theorem coeff_TBs_LBs (n : ℕ) : PowerSeries.coeff n (TBs * LBs) = conv tB lB n :=
  coeff_mk_mul_mk tB lB n

theorem tA_zero : tA 0 = 1 := by simp [tA, sig_zero]
theorem tB_zero : tB 0 = 0 := by simp [tB, sig_zero]
theorem lA_zero : lA 0 = 0 := by simp [lA, sig_zero]
theorem lB_zero : lB 0 = 0 := by simp [lB, sig_zero]

theorem tB_one : tB 1 = 1 := by
  unfold tB
  rw [if_neg (by decide : ¬ (2 : ℕ) ∣ 1), if_neg (by decide : ¬ (3 : ℕ) ∣ 1),
    if_neg (by decide : ¬ (6 : ℕ) ∣ 1), sig1_vals.2.1]
  norm_num

/-! ## The four series in terms of `E₂(X^d)` -/

theorem TAs_eq : TAs = 1 + 5 * S1 - 2 * PowerSeries.expand 2 two_ne S1
    + 3 * PowerSeries.expand 3 three_ne S1 - 30 * PowerSeries.expand 6 six_ne S1 := by
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_expand, coeff_S1, coeff_TAs]
  unfold tA
  split_ifs <;> ring

theorem TBs_eq : TBs = S1 - 10 * PowerSeries.expand 2 two_ne S1
    + 15 * PowerSeries.expand 3 three_ne S1 - 6 * PowerSeries.expand 6 six_ne S1 := by
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand, coeff_S1,
    coeff_TBs]
  unfold tB
  split_ifs <;> ring

theorem LAs_eq : LAs = 5 * S1 - 14 * PowerSeries.expand 2 two_ne S1
    - 21 * PowerSeries.expand 3 three_ne S1 + 30 * PowerSeries.expand 6 six_ne S1 := by
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand, coeff_S1,
    coeff_LAs]
  unfold lA
  split_ifs <;> ring

theorem LBs_eq : LBs = 10 * PowerSeries.expand 2 two_ne S1 + 15 * PowerSeries.expand 3 three_ne S1
    - 7 * S1 - 42 * PowerSeries.expand 6 six_ne S1 := by
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_expand, coeff_S1,
    coeff_LBs]
  unfold lB
  split_ifs <;> ring

theorem TAs_e2 : 24 * TAs = -5 * e2_1 + 2 * e2_2 - 3 * e2_3 + 30 * e2_6 := by
  rw [TAs_eq]
  simp only [e2_1, e2_2, e2_3, e2_6, xE, map_sub, map_mul, map_one, map_ofNat]
  ring

theorem TBs_e2 : 24 * TBs = -e2_1 + 10 * e2_2 - 15 * e2_3 + 6 * e2_6 := by
  rw [TBs_eq]
  simp only [e2_1, e2_2, e2_3, e2_6, xE, map_sub, map_mul, map_one, map_ofNat]
  ring

theorem LAs_e2 : 24 * LAs = -5 * e2_1 + 14 * e2_2 + 21 * e2_3 - 30 * e2_6 := by
  rw [LAs_eq]
  simp only [e2_1, e2_2, e2_3, e2_6, xE, map_sub, map_mul, map_one, map_ofNat]
  ring

theorem LBs_e2 : 24 * (1 + LBs) = 7 * e2_1 - 10 * e2_2 - 15 * e2_3 + 42 * e2_6 := by
  rw [LBs_eq]
  simp only [e2_1, e2_2, e2_3, e2_6, xE, map_sub, map_mul, map_one, map_ofNat]
  ring

/-! ## The two first-order equations -/

/-- `576 θT_A = (24 T_A)(24 L_A)`: from Ramanujan's identities and the level-six relations
(multipliers from `tools/gen_e66.py`). -/
theorem thetaTA_scaled : 576 * theta TAs = (24 * TAs) * (24 * LAs) := by
  have h := ram6
  have r1 := Rf1_eq_zero h
  have r2 := Rf2_eq_zero h
  have r3 := Rf3_eq_zero h
  have r4 := Rf4_eq_zero h
  have r9 := Rf9_eq_zero h
  unfold Ram6 at h
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -, -, -, -⟩ := h
  have hθ : (576 : PowerSeries ℝ) * theta TAs = 24 * theta (24 * TAs) := by
    rw [theta_mul, theta_ofNat]
    ring
  have hc : theta (-5 * e2_1 + 2 * e2_2 - 3 * e2_3 + 30 * e2_6)
      = -5 * theta e2_1 + 2 * theta e2_2 - 3 * theta e2_3 + 30 * theta e2_6 := by
    simp only [theta_add, theta_sub, theta_mul, theta_neg, theta_ofNat]
    ring
  rw [hθ, TAs_e2, LAs_e2, hc]
  simp only [Rf1, Rf2, Rf3, Rf4, Rf9] at r1 r2 r3 r4 r9
  linear_combination (-10) * h1 + 4 * h2 + (-6) * h3 + 60 * h4 + 10 * r1 + (-2) * r2
    + 6 * r3 + (-30) * r4 + (-35) * r9

/-- `576 θT_B = (24 T_B)(24 (1 + L_B))`. -/
theorem thetaTB_scaled : 576 * theta TBs = (24 * TBs) * (24 * (1 + LBs)) := by
  have h := ram6
  have r1 := Rf1_eq_zero h
  have r2 := Rf2_eq_zero h
  have r3 := Rf3_eq_zero h
  have r4 := Rf4_eq_zero h
  have r9 := Rf9_eq_zero h
  unfold Ram6 at h
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -, -, -, -⟩ := h
  have hθ : (576 : PowerSeries ℝ) * theta TBs = 24 * theta (24 * TBs) := by
    rw [theta_mul, theta_ofNat]
    ring
  have hc : theta (-e2_1 + 10 * e2_2 - 15 * e2_3 + 6 * e2_6)
      = -theta e2_1 + 10 * theta e2_2 - 15 * theta e2_3 + 6 * theta e2_6 := by
    simp only [theta_add, theta_sub, theta_mul, theta_neg, theta_ofNat]
    ring
  rw [hθ, TBs_e2, LBs_e2, hc]
  simp only [Rf1, Rf2, Rf3, Rf4, Rf9] at r1 r2 r3 r4 r9
  linear_combination (-2) * h1 + 20 * h2 + (-30) * h3 + 12 * h4 + 2 * r1 + (-10) * r2
    + 30 * r3 + (-6) * r4 + 5 * r9

theorem cancel576 {A B : PowerSeries ℝ} (h : (576 : PowerSeries ℝ) * A = 576 * B) : A = B := by
  ext n
  have hn := congrArg (fun t => PowerSeries.coeff n t) h
  simp only [PowerSeries.coeff_ofNat_mul] at hn
  exact mul_left_cancel₀ (by norm_num : (576 : ℝ) ≠ 0) hn

theorem theta_TAs : theta TAs = TAs * LAs :=
  cancel576 (by rw [thetaTA_scaled]; ring)

theorem theta_TBs : theta TBs = TBs * (1 + LBs) :=
  cancel576 (by rw [thetaTB_scaled]; ring)

/-- The recurrence of `tA`: `n tA(n) = Σ_{i+j=n} tA(i) lA(j)`. -/
theorem recA_ser (n : ℕ) : (n : ℝ) * tA n = conv tA lA n := by
  have h := congrArg (fun t => PowerSeries.coeff n t) theta_TAs
  simp only [coeff_theta, coeff_TAs, coeff_TAs_LAs] at h
  exact h

/-- The recurrence of `tB`: `(n - 1) tB(n) = Σ_{i+j=n} tB(i) lB(j)`. -/
theorem recB_ser (n : ℕ) : ((n : ℝ) - 1) * tB n = conv tB lB n := by
  have h0 : theta TBs = TBs + TBs * LBs := by
    rw [theta_TBs]
    ring
  have h := congrArg (fun t => PowerSeries.coeff n t) h0
  simp only [coeff_theta, map_add, coeff_TBs, coeff_TBs_LBs] at h
  linear_combination h

/-! ## Uniqueness for the two recurrences -/

theorem recA_unique (N : ℕ) (a b : ℕ → ℝ) (h0 : a 0 = b 0)
    (ha : ∀ n ≤ N, (n : ℝ) * a n = conv a lA n)
    (hb : ∀ n ≤ N, (n : ℝ) * b n = conv b lA n) :
    ∀ n ≤ N, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, _ => exact h0
    | m + 1, ih, hn =>
      have hconv : conv a lA (m + 1) = conv b lA (m + 1) := by
        unfold conv
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hp' : p.1 + p.2 = m + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rcases Nat.lt_or_ge p.1 (m + 1) with hlt | hge
        · rw [ih p.1 hlt (by omega)]
        · have hp2 : p.2 = 0 := by omega
          rw [hp2, lA_zero, mul_zero, mul_zero]
      have e1 := ha (m + 1) hn
      have e2 := hb (m + 1) hn
      rw [hconv] at e1
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      exact mul_left_cancel₀ hpos.ne' (e1.trans e2.symm)

theorem recB_unique (N : ℕ) (a b : ℕ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (h1 : a 1 = b 1)
    (ha : ∀ n ≤ N, ((n : ℝ) - 1) * a n = conv a lB n)
    (hb : ∀ n ≤ N, ((n : ℝ) - 1) * b n = conv b lB n) :
    ∀ n ≤ N, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, _ => rw [ha0, hb0]
    | 1, _, _ => exact h1
    | m + 2, ih, hn =>
      have hconv : conv a lB (m + 2) = conv b lB (m + 2) := by
        unfold conv
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hp' : p.1 + p.2 = m + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rcases Nat.lt_or_ge p.1 (m + 2) with hlt | hge
        · rw [ih p.1 hlt (by omega)]
        · have hp2 : p.2 = 0 := by omega
          rw [hp2, lB_zero, mul_zero, mul_zero]
      have e1 := ha (m + 2) hn
      have e2 := hb (m + 2) hn
      rw [hconv] at e1
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith
      exact mul_left_cancel₀ hpos.ne' (e1.trans e2.symm)

/-! ## The truncated eta quotients -/

/-- `θ(1/(1 - X^m)) = (1/(1 - X^m)) (-gl m)`. -/
theorem theta_geoD (m : ℕ) (hm : m ≠ 0) : theta (geoD m) = geoD m * (-gl m) := by
  have h := fac_mul_geoD m hm
  have ht := congrArg theta h
  rw [theta_mul, theta_fac m hm, theta_one] at ht
  linear_combination (geoD m) * ht - (theta (geoD m) + geoD m * gl m) * h

theorem theta_pow_of {f g : PowerSeries ℝ} (h : theta f = f * g) (n : ℕ) :
    theta (f ^ n) = f ^ n * ((n : PowerSeries ℝ) * g) := by
  induction n with
  | zero => rw [pow_zero, theta_one, Nat.cast_zero, zero_mul, mul_zero]
  | succ n ih =>
    rw [pow_succ, theta_mul, ih, h, Nat.cast_succ]
    ring

/-- The logarithmic derivative of a finite product. -/
theorem theta_prod (f g : ℕ → PowerSeries ℝ) (s : Finset ℕ)
    (h : ∀ k ∈ s, theta (f k) = f k * g k) :
    theta (∏ k ∈ s, f k) = (∏ k ∈ s, f k) * ∑ k ∈ s, g k := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, theta_one, mul_zero]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, theta_mul, h1, h2]
    ring

theorem cc_geoD (m : ℕ) (hm : m ≠ 0) : PowerSeries.constantCoeff (geoD m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geoD m 0 hm, if_pos (dvd_zero m)]

/-- The `k`-th factor of `T_A`: `(1 - X^{2k})⁷ (1 - X^{3k})⁷ / ((1 - X^k)⁵ (1 - X^{6k})⁵)`. -/
noncomputable def fAk (k : ℕ) : PowerSeries ℝ :=
  fac (2 * k) ^ 7 * fac (3 * k) ^ 7 * geoD k ^ 5 * geoD (6 * k) ^ 5

/-- The `k`-th factor of `T_B / X`: `(1 - X^k)⁷ (1 - X^{6k})⁷ / ((1 - X^{2k})⁵ (1 - X^{3k})⁵)`. -/
noncomputable def fBk (k : ℕ) : PowerSeries ℝ :=
  fac k ^ 7 * fac (6 * k) ^ 7 * geoD (2 * k) ^ 5 * geoD (3 * k) ^ 5

noncomputable def gAk (k : ℕ) : PowerSeries ℝ :=
  7 * gl (2 * k) + 7 * gl (3 * k) - 5 * gl k - 5 * gl (6 * k)

noncomputable def gBk (k : ℕ) : PowerSeries ℝ :=
  7 * gl k + 7 * gl (6 * k) - 5 * gl (2 * k) - 5 * gl (3 * k)

theorem theta_fAk (k : ℕ) (hk : k ≠ 0) : theta (fAk k) = fAk k * gAk k := by
  have e1 := theta_pow_of (theta_fac (2 * k) (by omega)) 7
  have e2 := theta_pow_of (theta_fac (3 * k) (by omega)) 7
  have e3 := theta_pow_of (theta_geoD k hk) 5
  have e4 := theta_pow_of (theta_geoD (6 * k) (by omega)) 5
  unfold fAk gAk
  rw [theta_mul, theta_mul, theta_mul, e1, e2, e3, e4]
  push_cast
  ring

theorem theta_fBk (k : ℕ) (hk : k ≠ 0) : theta (fBk k) = fBk k * gBk k := by
  have e1 := theta_pow_of (theta_fac k hk) 7
  have e2 := theta_pow_of (theta_fac (6 * k) (by omega)) 7
  have e3 := theta_pow_of (theta_geoD (2 * k) (by omega)) 5
  have e4 := theta_pow_of (theta_geoD (3 * k) (by omega)) 5
  unfold fBk gBk
  rw [theta_mul, theta_mul, theta_mul, e1, e2, e3, e4]
  push_cast
  ring

theorem cc_fAk (k : ℕ) (hk : k ≠ 0) : PowerSeries.constantCoeff (fAk k) = 1 := by
  unfold fAk
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, cc_fac (2 * k) (by omega),
    cc_fac (3 * k) (by omega), cc_geoD k hk, cc_geoD (6 * k) (by omega)]
  norm_num

theorem cc_fBk (k : ℕ) (hk : k ≠ 0) : PowerSeries.constantCoeff (fBk k) = 1 := by
  unfold fBk
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, cc_fac k hk,
    cc_fac (6 * k) (by omega), cc_geoD (2 * k) (by omega), cc_geoD (3 * k) (by omega)]
  norm_num

/-- `T_A` truncated at `k ≤ N`. -/
noncomputable def TAN (N : ℕ) : PowerSeries ℝ := ∏ k ∈ Finset.Icc 1 N, fAk k

/-- `T_B` truncated at `k ≤ N`. -/
noncomputable def TBN (N : ℕ) : PowerSeries ℝ := PowerSeries.X * ∏ k ∈ Finset.Icc 1 N, fBk k

noncomputable def LAN (N : ℕ) : PowerSeries ℝ := ∑ k ∈ Finset.Icc 1 N, gAk k

noncomputable def LBN (N : ℕ) : PowerSeries ℝ := ∑ k ∈ Finset.Icc 1 N, gBk k

theorem theta_TAN (N : ℕ) : theta (TAN N) = TAN N * LAN N := by
  unfold TAN LAN
  exact theta_prod fAk gAk (Finset.Icc 1 N) (fun k hk => theta_fAk k (by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega))

theorem theta_TBN (N : ℕ) : theta (TBN N) = TBN N * (1 + LBN N) := by
  have hp : theta (∏ k ∈ Finset.Icc 1 N, fBk k)
      = (∏ k ∈ Finset.Icc 1 N, fBk k) * ∑ k ∈ Finset.Icc 1 N, gBk k :=
    theta_prod fBk gBk (Finset.Icc 1 N) (fun k hk => theta_fBk k (by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega))
  unfold TBN LBN
  rw [theta_mul, theta_X, hp]
  ring

theorem coeff_TAN_zero (N : ℕ) : PowerSeries.coeff 0 (TAN N) = 1 := by
  unfold TAN
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  exact cc_fAk k hk0

theorem coeff_TBN_zero (N : ℕ) : PowerSeries.coeff 0 (TBN N) = 0 := by
  unfold TBN
  exact PowerSeries.coeff_zero_X_mul _

theorem coeff_TBN_one (N : ℕ) : PowerSeries.coeff 1 (TBN N) = 1 := by
  unfold TBN
  have h := PowerSeries.coeff_succ_X_mul 0 (∏ k ∈ Finset.Icc 1 N, fBk k)
  rw [zero_add] at h
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  exact cc_fBk k hk0

/-! ## The coefficients of `L_A,N` and `L_B,N` -/

theorem coeff_gAk (k j : ℕ) (hk : k ≠ 0) (hj : j ≠ 0) :
    PowerSeries.coeff j (gAk k)
      = (-14) * ((k : ℝ) * (if 2 * k ∣ j then 1 else 0))
        + (-21) * ((k : ℝ) * (if 3 * k ∣ j then 1 else 0))
        + 5 * ((k : ℝ) * (if k ∣ j then 1 else 0))
        + 30 * ((k : ℝ) * (if 6 * k ∣ j then 1 else 0)) := by
  unfold gAk
  rw [map_sub, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, coeff_gl (2 * k) j (by omega) hj,
    coeff_gl (3 * k) j (by omega) hj, coeff_gl k j hk hj, coeff_gl (6 * k) j (by omega) hj]
  push_cast
  ring

theorem coeff_gBk (k j : ℕ) (hk : k ≠ 0) (hj : j ≠ 0) :
    PowerSeries.coeff j (gBk k)
      = 10 * ((k : ℝ) * (if 2 * k ∣ j then 1 else 0))
        + 15 * ((k : ℝ) * (if 3 * k ∣ j then 1 else 0))
        + (-7) * ((k : ℝ) * (if k ∣ j then 1 else 0))
        + (-42) * ((k : ℝ) * (if 6 * k ∣ j then 1 else 0)) := by
  unfold gBk
  rw [map_sub, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, coeff_gl k j hk hj,
    coeff_gl (6 * k) j (by omega) hj, coeff_gl (2 * k) j (by omega) hj,
    coeff_gl (3 * k) j (by omega) hj]
  push_cast
  ring

theorem coeff_LAN (N j : ℕ) (hj : j ≠ 0) (hjN : j ≤ N) :
    PowerSeries.coeff j (LAN N) = lA j := by
  have hterm : ∀ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gAk k)
      = (-14) * ((k : ℝ) * (if 2 * k ∣ j then 1 else 0))
        + (-21) * ((k : ℝ) * (if 3 * k ∣ j then 1 else 0))
        + 5 * ((k : ℝ) * (if k ∣ j then 1 else 0))
        + 30 * ((k : ℝ) * (if 6 * k ∣ j then 1 else 0)) := by
    intro k hk
    have hk0 : k ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    exact coeff_gAk k j hk0 hj
  have hmap : PowerSeries.coeff j (LAN N)
      = ∑ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gAk k) := by
    unfold LAN
    rw [map_sum]
  have hsum : ∑ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gAk k)
      = (-14) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 2 * k ∣ j then 1 else 0)
        + (-21) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 3 * k ∣ j then 1 else 0)
        + 5 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if k ∣ j then 1 else 0)
        + 30 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 6 * k ∣ j then 1 else 0) := by
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hmap, hsum, sum_Icc_dvd 2 j N two_ne hj hjN, sum_Icc_dvd 3 j N three_ne hj hjN,
    sum_Icc_dvd_one j N hj hjN, sum_Icc_dvd 6 j N six_ne hj hjN]
  unfold lA
  ring

theorem coeff_LBN (N j : ℕ) (hj : j ≠ 0) (hjN : j ≤ N) :
    PowerSeries.coeff j (LBN N) = lB j := by
  have hterm : ∀ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gBk k)
      = 10 * ((k : ℝ) * (if 2 * k ∣ j then 1 else 0))
        + 15 * ((k : ℝ) * (if 3 * k ∣ j then 1 else 0))
        + (-7) * ((k : ℝ) * (if k ∣ j then 1 else 0))
        + (-42) * ((k : ℝ) * (if 6 * k ∣ j then 1 else 0)) := by
    intro k hk
    have hk0 : k ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    exact coeff_gBk k j hk0 hj
  have hmap : PowerSeries.coeff j (LBN N)
      = ∑ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gBk k) := by
    unfold LBN
    rw [map_sum]
  have hsum : ∑ k ∈ Finset.Icc 1 N, PowerSeries.coeff j (gBk k)
      = 10 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 2 * k ∣ j then 1 else 0)
        + 15 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 3 * k ∣ j then 1 else 0)
        + (-7) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if k ∣ j then 1 else 0)
        + (-42) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (if 6 * k ∣ j then 1 else 0) := by
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hmap, hsum, sum_Icc_dvd 2 j N two_ne hj hjN, sum_Icc_dvd 3 j N three_ne hj hjN,
    sum_Icc_dvd_one j N hj hjN, sum_Icc_dvd 6 j N six_ne hj hjN]
  unfold lB
  ring

theorem coeff_LAN_zero (N : ℕ) : PowerSeries.coeff 0 (LAN N) = 0 := by
  unfold LAN
  rw [map_sum]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  unfold gAk
  rw [map_sub, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, coeff_gl_zero (2 * k) (by omega),
    coeff_gl_zero (3 * k) (by omega), coeff_gl_zero k hk0, coeff_gl_zero (6 * k) (by omega)]
  norm_num

theorem coeff_LBN_zero (N : ℕ) : PowerSeries.coeff 0 (LBN N) = 0 := by
  unfold LBN
  rw [map_sum]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  unfold gBk
  rw [map_sub, map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul, coeff_gl_zero k hk0,
    coeff_gl_zero (6 * k) (by omega), coeff_gl_zero (2 * k) (by omega),
    coeff_gl_zero (3 * k) (by omega)]
  norm_num

theorem coeff_LAN_all (N j : ℕ) (hjN : j ≤ N) : PowerSeries.coeff j (LAN N) = lA j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    rw [coeff_LAN_zero, lA_zero]
  · exact coeff_LAN N j (by omega) hjN

theorem coeff_LBN_all (N j : ℕ) (hjN : j ≤ N) : PowerSeries.coeff j (LBN N) = lB j := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    rw [coeff_LBN_zero, lB_zero]
  · exact coeff_LBN N j (by omega) hjN

/-! ## The recurrences of the truncated products, and their solutions -/

theorem rec_TAN (N n : ℕ) (hn : n ≤ N) :
    (n : ℝ) * PowerSeries.coeff n (TAN N)
      = conv (fun i => PowerSeries.coeff i (TAN N)) lA n := by
  have h1 : PowerSeries.coeff n (theta (TAN N)) = PowerSeries.coeff n (TAN N * LAN N) := by
    rw [theta_TAN N]
  have h3 : PowerSeries.coeff n (TAN N * LAN N)
      = conv (fun i => PowerSeries.coeff i (TAN N)) lA n := by
    rw [PowerSeries.coeff_mul]
    unfold conv
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    show PowerSeries.coeff p.1 (TAN N) * PowerSeries.coeff p.2 (LAN N)
      = PowerSeries.coeff p.1 (TAN N) * lA p.2
    rw [coeff_LAN_all N p.2 (by omega)]
  rw [coeff_theta, h3] at h1
  exact h1

theorem rec_TBN (N n : ℕ) (hn : n ≤ N) :
    ((n : ℝ) - 1) * PowerSeries.coeff n (TBN N)
      = conv (fun i => PowerSeries.coeff i (TBN N)) lB n := by
  have h1 : PowerSeries.coeff n (theta (TBN N)) = PowerSeries.coeff n (TBN N * (1 + LBN N)) := by
    rw [theta_TBN N]
  have h2 : PowerSeries.coeff n (TBN N * (1 + LBN N))
      = PowerSeries.coeff n (TBN N) + PowerSeries.coeff n (TBN N * LBN N) := by
    rw [mul_add, mul_one, map_add]
  have h3 : PowerSeries.coeff n (TBN N * LBN N)
      = conv (fun i => PowerSeries.coeff i (TBN N)) lB n := by
    rw [PowerSeries.coeff_mul]
    unfold conv
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    show PowerSeries.coeff p.1 (TBN N) * PowerSeries.coeff p.2 (LBN N)
      = PowerSeries.coeff p.1 (TBN N) * lB p.2
    rw [coeff_LBN_all N p.2 (by omega)]
  rw [coeff_theta, h2, h3] at h1
  linear_combination h1

theorem coeff_TAN_eq (N : ℕ) : ∀ n ≤ N, PowerSeries.coeff n (TAN N) = tA n :=
  recA_unique N (fun i => PowerSeries.coeff i (TAN N)) tA ((coeff_TAN_zero N).trans tA_zero.symm)
    (fun m hm => rec_TAN N m hm) (fun m _ => recA_ser m)

theorem coeff_TBN_eq (N : ℕ) : ∀ n ≤ N, PowerSeries.coeff n (TBN N) = tB n :=
  recB_unique N (fun i => PowerSeries.coeff i (TBN N)) tB (coeff_TBN_zero N) tB_zero
    ((coeff_TBN_one N).trans tB_one.symm) (fun m hm => rec_TBN N m hm) (fun m _ => recB_ser m)

/-! ## Products of the factors -/

theorem fAk_fBk (k : ℕ) (hk : k ≠ 0) : fAk k * fBk k = Bk k ^ 2 := by
  have e : fAk k * fBk k = Bk k ^ 2 * ((fac k * geoD k) ^ 5 * (fac (2 * k) * geoD (2 * k)) ^ 5
      * (fac (3 * k) * geoD (3 * k)) ^ 5 * (fac (6 * k) * geoD (6 * k)) ^ 5) := by
    unfold fAk fBk Bk
    ring
  rw [e, fac_mul_geoD k hk, fac_mul_geoD (2 * k) (by omega), fac_mul_geoD (3 * k) (by omega),
    fac_mul_geoD (6 * k) (by omega)]
  ring

theorem fAk_sq_fBk (k : ℕ) (hk : k ≠ 0) :
    fAk k ^ 2 * fBk k = fac (2 * k) ^ 9 * fac (3 * k) ^ 9 * geoD k ^ 3 * geoD (6 * k) ^ 3 := by
  have e : fAk k ^ 2 * fBk k = fac (2 * k) ^ 9 * fac (3 * k) ^ 9 * geoD k ^ 3 * geoD (6 * k) ^ 3
      * ((fac k * geoD k) ^ 7 * (fac (2 * k) * geoD (2 * k)) ^ 5
        * (fac (3 * k) * geoD (3 * k)) ^ 5 * (fac (6 * k) * geoD (6 * k)) ^ 7) := by
    unfold fAk fBk
    ring
  rw [e, fac_mul_geoD k hk, fac_mul_geoD (2 * k) (by omega), fac_mul_geoD (3 * k) (by omega),
    fac_mul_geoD (6 * k) (by omega)]
  ring

theorem fAk_fBk_sq (k : ℕ) (hk : k ≠ 0) :
    fAk k * fBk k ^ 2 = fac k ^ 9 * fac (6 * k) ^ 9 * geoD (2 * k) ^ 3 * geoD (3 * k) ^ 3 := by
  have e : fAk k * fBk k ^ 2 = fac k ^ 9 * fac (6 * k) ^ 9 * geoD (2 * k) ^ 3 * geoD (3 * k) ^ 3
      * ((fac k * geoD k) ^ 5 * (fac (2 * k) * geoD (2 * k)) ^ 7
        * (fac (3 * k) * geoD (3 * k)) ^ 7 * (fac (6 * k) * geoD (6 * k)) ^ 5) := by
    unfold fAk fBk
    ring
  rw [e, fac_mul_geoD k hk, fac_mul_geoD (2 * k) (by omega), fac_mul_geoD (3 * k) (by omega),
    fac_mul_geoD (6 * k) (by omega)]
  ring

/-- The first product of `a66 n` with exact inverse factors. -/
noncomputable def QA (N : ℕ) : PowerSeries ℝ := ∏ k ∈ Finset.Icc 1 N,
  (fac (2 * k) ^ 9 * fac (3 * k) ^ 9 * geoD k ^ 3 * geoD (6 * k) ^ 3)

/-- The second product of `a66 n` with exact inverse factors. -/
noncomputable def QB (N : ℕ) : PowerSeries ℝ := ∏ k ∈ Finset.Icc 1 N,
  (fac k ^ 9 * fac (6 * k) ^ 9 * geoD (2 * k) ^ 3 * geoD (3 * k) ^ 3)

theorem TAN_TBN (N : ℕ) : TAN N * TBN N = HN N := by
  have h : ∏ k ∈ Finset.Icc 1 N, Bk k ^ 2 = ∏ k ∈ Finset.Icc 1 N, (fAk k * fBk k) := by
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk0 : k ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    rw [fAk_fBk k hk0]
  unfold TAN TBN HN
  rw [h, Finset.prod_mul_distrib]
  ring

theorem TAN_sq_TBN (N : ℕ) : TAN N ^ 2 * TBN N = PowerSeries.X * QA N := by
  have h : QA N = ∏ k ∈ Finset.Icc 1 N, (fAk k ^ 2 * fBk k) := by
    unfold QA
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk0 : k ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    rw [fAk_sq_fBk k hk0]
  rw [h, Finset.prod_mul_distrib, Finset.prod_pow]
  unfold TAN TBN
  ring

theorem TAN_TBN_sq (N : ℕ) : TAN N * TBN N ^ 2 = PowerSeries.X ^ 2 * QB N := by
  have h : QB N = ∏ k ∈ Finset.Icc 1 N, (fAk k * fBk k ^ 2) := by
    unfold QB
    refine Finset.prod_congr rfl (fun k hk => ?_)
    have hk0 : k ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hk).1
      omega
    rw [fAk_fBk_sq k hk0]
  rw [h, Finset.prod_mul_distrib, Finset.prod_pow]
  unfold TAN TBN
  ring

/-! ## Reduction modulo `X^{n+1}` -/

/-- The ideal `(X^{n+1})`. -/
noncomputable def Iq (n : ℕ) : Ideal (PowerSeries ℝ) :=
  Ideal.span {(PowerSeries.X : PowerSeries ℝ) ^ (n + 1)}

/-- Reduction modulo `X^{n+1}`. -/
noncomputable def piq (n : ℕ) : PowerSeries ℝ →+* (PowerSeries ℝ ⧸ Iq n) := Ideal.Quotient.mk (Iq n)

theorem piq_eq_of_coeff {n : ℕ} {A B : PowerSeries ℝ}
    (h : ∀ i ≤ n, PowerSeries.coeff i A = PowerSeries.coeff i B) : piq n A = piq n B :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_iff.mpr
    (fun m hm => by rw [map_sub, h m (by omega), sub_self])))

theorem coeff_eq_of_piq {n : ℕ} {A B : PowerSeries ℝ} (h : piq n A = piq n B) :
    PowerSeries.coeff n A = PowerSeries.coeff n B := by
  have hd : (PowerSeries.X : PowerSeries ℝ) ^ (n + 1) ∣ A - B :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hc := PowerSeries.X_pow_dvd_iff.mp hd n (by omega)
  rw [map_sub] at hc
  exact sub_eq_zero.mp hc

/-- `(1 - X^m) Σ_{j ≤ n} X^{mj} = 1 - X^{m(n+1)}`. -/
theorem toSer_geomTrunc_mul (n m : ℕ) :
    toSer (geomTrunc n m) * fac m = 1 - PowerSeries.X ^ (m * (n + 1)) := by
  have h : geomTrunc n m * (1 - Polynomial.X ^ m) = 1 - Polynomial.X ^ (m * (n + 1)) := by
    unfold geomTrunc
    have hg := geom_sum_mul ((Polynomial.X : Polynomial ℤ) ^ m) (n + 1)
    simp only [← pow_mul] at hg
    linear_combination -hg
  have h2 := congrArg toSer h
  simp only [map_mul, map_sub, map_one, map_pow, toSer_X] at h2
  unfold fac
  exact h2

/-- Modulo `X^{n+1}`, the truncated geometric series of `Defs.lean` is `1/(1 - X^m)`. -/
theorem piq_geomTrunc (n m : ℕ) (hm : m ≠ 0) : piq n (toSer (geomTrunc n m)) = piq n (geoD m) := by
  have hle : n + 1 ≤ m * (n + 1) := by
    have h1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have h2 := Nat.mul_le_mul h1 (le_refl (n + 1))
    rwa [one_mul] at h2
  have hz : piq n (PowerSeries.X ^ (m * (n + 1))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ hle))
  have h1 := congrArg (piq n) (toSer_geomTrunc_mul n m)
  rw [map_mul, map_sub, map_one, hz, sub_zero] at h1
  have h2 := congrArg (piq n) (fac_mul_geoD m hm)
  rw [map_mul, map_one] at h2
  calc piq n (toSer (geomTrunc n m))
      = piq n (toSer (geomTrunc n m)) * (piq n (fac m) * piq n (geoD m)) := by rw [h2, mul_one]
    _ = (piq n (toSer (geomTrunc n m)) * piq n (fac m)) * piq n (geoD m) := by ring
    _ = piq n (geoD m) := by rw [h1, one_mul]

/-- The first product of `a66 n`, as a series. -/
noncomputable def PA (n : ℕ) : PowerSeries ℝ := ∏ k ∈ Finset.Icc 1 n,
  (fac (2 * k) ^ 9 * fac (3 * k) ^ 9 * toSer (geomTrunc n k) ^ 3 * toSer (geomTrunc n (6 * k)) ^ 3)

/-- The second product of `a66 n`, as a series. -/
noncomputable def PB (n : ℕ) : PowerSeries ℝ := ∏ k ∈ Finset.Icc 1 n,
  (fac k ^ 9 * fac (6 * k) ^ 9 * toSer (geomTrunc n (2 * k)) ^ 3 * toSer (geomTrunc n (3 * k)) ^ 3)

theorem toSer_a66 (n : ℕ) :
    toSer ((Polynomial.X : Polynomial ℤ) * ∏ k ∈ Finset.Icc 1 n,
        ((1 - Polynomial.X ^ (2 * k)) ^ 9 * (1 - Polynomial.X ^ (3 * k)) ^ 9 *
          geomTrunc n k ^ 3 * geomTrunc n (6 * k) ^ 3)
      + (Polynomial.X : Polynomial ℤ) ^ 2 * ∏ k ∈ Finset.Icc 1 n,
        ((1 - Polynomial.X ^ k) ^ 9 * (1 - Polynomial.X ^ (6 * k)) ^ 9 *
          geomTrunc n (2 * k) ^ 3 * geomTrunc n (3 * k) ^ 3))
      = PowerSeries.X * PA n + PowerSeries.X ^ 2 * PB n := by
  unfold PA PB fac
  simp only [map_add, map_mul, map_prod, map_pow, map_sub, map_one, toSer_X]

theorem c66_eq_coeff (n : ℕ) :
    c66 n = PowerSeries.coeff n (PowerSeries.X * PA n + PowerSeries.X ^ 2 * PB n) := by
  rw [← toSer_a66 n, coeff_toSer]
  rfl

theorem piq_PA (n : ℕ) : piq n (PA n) = piq n (QA n) := by
  unfold PA QA
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  simp only [map_mul, map_pow, piq_geomTrunc n k hk0, piq_geomTrunc n (6 * k) (by omega)]

theorem piq_PB (n : ℕ) : piq n (PB n) = piq n (QB n) := by
  unfold PB QB
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  have hk0 : k ≠ 0 := by
    have h1 := (Finset.mem_Icc.mp hk).1
    omega
  simp only [map_mul, map_pow, piq_geomTrunc n (2 * k) (by omega),
    piq_geomTrunc n (3 * k) (by omega)]

theorem piq_main (n : ℕ) :
    piq n (PowerSeries.X * PA n + PowerSeries.X ^ 2 * PB n) = piq n (PsiS * (TAs + TBs)) := by
  have hA : piq n (TAN n) = piq n TAs :=
    piq_eq_of_coeff (fun i hi => by rw [coeff_TAN_eq n i hi, coeff_TAs])
  have hB : piq n (TBN n) = piq n TBs :=
    piq_eq_of_coeff (fun i hi => by rw [coeff_TBN_eq n i hi, coeff_TBs])
  have hH : piq n (HN n) = piq n PsiS :=
    piq_eq_of_coeff (fun i hi => by rw [coeff_HN_eq_psiW n i hi, coeff_PsiS])
  have e3 : PowerSeries.X * QA n + PowerSeries.X ^ 2 * QB n = HN n * (TAN n + TBN n) := by
    rw [← TAN_sq_TBN n, ← TAN_TBN_sq n, ← TAN_TBN n]
    ring
  calc piq n (PowerSeries.X * PA n + PowerSeries.X ^ 2 * PB n)
      = piq n PowerSeries.X * piq n (PA n) + piq n PowerSeries.X ^ 2 * piq n (PB n) := by
        rw [map_add, map_mul, map_mul, map_pow]
    _ = piq n PowerSeries.X * piq n (QA n) + piq n PowerSeries.X ^ 2 * piq n (QB n) := by
        rw [piq_PA n, piq_PB n]
    _ = piq n (PowerSeries.X * QA n + PowerSeries.X ^ 2 * QB n) := by
        rw [map_add, map_mul, map_mul, map_pow]
    _ = piq n (HN n * (TAN n + TBN n)) := by rw [e3]
    _ = piq n (HN n) * (piq n (TAN n) + piq n (TBN n)) := by rw [map_mul, map_add]
    _ = piq n PsiS * (piq n TAs + piq n TBs) := by rw [hH, hA, hB]
    _ = piq n (PsiS * (TAs + TBs)) := by rw [map_mul, map_add]

theorem coeff_PsiS_pq (n : ℕ) : PowerSeries.coeff n (PsiS * (TAs + TBs)) = conv psiW pq n := by
  have h : TAs + TBs = PowerSeries.mk pq := by
    ext i
    rw [map_add, coeff_TAs, coeff_TBs, PowerSeries.coeff_mk, pq]
  rw [h]
  exact coeff_mk_mul_mk psiW pq n

/-- **Rung E66.** The coefficients of Broadhurst's (135) are `Σ_{i+j=n} psiW(i) pq(j)`:
(135) `= (η(τ)η(2τ)η(3τ)η(6τ))² · P/4`. -/
theorem c66_eq_conv (n : ℕ) : c66 n = conv psiW pq n := by
  rw [c66_eq_coeff n, coeff_eq_of_piq (piq_main n), coeff_PsiS_pq n]

end Tower.C6
