import Mathlib
import Tower.C6.QTsplit0

/-!
# The Gram rung, step 13 (part 1): `FAY_{0,0}` and its derivatives `dFAY_{0,j}` in the H-frame

Written by `tools/gen_dfay.py`.  `fayPt_0_0`, `fayL_0_0`: Fay's identity of weight 2 (pair `(0, 0)`), pointwise and for the
limits `LamC` (as `tools/gen_fay_point.py`, `tools/gen_fay_lam.py` write the other pairs).  With `LamC 1 = i H̃₁`,
`LamC 2 = -lE 2`, `lE 2 = 1/12 - 2 qc 0 1` it becomes, for `x₁₂ = x₁ + x₂`, `0 < x₁, x₂`, `x₁₂ < 1`, `Z > 0`,

`dfay_0`: `H̃₁(x₁) H̃₁(x₂) - H̃₁(x₁₂) H̃₁(x₂) - H̃₁(x₁₂) H̃₁(x₁) = 1/4 - 2 (qc₀₁(x₁₂) + qc₀₁(x₂) + qc₀₁(x₁))`,

and `dfay_j` (`j = 1, …, 5`) is `(1/(2π)) ∂/∂x₂` of `dfay_{j-1}` (up to a sign):

`H̃₁(x₁) H̃_{j+1}(x₂) - Σ_b c_{j,b} H̃_{j-b+1}(x₁₂) H̃_{b+1}(x₂) - H̃_{j+1}(x₁₂) H̃₁(x₁) = r_j (q_j(x₁₂) + q_j(x₂))`,

`c_{j,b} = C(j,b) σ_j σ_{j-b} σ_b`, `σ_n = (-1)^⌊n/2⌋`, `r_j = ±2`, `q_j = qs j 1` (`j` odd), `qc j 1` (`j` even); for odd `j` all
`c_{j,b} = C(j,b)` and `r_j = 2`: these are the identities `dFAY_{0,3}`, `dFAY_{0,5}` of the matching.  Each step: both sides agree on
an open interval in `x₂`, so their derivatives agree (`deriv_zero_of_eq`).  `dfayK_j`: the same identities for `κ`
(`Z → ∞`: `H̃_K → κ_K`, `qc, qs → 0`), with right-hand side `1/4` (`j = 0`) and `0` (`j ≥ 1`).
-/

namespace Tower.C6

open Real Filter Topology

theorem sK_one : sK 1 = 1 := sK_of_odd (by decide)

theorem sK_two : sK 2 = -1 := sK_of_even (by decide)

theorem sK_three : sK 3 = 1 := sK_of_odd (by decide)

theorem sK_four : sK 4 = -1 := sK_of_even (by decide)

theorem sK_five : sK 5 = 1 := sK_of_odd (by decide)

theorem sK_six : sK 6 = -1 := sK_of_even (by decide)

/-- `H̃₁ = -(lO 1 - cot(πx)/2)`. -/
theorem Ht_one_eq (x Z : ℝ) : Ht 1 x Z = -(lO 1 x Z - Real.cot (π * x) / 2) := by
  have h1 : Hq 1 x Z = qs 0 0 x Z := Hq_of_odd (by decide) x Z
  have h2 : ls 1 x Z = qs 0 0 x Z := ls_eq_qs 1 x Z
  unfold Ht lO
  rw [h1, h2, kap_one]
  ring

/-- `lE 2 = 1/12 - 2 qc 0 1`. -/
theorem lE_two_eq (x Z : ℝ) : lE 2 x Z = 1 / 12 - 2 * qc 0 1 x Z := by
  have h : lc 2 x Z = qc 0 1 x Z := lc_eq_qc 2 x Z
  unfold lE
  rw [h, bernoulli_two]
  push_cast
  ring

theorem negI_mul (a b : ℂ) : (-Complex.I * a) * (-Complex.I * b) = -(a * b) := by
  rw [show (-Complex.I * a) * (-Complex.I * b) = Complex.I ^ 2 * (a * b) by ring, Complex.I_sq]
  ring

/-- `∂ₓ H̃_K` with clean numerals. -/
theorem hD_Ht {K K' : ℕ} (hK : 1 ≤ K) (hK' : K' = K + 1) {s : ℝ} (hs : sK K = s) {x Z : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hZ : 0 < Z) : HasDerivAt (fun y => Ht K y Z) (s * (2 * π) * Ht K' x Z) x := by
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  subst hK' hs
  exact hasDerivAt_Ht j hx0 hx1 hZ

theorem hD_Ht_add {K K' : ℕ} (hK : 1 ≤ K) (hK' : K' = K + 1) {s : ℝ} (hs : sK K = s) {x1 x Z : ℝ} (hx0 : 0 < x1 + x)
    (hx1 : x1 + x < 1) (hZ : 0 < Z) : HasDerivAt (fun y => Ht K (x1 + y) Z) (s * (2 * π) * Ht K' (x1 + x) Z) x :=
  (hD_Ht hK hK' hs hx0 hx1 hZ).comp_const_add x1 x

theorem hD_qc {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun y => qc a b y Z) (-(2 * π) * qs a' b x Z) x := by
  subst ha
  exact hasDerivAt_qc_x a b hZ x

theorem hD_qs {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x : ℝ) :
    HasDerivAt (fun y => qs a b y Z) (2 * π * qc a' b x Z) x := by
  subst ha
  exact hasDerivAt_qs_x a b hZ x

theorem hD_qc_add {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x1 x : ℝ) :
    HasDerivAt (fun y => qc a b (x1 + y) Z) (-(2 * π) * qs a' b (x1 + x) Z) x :=
  (hD_qc ha b hZ (x1 + x)).comp_const_add x1 x

theorem hD_qs_add {a a' : ℕ} (ha : a' = a + 1) (b : ℕ) {Z : ℝ} (hZ : 0 < Z) (x1 x : ℝ) :
    HasDerivAt (fun y => qs a b (x1 + y) Z) (2 * π * qc a' b (x1 + x) Z) x :=
  (hD_qs ha b hZ (x1 + x)).comp_const_add x1 x

/-- A function that vanishes on an open interval around `x` has derivative `0` there. -/
theorem deriv_zero_of_eq {F : ℝ → ℝ} {D x a b : ℝ} (ha : a < x) (hb : x < b) (hF : HasDerivAt F D x)
    (h0 : ∀ y, a < y → y < b → F y = 0) : D = 0 := by
  have hz : HasDerivAt F 0 x := by
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ha hb] with y hy
    exact h0 y hy.1 hy.2
  exact hF.unique hz

theorem tendsto_exp_pi : Tendsto (fun Z : ℝ => Real.exp (-(π * Z))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop pi_pos)

/-- `qc a b x Z → 0` as `Z → ∞`. -/
theorem tendsto_qc (a b : ℕ) (x : ℝ) : Tendsto (fun Z => qc a b x Z) atTop (𝓝 0) := by
  have hb := tendsto_exp_pi.const_mul (mnS a b (1 / 2))
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  rw [Real.norm_eq_abs]
  exact (abs_qc_le a b x (by linarith)).trans (mnS_le a b hZ)

/-- `qs a b x Z → 0` as `Z → ∞`. -/
theorem tendsto_qs (a b : ℕ) (x : ℝ) : Tendsto (fun Z => qs a b x Z) atTop (𝓝 0) := by
  have hb := tendsto_exp_pi.const_mul (mnS a b (1 / 2))
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  rw [Real.norm_eq_abs]
  exact (abs_qs_le a b x (by linarith)).trans (mnS_le a b hZ)

/-- `H̃_K(x, Z) → κ_K(x)` as `Z → ∞`. -/
theorem tendsto_Ht (j : ℕ) (x : ℝ) : Tendsto (fun Z => Ht (j + 1) x Z) atTop (𝓝 (kap (j + 1) x)) := by
  have hb := tendsto_exp_pi.const_mul (mnS j 0 (1 / 2))
  rw [mul_zero] at hb
  have hq : Tendsto (fun Z => Hq (j + 1) x Z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
    rw [Real.norm_eq_abs]
    have h := abs_Hq_large (j + 1) x hZ
    rw [Nat.add_sub_cancel] at h
    exact h
  have h := (hq.const_mul 2).add (tendsto_const_nhds : Tendsto (fun _ : ℝ => kap (j + 1) x) atTop (𝓝 (kap (j + 1) x)))
  rw [mul_zero, zero_add] at h
  exact h

/-- The pointwise form of `FAY_{0,0}` (weight 2). -/
theorem fayPt_0_0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :
    cF 1 q m * cF 1 q (m + n)
      = 1 * (if n = 0 then cF 2 q m else 0) + 1 * (if m = 0 then cF 2 q n else 0)
        + 1 * (if m + n = 0 then cF 2 q m else 0)
        + (1 * (cF 1 q m * cF 1 q n))
        + (1 * (cF 1 q (m + n) * cF 1 q (-n))) := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
        c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          pk_one, pk_two, pk_three, pk_four, pk_five, pk_six,
          c0_one, c0_two, c0_three, c0_four, c0_five, c0_six]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, pk_one, pk_two, pk_three, pk_four, pk_five, pk_six]
        linear_combination (-1) * hrel

/-- `FAY_{0,0}` for the limits `LamC` (weight 2). -/
theorem fayL_0_0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1) :
    LamC 1 q x1 * LamC 1 q x2
      = 1 * LamC 2 q (x1 + x2) + 1 * LamC 2 q x2 + 1 * LamC 2 q x1
        + (1 * (LamC 1 q (x1 + x2) * LamC 1 q x2))
        + (1 * (LamC 1 q (x1 + x2) * LamC 1 q x1)) := by
  have h := fay_real hq0 hq1 ![1] ![1] ![1]
    ![1] ![1] ![1]
    ![1] ![1] ![1]
    1 1 1 2
    (fun m n => by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linear_combination fayPt_0_0 hq0 hq1 m n)
    hx1 hx2 (Or.inl hx12)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  push_cast at h
  linear_combination h

/-- **FAY_(0,0) in the H-frame** (stage 0). -/
theorem dfay_0 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 1 x2 Z
      - (1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z))
      - Ht 1 (x1 + x2) Z * Ht 1 x1 Z
      = 1 / 4 - 2 * (qc 0 1 (x1 + x2) Z + qc 0 1 x2 Z + qc 0 1 x1 Z) := by
  have hq0 : 0 < Real.exp (-(2 * π * Z)) := Real.exp_pos _
  have hq1 : Real.exp (-(2 * π * Z)) < 1 := exp_neg_two_pi_lt_one hZ
  have e1 : eC x1 ≠ 1 := eC_ne_one hx1 (by linarith)
  have e2 : eC x2 ≠ 1 := eC_ne_one hx2 (by linarith)
  have e12 : eC (x1 + x2) ≠ 1 := eC_ne_one (by linarith) h12
  have h := fayL_0_0 hq0 hq1 e1 e2 e12
  rw [LamC_one_eq hZ e1, LamC_one_eq hZ e2, LamC_one_eq hZ e12, LamC_two hZ, LamC_two hZ, LamC_two hZ] at h
  simp only [negI_mul] at h
  have hR : Ht 1 x1 Z * Ht 1 x2 Z - 1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z) - Ht 1 (x1 + x2) Z * Ht 1 x1 Z
      - (lE 2 (x1 + x2) Z + lE 2 x2 Z + lE 2 x1 Z) = 0 := by
    have hc : ((Ht 1 x1 Z * Ht 1 x2 Z - 1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z) - Ht 1 (x1 + x2) Z * Ht 1 x1 Z
        - (lE 2 (x1 + x2) Z + lE 2 x2 Z + lE 2 x1 Z) : ℝ) : ℂ) = 0 := by
      rw [Ht_one_eq x1, Ht_one_eq x2, Ht_one_eq (x1 + x2)]
      push_cast at h ⊢
      linear_combination (-1 : ℂ) * h
    exact Complex.ofReal_eq_zero.mp hc
  rw [lE_two_eq (x1 + x2), lE_two_eq x2, lE_two_eq x1] at hR
  linear_combination hR

/-- **dFAY_(0,1)**: the stage 1 identity (`(1/(2π)) ∂/∂x₂` of stage 0, sign 1). -/
theorem dfay_1 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 2 x2 Z
      - (1 * (Ht 2 (x1 + x2) Z * Ht 1 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 2 x2 Z))
      - Ht 2 (x1 + x2) Z * Ht 1 x1 Z
      = 2 * (qs 1 1 (x1 + x2) Z + qs 1 1 x2 Z) := by
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have dB1 : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_one hx2 hx2' hZ
  have dA1 : HasDerivAt (fun y => Ht 1 (x1 + y) Z) (1 * (2 * π) * Ht 2 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_one h12' h12 hZ
  have dq2 : HasDerivAt (fun y => qc 0 1 y Z) (-(2 * π) * qs 1 1 x2 Z) x2 := hD_qc rfl 1 hZ x2
  have dq12 : HasDerivAt (fun y => qc 0 1 (x1 + y) Z) (-(2 * π) * qs 1 1 (x1 + x2) Z) x2 :=
    hD_qc_add rfl 1 hZ x1 x2
  have hF := ((((dB1.const_mul (Ht 1 x1 Z)).fun_sub
      ((dA1.fun_mul dB1).const_mul (1 : ℝ))).fun_sub
      (dA1.mul_const (Ht 1 x1 Z))).fun_sub
      ((hasDerivAt_const x2 (1 / 4 : ℝ)).fun_sub (((dq12.fun_add dq2).fun_add (hasDerivAt_const x2 (qc 0 1 x1 Z))).const_mul (2 : ℝ))))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by
    linear_combination dfay_0 hx1 hy0 (by linarith) hZ)
  have h2 : (2 * π) * ((Ht 1 x1 Z * Ht 2 x2 Z
        - (1 * (Ht 2 (x1 + x2) Z * Ht 1 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 2 x2 Z))
        - Ht 2 (x1 + x2) Z * Ht 1 x1 Z)
      - (2 * (qs 1 1 (x1 + x2) Z + qs 1 1 x2 Z))) = 0 := by
    linear_combination 1 * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **dFAY_(0,2)**: the stage 2 identity (`(1/(2π)) ∂/∂x₂` of stage 1, sign -1). -/
theorem dfay_2 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 3 x2 Z
      - (1 * (Ht 3 (x1 + x2) Z * Ht 1 x2 Z) + (-2) * (Ht 2 (x1 + x2) Z * Ht 2 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 3 x2 Z))
      - Ht 3 (x1 + x2) Z * Ht 1 x1 Z
      = (-2) * (qc 2 1 (x1 + x2) Z + qc 2 1 x2 Z) := by
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have dB1 : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_one hx2 hx2' hZ
  have dB2 : HasDerivAt (fun y => Ht 2 y Z) ((-1) * (2 * π) * Ht 3 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_two hx2 hx2' hZ
  have dA1 : HasDerivAt (fun y => Ht 1 (x1 + y) Z) (1 * (2 * π) * Ht 2 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_one h12' h12 hZ
  have dA2 : HasDerivAt (fun y => Ht 2 (x1 + y) Z) ((-1) * (2 * π) * Ht 3 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_two h12' h12 hZ
  have dq2 : HasDerivAt (fun y => qs 1 1 y Z) (2 * π * qc 2 1 x2 Z) x2 := hD_qs rfl 1 hZ x2
  have dq12 : HasDerivAt (fun y => qs 1 1 (x1 + y) Z) (2 * π * qc 2 1 (x1 + x2) Z) x2 :=
    hD_qs_add rfl 1 hZ x1 x2
  have hF := ((((dB2.const_mul (Ht 1 x1 Z)).fun_sub
      (((dA2.fun_mul dB1).const_mul (1 : ℝ)).fun_add
      ((dA1.fun_mul dB2).const_mul (1 : ℝ)))).fun_sub
      (dA2.mul_const (Ht 1 x1 Z))).fun_sub
      ((dq12.fun_add dq2).const_mul (2 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by
    linear_combination dfay_1 hx1 hy0 (by linarith) hZ)
  have h2 : (2 * π) * ((Ht 1 x1 Z * Ht 3 x2 Z
        - (1 * (Ht 3 (x1 + x2) Z * Ht 1 x2 Z) + (-2) * (Ht 2 (x1 + x2) Z * Ht 2 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 3 x2 Z))
        - Ht 3 (x1 + x2) Z * Ht 1 x1 Z)
      - ((-2) * (qc 2 1 (x1 + x2) Z + qc 2 1 x2 Z))) = 0 := by
    linear_combination (-1) * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **dFAY_(0,3)**: the stage 3 identity (`(1/(2π)) ∂/∂x₂` of stage 2, sign 1). -/
theorem dfay_3 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 4 x2 Z
      - (1 * (Ht 4 (x1 + x2) Z * Ht 1 x2 Z) + 3 * (Ht 3 (x1 + x2) Z * Ht 2 x2 Z) + 3 * (Ht 2 (x1 + x2) Z * Ht 3 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 4 x2 Z))
      - Ht 4 (x1 + x2) Z * Ht 1 x1 Z
      = 2 * (qs 3 1 (x1 + x2) Z + qs 3 1 x2 Z) := by
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have dB1 : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_one hx2 hx2' hZ
  have dB2 : HasDerivAt (fun y => Ht 2 y Z) ((-1) * (2 * π) * Ht 3 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_two hx2 hx2' hZ
  have dB3 : HasDerivAt (fun y => Ht 3 y Z) (1 * (2 * π) * Ht 4 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_three hx2 hx2' hZ
  have dA1 : HasDerivAt (fun y => Ht 1 (x1 + y) Z) (1 * (2 * π) * Ht 2 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_one h12' h12 hZ
  have dA2 : HasDerivAt (fun y => Ht 2 (x1 + y) Z) ((-1) * (2 * π) * Ht 3 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_two h12' h12 hZ
  have dA3 : HasDerivAt (fun y => Ht 3 (x1 + y) Z) (1 * (2 * π) * Ht 4 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_three h12' h12 hZ
  have dq2 : HasDerivAt (fun y => qc 2 1 y Z) (-(2 * π) * qs 3 1 x2 Z) x2 := hD_qc rfl 1 hZ x2
  have dq12 : HasDerivAt (fun y => qc 2 1 (x1 + y) Z) (-(2 * π) * qs 3 1 (x1 + x2) Z) x2 :=
    hD_qc_add rfl 1 hZ x1 x2
  have hF := ((((dB3.const_mul (Ht 1 x1 Z)).fun_sub
      ((((dA3.fun_mul dB1).const_mul (1 : ℝ)).fun_add
      ((dA2.fun_mul dB2).const_mul (-2 : ℝ))).fun_add
      ((dA1.fun_mul dB3).const_mul (1 : ℝ)))).fun_sub
      (dA3.mul_const (Ht 1 x1 Z))).fun_sub
      ((dq12.fun_add dq2).const_mul (-2 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by
    linear_combination dfay_2 hx1 hy0 (by linarith) hZ)
  have h2 : (2 * π) * ((Ht 1 x1 Z * Ht 4 x2 Z
        - (1 * (Ht 4 (x1 + x2) Z * Ht 1 x2 Z) + 3 * (Ht 3 (x1 + x2) Z * Ht 2 x2 Z) + 3 * (Ht 2 (x1 + x2) Z * Ht 3 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 4 x2 Z))
        - Ht 4 (x1 + x2) Z * Ht 1 x1 Z)
      - (2 * (qs 3 1 (x1 + x2) Z + qs 3 1 x2 Z))) = 0 := by
    linear_combination 1 * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **dFAY_(0,4)**: the stage 4 identity (`(1/(2π)) ∂/∂x₂` of stage 3, sign -1). -/
theorem dfay_4 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 5 x2 Z
      - (1 * (Ht 5 (x1 + x2) Z * Ht 1 x2 Z) + (-4) * (Ht 4 (x1 + x2) Z * Ht 2 x2 Z) + 6 * (Ht 3 (x1 + x2) Z * Ht 3 x2 Z) + (-4) * (Ht 2 (x1 + x2) Z * Ht 4 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 5 x2 Z))
      - Ht 5 (x1 + x2) Z * Ht 1 x1 Z
      = (-2) * (qc 4 1 (x1 + x2) Z + qc 4 1 x2 Z) := by
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have dB1 : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_one hx2 hx2' hZ
  have dB2 : HasDerivAt (fun y => Ht 2 y Z) ((-1) * (2 * π) * Ht 3 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_two hx2 hx2' hZ
  have dB3 : HasDerivAt (fun y => Ht 3 y Z) (1 * (2 * π) * Ht 4 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_three hx2 hx2' hZ
  have dB4 : HasDerivAt (fun y => Ht 4 y Z) ((-1) * (2 * π) * Ht 5 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_four hx2 hx2' hZ
  have dA1 : HasDerivAt (fun y => Ht 1 (x1 + y) Z) (1 * (2 * π) * Ht 2 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_one h12' h12 hZ
  have dA2 : HasDerivAt (fun y => Ht 2 (x1 + y) Z) ((-1) * (2 * π) * Ht 3 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_two h12' h12 hZ
  have dA3 : HasDerivAt (fun y => Ht 3 (x1 + y) Z) (1 * (2 * π) * Ht 4 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_three h12' h12 hZ
  have dA4 : HasDerivAt (fun y => Ht 4 (x1 + y) Z) ((-1) * (2 * π) * Ht 5 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_four h12' h12 hZ
  have dq2 : HasDerivAt (fun y => qs 3 1 y Z) (2 * π * qc 4 1 x2 Z) x2 := hD_qs rfl 1 hZ x2
  have dq12 : HasDerivAt (fun y => qs 3 1 (x1 + y) Z) (2 * π * qc 4 1 (x1 + x2) Z) x2 :=
    hD_qs_add rfl 1 hZ x1 x2
  have hF := ((((dB4.const_mul (Ht 1 x1 Z)).fun_sub
      (((((dA4.fun_mul dB1).const_mul (1 : ℝ)).fun_add
      ((dA3.fun_mul dB2).const_mul (3 : ℝ))).fun_add
      ((dA2.fun_mul dB3).const_mul (3 : ℝ))).fun_add
      ((dA1.fun_mul dB4).const_mul (1 : ℝ)))).fun_sub
      (dA4.mul_const (Ht 1 x1 Z))).fun_sub
      ((dq12.fun_add dq2).const_mul (2 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by
    linear_combination dfay_3 hx1 hy0 (by linarith) hZ)
  have h2 : (2 * π) * ((Ht 1 x1 Z * Ht 5 x2 Z
        - (1 * (Ht 5 (x1 + x2) Z * Ht 1 x2 Z) + (-4) * (Ht 4 (x1 + x2) Z * Ht 2 x2 Z) + 6 * (Ht 3 (x1 + x2) Z * Ht 3 x2 Z) + (-4) * (Ht 2 (x1 + x2) Z * Ht 4 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 5 x2 Z))
        - Ht 5 (x1 + x2) Z * Ht 1 x1 Z)
      - ((-2) * (qc 4 1 (x1 + x2) Z + qc 4 1 x2 Z))) = 0 := by
    linear_combination (-1) * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **dFAY_(0,5)**: the stage 5 identity (`(1/(2π)) ∂/∂x₂` of stage 4, sign 1). -/
theorem dfay_5 {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 1 x1 Z * Ht 6 x2 Z
      - (1 * (Ht 6 (x1 + x2) Z * Ht 1 x2 Z) + 5 * (Ht 5 (x1 + x2) Z * Ht 2 x2 Z) + 10 * (Ht 4 (x1 + x2) Z * Ht 3 x2 Z) + 10 * (Ht 3 (x1 + x2) Z * Ht 4 x2 Z) + 5 * (Ht 2 (x1 + x2) Z * Ht 5 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 6 x2 Z))
      - Ht 6 (x1 + x2) Z * Ht 1 x1 Z
      = 2 * (qs 5 1 (x1 + x2) Z + qs 5 1 x2 Z) := by
  have hx2' : x2 < 1 := by linarith
  have h12' : 0 < x1 + x2 := by linarith
  have dB1 : HasDerivAt (fun y => Ht 1 y Z) (1 * (2 * π) * Ht 2 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_one hx2 hx2' hZ
  have dB2 : HasDerivAt (fun y => Ht 2 y Z) ((-1) * (2 * π) * Ht 3 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_two hx2 hx2' hZ
  have dB3 : HasDerivAt (fun y => Ht 3 y Z) (1 * (2 * π) * Ht 4 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_three hx2 hx2' hZ
  have dB4 : HasDerivAt (fun y => Ht 4 y Z) ((-1) * (2 * π) * Ht 5 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_four hx2 hx2' hZ
  have dB5 : HasDerivAt (fun y => Ht 5 y Z) (1 * (2 * π) * Ht 6 x2 Z) x2 :=
    hD_Ht (by norm_num) rfl sK_five hx2 hx2' hZ
  have dA1 : HasDerivAt (fun y => Ht 1 (x1 + y) Z) (1 * (2 * π) * Ht 2 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_one h12' h12 hZ
  have dA2 : HasDerivAt (fun y => Ht 2 (x1 + y) Z) ((-1) * (2 * π) * Ht 3 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_two h12' h12 hZ
  have dA3 : HasDerivAt (fun y => Ht 3 (x1 + y) Z) (1 * (2 * π) * Ht 4 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_three h12' h12 hZ
  have dA4 : HasDerivAt (fun y => Ht 4 (x1 + y) Z) ((-1) * (2 * π) * Ht 5 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_four h12' h12 hZ
  have dA5 : HasDerivAt (fun y => Ht 5 (x1 + y) Z) (1 * (2 * π) * Ht 6 (x1 + x2) Z) x2 :=
    hD_Ht_add (by norm_num) rfl sK_five h12' h12 hZ
  have dq2 : HasDerivAt (fun y => qc 4 1 y Z) (-(2 * π) * qs 5 1 x2 Z) x2 := hD_qc rfl 1 hZ x2
  have dq12 : HasDerivAt (fun y => qc 4 1 (x1 + y) Z) (-(2 * π) * qs 5 1 (x1 + x2) Z) x2 :=
    hD_qc_add rfl 1 hZ x1 x2
  have hF := ((((dB5.const_mul (Ht 1 x1 Z)).fun_sub
      ((((((dA5.fun_mul dB1).const_mul (1 : ℝ)).fun_add
      ((dA4.fun_mul dB2).const_mul (-4 : ℝ))).fun_add
      ((dA3.fun_mul dB3).const_mul (6 : ℝ))).fun_add
      ((dA2.fun_mul dB4).const_mul (-4 : ℝ))).fun_add
      ((dA1.fun_mul dB5).const_mul (1 : ℝ)))).fun_sub
      (dA5.mul_const (Ht 1 x1 Z))).fun_sub
      ((dq12.fun_add dq2).const_mul (-2 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x1) hx2 (by linarith) hF (fun y hy0 hy1 => by
    linear_combination dfay_4 hx1 hy0 (by linarith) hZ)
  have h2 : (2 * π) * ((Ht 1 x1 Z * Ht 6 x2 Z
        - (1 * (Ht 6 (x1 + x2) Z * Ht 1 x2 Z) + 5 * (Ht 5 (x1 + x2) Z * Ht 2 x2 Z) + 10 * (Ht 4 (x1 + x2) Z * Ht 3 x2 Z) + 10 * (Ht 3 (x1 + x2) Z * Ht 4 x2 Z) + 5 * (Ht 2 (x1 + x2) Z * Ht 5 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 6 x2 Z))
        - Ht 6 (x1 + x2) Z * Ht 1 x1 Z)
      - (2 * (qs 5 1 (x1 + x2) Z + qs 5 1 x2 Z))) = 0 := by
    linear_combination 1 * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- The kappa identity of stage 0 (`Z → ∞` in `dfay_0`). -/
theorem dfayK_0 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 1 x2
      - (1 * (kap 1 (x1 + x2) * kap 1 x2))
      - kap 1 (x1 + x2) * kap 1 x1
      = 1 / 4 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB1).sub
      ((tA1.mul tB1).const_mul (1 : ℝ))).sub (tA1.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 1 x2 Z
          - (1 * (Ht 1 (x1 + x2) Z * Ht 1 x2 Z))
          - Ht 1 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hq := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 / 4 : ℝ)) atTop (𝓝 (1 / 4))).sub
      ((((tendsto_qc 0 1 (x1 + x2)).add (tendsto_qc 0 1 x2)).add (tendsto_qc 0 1 x1)).const_mul (2 : ℝ))
    have e : (1 / 4 : ℝ) - 2 * (0 + 0 + 0) = 1 / 4 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_0 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

/-- The kappa identity of stage 1 (`Z → ∞` in `dfay_1`). -/
theorem dfayK_1 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 2 x2
      - (1 * (kap 2 (x1 + x2) * kap 1 x2) + 1 * (kap 1 (x1 + x2) * kap 2 x2))
      - kap 2 (x1 + x2) * kap 1 x1
      = 0 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tB2 : Tendsto (fun Z => Ht 2 x2 Z) atTop (𝓝 (kap 2 x2)) := tendsto_Ht 1 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tA2 : Tendsto (fun Z => Ht 2 (x1 + x2) Z) atTop (𝓝 (kap 2 (x1 + x2))) := tendsto_Ht 1 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB2).sub
      (((tA2.mul tB1).const_mul (1 : ℝ)).add
      ((tA1.mul tB2).const_mul (1 : ℝ)))).sub (tA2.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 2 x2 Z
          - (1 * (Ht 2 (x1 + x2) Z * Ht 1 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 2 x2 Z))
          - Ht 2 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (0 : ℝ)) := by
    have hq := ((tendsto_qs 1 1 (x1 + x2)).add (tendsto_qs 1 1 x2)).const_mul (2 : ℝ)
    have e : (2 : ℝ) * (0 + 0) = 0 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_1 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

/-- The kappa identity of stage 2 (`Z → ∞` in `dfay_2`). -/
theorem dfayK_2 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 3 x2
      - (1 * (kap 3 (x1 + x2) * kap 1 x2) + (-2) * (kap 2 (x1 + x2) * kap 2 x2) + 1 * (kap 1 (x1 + x2) * kap 3 x2))
      - kap 3 (x1 + x2) * kap 1 x1
      = 0 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tB2 : Tendsto (fun Z => Ht 2 x2 Z) atTop (𝓝 (kap 2 x2)) := tendsto_Ht 1 x2
  have tB3 : Tendsto (fun Z => Ht 3 x2 Z) atTop (𝓝 (kap 3 x2)) := tendsto_Ht 2 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tA2 : Tendsto (fun Z => Ht 2 (x1 + x2) Z) atTop (𝓝 (kap 2 (x1 + x2))) := tendsto_Ht 1 (x1 + x2)
  have tA3 : Tendsto (fun Z => Ht 3 (x1 + x2) Z) atTop (𝓝 (kap 3 (x1 + x2))) := tendsto_Ht 2 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB3).sub
      ((((tA3.mul tB1).const_mul (1 : ℝ)).add
      ((tA2.mul tB2).const_mul (-2 : ℝ))).add
      ((tA1.mul tB3).const_mul (1 : ℝ)))).sub (tA3.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 3 x2 Z
          - (1 * (Ht 3 (x1 + x2) Z * Ht 1 x2 Z) + (-2) * (Ht 2 (x1 + x2) Z * Ht 2 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 3 x2 Z))
          - Ht 3 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (0 : ℝ)) := by
    have hq := ((tendsto_qc 2 1 (x1 + x2)).add (tendsto_qc 2 1 x2)).const_mul (-2 : ℝ)
    have e : (-2 : ℝ) * (0 + 0) = 0 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_2 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

/-- The kappa identity of stage 3 (`Z → ∞` in `dfay_3`). -/
theorem dfayK_3 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 4 x2
      - (1 * (kap 4 (x1 + x2) * kap 1 x2) + 3 * (kap 3 (x1 + x2) * kap 2 x2) + 3 * (kap 2 (x1 + x2) * kap 3 x2) + 1 * (kap 1 (x1 + x2) * kap 4 x2))
      - kap 4 (x1 + x2) * kap 1 x1
      = 0 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tB2 : Tendsto (fun Z => Ht 2 x2 Z) atTop (𝓝 (kap 2 x2)) := tendsto_Ht 1 x2
  have tB3 : Tendsto (fun Z => Ht 3 x2 Z) atTop (𝓝 (kap 3 x2)) := tendsto_Ht 2 x2
  have tB4 : Tendsto (fun Z => Ht 4 x2 Z) atTop (𝓝 (kap 4 x2)) := tendsto_Ht 3 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tA2 : Tendsto (fun Z => Ht 2 (x1 + x2) Z) atTop (𝓝 (kap 2 (x1 + x2))) := tendsto_Ht 1 (x1 + x2)
  have tA3 : Tendsto (fun Z => Ht 3 (x1 + x2) Z) atTop (𝓝 (kap 3 (x1 + x2))) := tendsto_Ht 2 (x1 + x2)
  have tA4 : Tendsto (fun Z => Ht 4 (x1 + x2) Z) atTop (𝓝 (kap 4 (x1 + x2))) := tendsto_Ht 3 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB4).sub
      (((((tA4.mul tB1).const_mul (1 : ℝ)).add
      ((tA3.mul tB2).const_mul (3 : ℝ))).add
      ((tA2.mul tB3).const_mul (3 : ℝ))).add
      ((tA1.mul tB4).const_mul (1 : ℝ)))).sub (tA4.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 4 x2 Z
          - (1 * (Ht 4 (x1 + x2) Z * Ht 1 x2 Z) + 3 * (Ht 3 (x1 + x2) Z * Ht 2 x2 Z) + 3 * (Ht 2 (x1 + x2) Z * Ht 3 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 4 x2 Z))
          - Ht 4 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (0 : ℝ)) := by
    have hq := ((tendsto_qs 3 1 (x1 + x2)).add (tendsto_qs 3 1 x2)).const_mul (2 : ℝ)
    have e : (2 : ℝ) * (0 + 0) = 0 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_3 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

/-- The kappa identity of stage 4 (`Z → ∞` in `dfay_4`). -/
theorem dfayK_4 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 5 x2
      - (1 * (kap 5 (x1 + x2) * kap 1 x2) + (-4) * (kap 4 (x1 + x2) * kap 2 x2) + 6 * (kap 3 (x1 + x2) * kap 3 x2) + (-4) * (kap 2 (x1 + x2) * kap 4 x2) + 1 * (kap 1 (x1 + x2) * kap 5 x2))
      - kap 5 (x1 + x2) * kap 1 x1
      = 0 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tB2 : Tendsto (fun Z => Ht 2 x2 Z) atTop (𝓝 (kap 2 x2)) := tendsto_Ht 1 x2
  have tB3 : Tendsto (fun Z => Ht 3 x2 Z) atTop (𝓝 (kap 3 x2)) := tendsto_Ht 2 x2
  have tB4 : Tendsto (fun Z => Ht 4 x2 Z) atTop (𝓝 (kap 4 x2)) := tendsto_Ht 3 x2
  have tB5 : Tendsto (fun Z => Ht 5 x2 Z) atTop (𝓝 (kap 5 x2)) := tendsto_Ht 4 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tA2 : Tendsto (fun Z => Ht 2 (x1 + x2) Z) atTop (𝓝 (kap 2 (x1 + x2))) := tendsto_Ht 1 (x1 + x2)
  have tA3 : Tendsto (fun Z => Ht 3 (x1 + x2) Z) atTop (𝓝 (kap 3 (x1 + x2))) := tendsto_Ht 2 (x1 + x2)
  have tA4 : Tendsto (fun Z => Ht 4 (x1 + x2) Z) atTop (𝓝 (kap 4 (x1 + x2))) := tendsto_Ht 3 (x1 + x2)
  have tA5 : Tendsto (fun Z => Ht 5 (x1 + x2) Z) atTop (𝓝 (kap 5 (x1 + x2))) := tendsto_Ht 4 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB5).sub
      ((((((tA5.mul tB1).const_mul (1 : ℝ)).add
      ((tA4.mul tB2).const_mul (-4 : ℝ))).add
      ((tA3.mul tB3).const_mul (6 : ℝ))).add
      ((tA2.mul tB4).const_mul (-4 : ℝ))).add
      ((tA1.mul tB5).const_mul (1 : ℝ)))).sub (tA5.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 5 x2 Z
          - (1 * (Ht 5 (x1 + x2) Z * Ht 1 x2 Z) + (-4) * (Ht 4 (x1 + x2) Z * Ht 2 x2 Z) + 6 * (Ht 3 (x1 + x2) Z * Ht 3 x2 Z) + (-4) * (Ht 2 (x1 + x2) Z * Ht 4 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 5 x2 Z))
          - Ht 5 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (0 : ℝ)) := by
    have hq := ((tendsto_qc 4 1 (x1 + x2)).add (tendsto_qc 4 1 x2)).const_mul (-2 : ℝ)
    have e : (-2 : ℝ) * (0 + 0) = 0 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_4 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

/-- The kappa identity of stage 5 (`Z → ∞` in `dfay_5`). -/
theorem dfayK_5 {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :
    kap 1 x1 * kap 6 x2
      - (1 * (kap 6 (x1 + x2) * kap 1 x2) + 5 * (kap 5 (x1 + x2) * kap 2 x2) + 10 * (kap 4 (x1 + x2) * kap 3 x2) + 10 * (kap 3 (x1 + x2) * kap 4 x2) + 5 * (kap 2 (x1 + x2) * kap 5 x2) + 1 * (kap 1 (x1 + x2) * kap 6 x2))
      - kap 6 (x1 + x2) * kap 1 x1
      = 0 := by
  have tB1 : Tendsto (fun Z => Ht 1 x2 Z) atTop (𝓝 (kap 1 x2)) := tendsto_Ht 0 x2
  have tB2 : Tendsto (fun Z => Ht 2 x2 Z) atTop (𝓝 (kap 2 x2)) := tendsto_Ht 1 x2
  have tB3 : Tendsto (fun Z => Ht 3 x2 Z) atTop (𝓝 (kap 3 x2)) := tendsto_Ht 2 x2
  have tB4 : Tendsto (fun Z => Ht 4 x2 Z) atTop (𝓝 (kap 4 x2)) := tendsto_Ht 3 x2
  have tB5 : Tendsto (fun Z => Ht 5 x2 Z) atTop (𝓝 (kap 5 x2)) := tendsto_Ht 4 x2
  have tB6 : Tendsto (fun Z => Ht 6 x2 Z) atTop (𝓝 (kap 6 x2)) := tendsto_Ht 5 x2
  have tA1 : Tendsto (fun Z => Ht 1 (x1 + x2) Z) atTop (𝓝 (kap 1 (x1 + x2))) := tendsto_Ht 0 (x1 + x2)
  have tA2 : Tendsto (fun Z => Ht 2 (x1 + x2) Z) atTop (𝓝 (kap 2 (x1 + x2))) := tendsto_Ht 1 (x1 + x2)
  have tA3 : Tendsto (fun Z => Ht 3 (x1 + x2) Z) atTop (𝓝 (kap 3 (x1 + x2))) := tendsto_Ht 2 (x1 + x2)
  have tA4 : Tendsto (fun Z => Ht 4 (x1 + x2) Z) atTop (𝓝 (kap 4 (x1 + x2))) := tendsto_Ht 3 (x1 + x2)
  have tA5 : Tendsto (fun Z => Ht 5 (x1 + x2) Z) atTop (𝓝 (kap 5 (x1 + x2))) := tendsto_Ht 4 (x1 + x2)
  have tA6 : Tendsto (fun Z => Ht 6 (x1 + x2) Z) atTop (𝓝 (kap 6 (x1 + x2))) := tendsto_Ht 5 (x1 + x2)
  have tC1 : Tendsto (fun Z => Ht 1 x1 Z) atTop (𝓝 (kap 1 x1)) := tendsto_Ht 0 x1
  have hL := ((tC1.mul tB6).sub
      (((((((tA6.mul tB1).const_mul (1 : ℝ)).add
      ((tA5.mul tB2).const_mul (5 : ℝ))).add
      ((tA4.mul tB3).const_mul (10 : ℝ))).add
      ((tA3.mul tB4).const_mul (10 : ℝ))).add
      ((tA2.mul tB5).const_mul (5 : ℝ))).add
      ((tA1.mul tB6).const_mul (1 : ℝ)))).sub (tA6.mul tC1)
  have hR : Tendsto (fun Z => Ht 1 x1 Z * Ht 6 x2 Z
          - (1 * (Ht 6 (x1 + x2) Z * Ht 1 x2 Z) + 5 * (Ht 5 (x1 + x2) Z * Ht 2 x2 Z) + 10 * (Ht 4 (x1 + x2) Z * Ht 3 x2 Z) + 10 * (Ht 3 (x1 + x2) Z * Ht 4 x2 Z) + 5 * (Ht 2 (x1 + x2) Z * Ht 5 x2 Z) + 1 * (Ht 1 (x1 + x2) Z * Ht 6 x2 Z))
          - Ht 6 (x1 + x2) Z * Ht 1 x1 Z) atTop (𝓝 (0 : ℝ)) := by
    have hq := ((tendsto_qs 5 1 (x1 + x2)).add (tendsto_qs 5 1 x2)).const_mul (2 : ℝ)
    have e : (2 : ℝ) * (0 + 0) = 0 := by norm_num
    rw [e] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (dfay_5 hx1 hx2 h12 hZ).symm
  exact tendsto_nhds_unique hL hR

end Tower.C6
