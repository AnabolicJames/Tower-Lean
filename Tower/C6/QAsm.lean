import Mathlib
import Tower.C6.QPoly
import Tower.C6.RungC0

/-!
# RungQQa, step Q8: the assembly, and **Lemma QQ, the Bessel side**

With `R(s) = s j(s) = e^{ℓ(s) - a₀ s}` (part 1's `sjS_eq_exp`) and `X(s) = j(s)(s T(s) - H(s))` (`XF_eq_sTS_sub_HS`):
`X - poleQ = R(T - P₆) + [R(P₆ - nodes) - poleQ] + R(nodes - H_M/s) + R(H_M - H)/s`.

* `|nodes - nodesT| ≤ C s²` (`abs_nodesL_sub_nodesT_le`): at each node `|(e^W - 1) - (V + V²/2)| ≤ 2s⁹`
  (`abs_expW_sub_ET_le`, from `ellQ_expansion9`), and `s⁶ w_i` is bounded on `(0, 1]`;
* `|R - RT| ≤ 7 s⁸` (`abs_R_sub_RT_le`; `Real.exp_bound` at order 8 for `e^{-a₀ s}`);
* with the identities of `QPoly.lean` (`RT = RT7 + s⁸Q1`, `nodesT = nT0 + sQ2`,
  `RT7(P₆ - nT0) - poleQ = -a₀⁷/7 - 9ζ(7)/112 + sQ3`) and compactness for the polynomials:
  **`tendsto_main`**: `R(P₆ - nodes) - poleQ → -a₀⁷/7 - 9ζ(7)/112`;
* with `T - P₆ → R₈,₂ + a₀⁷/7`, `|H_M/s - nodes| ≤ C s`, `|H - H_M| ≤ K s²`, `R → 1`:
  **`rungQQa`**: `X(s) - poleQ(s) → R₈,₂ - 9ζ(7)/112`; with the modular side `rungQQb`, **`rungQQ`** (Lemma QQ).
-/

namespace Tower.C6

open Real Filter Topology Set
open Tower.RV6 (a0 a0_pos a0_lt_one zeta5 zN zN_le_two zN_nonneg zN_five ellQ ellQ_zero hasDerivAt_ellQ jS
  sjS_eq_exp tendsto_of_abs_sub_le)

/-! ## Tools -/

/-- A continuous function is bounded on `(0, 1]`. -/
theorem bound_Icc {f : ℝ → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun s hs0 hs1 => ?_⟩
  have h := hC s ⟨hs0.le, hs1⟩
  rwa [Real.norm_eq_abs] at h

theorem zeta_bounds : 0 ≤ zeta3 ∧ zeta3 ≤ 2 ∧ 0 ≤ zeta5 ∧ zeta5 ≤ 2 ∧ 0 ≤ zeta7 ∧ zeta7 ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← zN_three]
    exact zN_nonneg 3
  · rw [← zN_three]
    exact zN_le_two (by norm_num)
  · rw [← zN_five]
    exact zN_nonneg 5
  · rw [← zN_five]
    exact zN_le_two (by norm_num)
  · rw [← zN_seven]
    exact zN_nonneg 7
  · rw [← zN_seven]
    exact zN_le_two (by norm_num)

theorem abs_ellT_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : |ellT x| ≤ x ^ 3 / 5 := by
  obtain ⟨h30, h32, h50, h52, h70, h72⟩ := zeta_bounds
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hx50 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have hx70 : 0 ≤ x ^ 7 := pow_nonneg hx0 7
  have hx5 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
  have hx7 : x ^ 7 ≤ x ^ 3 := pow_le_pow_of_le_one hx0 hx1 (by norm_num)
  have a1 : zeta3 * x ^ 3 ≤ 2 * x ^ 3 := mul_le_mul_of_nonneg_right h32 hx3
  have a2 : zeta5 * x ^ 5 ≤ 2 * x ^ 3 := (mul_le_mul_of_nonneg_right h52 hx50).trans (by linarith)
  have a3 : zeta7 * x ^ 7 ≤ 2 * x ^ 3 := (mul_le_mul_of_nonneg_right h72 hx70).trans (by linarith)
  have b1 : 0 ≤ zeta3 * x ^ 3 := mul_nonneg h30 hx3
  have b2 : 0 ≤ zeta5 * x ^ 5 := mul_nonneg h50 hx50
  have b3 : 0 ≤ zeta7 * x ^ 7 := mul_nonneg h70 hx70
  unfold ellT
  rw [abs_le]
  constructor <;> linarith

theorem abs_ellQ_sub_ellT {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : |ellQ x - ellT x| ≤ x ^ 9 / 64 := by
  have h := ellQ_expansion9 hx0 hx1
  have e : ellQ x - ellT x = ellQ x - zeta3 * x ^ 3 / 12 - zeta5 * x ^ 5 / 80 - zeta7 * x ^ 7 / 448 := by
    unfold ellT
    ring
  rw [e]
  exact h

/-- `|e^y - 1 - y - y²/2| ≤ |y|³` for `|y| ≤ 1`. -/
theorem abs_exp_sub_quad_le {y : ℝ} (hy : |y| ≤ 1) : |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 := by
  have h := Real.exp_bound hy (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial] <;> ring
  rw [e] at h
  have h' : |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 * (2 / 9) :=
    h.trans_eq (by norm_num [Nat.factorial])
  have h3 : 0 ≤ |y| ^ 3 := by positivity
  linarith

/-- If `|W - V| ≤ 3s⁹/64` and `|V| ≤ 3s³/5`, `0 ≤ s ≤ 1`: `|(e^W - 1) - (V + V²/2)| ≤ 2 s⁹`. -/
theorem exp_quad_alg {W V s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hWV : |W - V| ≤ 3 * s ^ 9 / 64)
    (hV : |V| ≤ 3 * s ^ 3 / 5) : |(Real.exp W - 1) - (V + V ^ 2 / 2)| ≤ 2 * s ^ 9 := by
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have hs30 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hs9 : s ^ 9 ≤ s ^ 3 := pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hs90 : 0 ≤ s ^ 9 := pow_nonneg hs0 9
  have hW : |W| ≤ s ^ 3 := by
    rw [abs_le] at hV hWV ⊢
    constructor <;> linarith [hV.1, hV.2, hWV.1, hWV.2]
  have hW1 : |W| ≤ 1 := hW.trans hs3
  have hq := abs_exp_sub_quad_le hW1
  have hW3 : |W| ^ 3 ≤ s ^ 9 := by
    calc |W| ^ 3 ≤ (s ^ 3) ^ 3 := pow_le_pow_left₀ (abs_nonneg W) hW 3
      _ = s ^ 9 := by ring
  have hb : |1 + (W + V) / 2| ≤ 2 := by
    rw [abs_le] at hV hW ⊢
    constructor <;> linarith [hV.1, hV.2, hW.1, hW.2]
  have hD : |(W + W ^ 2 / 2) - (V + V ^ 2 / 2)| ≤ 3 * s ^ 9 / 32 := by
    have e : (W + W ^ 2 / 2) - (V + V ^ 2 / 2) = (W - V) * (1 + (W + V) / 2) := by ring
    rw [e, abs_mul]
    calc |W - V| * |1 + (W + V) / 2| ≤ (3 * s ^ 9 / 64) * 2 :=
          mul_le_mul hWV hb (abs_nonneg _) (by positivity)
      _ = 3 * s ^ 9 / 32 := by ring
  have e2 : (Real.exp W - 1) - (V + V ^ 2 / 2)
      = (Real.exp W - (1 + W + W ^ 2 / 2)) + ((W + W ^ 2 / 2) - (V + V ^ 2 / 2)) := by ring
  rw [e2]
  calc |(Real.exp W - (1 + W + W ^ 2 / 2)) + ((W + W ^ 2 / 2) - (V + V ^ 2 / 2))|
      ≤ |Real.exp W - (1 + W + W ^ 2 / 2)| + |(W + W ^ 2 / 2) - (V + V ^ 2 / 2)| := abs_add_le _ _
    _ ≤ s ^ 9 + 3 * s ^ 9 / 32 := add_le_add (hq.trans hW3) hD
    _ ≤ 2 * s ^ 9 := by linarith

/-- At a node `0 < u < s ≤ 1`: `|(e^{w(u)} - 1) - (V + V²/2)| ≤ 2 s⁹`, `V = ellT(u) + ellT(s-u) - ellT(s)`. -/
theorem abs_expW_sub_ET_le {s u : ℝ} (hu0 : 0 < u) (hus : u < s) (hs1 : s ≤ 1) :
    |(Real.exp (ellQ u + ellQ (s - u) - ellQ s) - 1)
      - ((ellT u + ellT (s - u) - ellT s) + (ellT u + ellT (s - u) - ellT s) ^ 2 / 2)| ≤ 2 * s ^ 9 := by
  have hs0 : 0 < s := by linarith
  have hsu : 0 < s - u := by linarith
  have d1 := abs_ellQ_sub_ellT hu0 (by linarith)
  have d2 := abs_ellQ_sub_ellT hsu (by linarith)
  have d3 := abs_ellQ_sub_ellT hs0 hs1
  have p1 : u ^ 9 ≤ s ^ 9 := pow_le_pow_left₀ hu0.le hus.le 9
  have p2 : (s - u) ^ 9 ≤ s ^ 9 := pow_le_pow_left₀ hsu.le (by linarith) 9
  have v1 := abs_ellT_le hu0.le (by linarith)
  have v2 := abs_ellT_le hsu.le (by linarith)
  have v3 := abs_ellT_le hs0.le hs1
  have q1 : u ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hu0.le hus.le 3
  have q2 : (s - u) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hsu.le (by linarith) 3
  have hWV : |(ellQ u + ellQ (s - u) - ellQ s) - (ellT u + ellT (s - u) - ellT s)| ≤ 3 * s ^ 9 / 64 := by
    rw [abs_le] at d1 d2 d3 ⊢
    constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]
  have hV : |ellT u + ellT (s - u) - ellT s| ≤ 3 * s ^ 3 / 5 := by
    rw [abs_le] at v1 v2 v3 ⊢
    constructor <;> linarith [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2]
  exact exp_quad_alg hs0.le hs1 hWV hV

theorem node_term_le {s c w q D K : ℝ} (hs0 : 0 < s) (hc : 0 ≤ c) (hwq : s ^ 6 * w = q)
    (hq : |q| ≤ K) (hD : |D| ≤ 2 * s ^ 9) : |c / s * w * D| ≤ 2 * c * K * s ^ 2 := by
  have hs6 : 0 < s ^ 6 := pow_pos hs0 6
  have hs7 : 0 < s ^ 7 := pow_pos hs0 7
  have hK : 0 ≤ K := (abs_nonneg q).trans hq
  have hw : w = q / s ^ 6 := by
    rw [← hwq, mul_div_cancel_left₀ w hs6.ne']
  have e : c / s * w * D = c * q * D / s ^ 7 := by
    rw [hw]
    field_simp
    all_goals ring
  rw [e, abs_div, abs_of_pos hs7, div_le_iff₀ hs7, abs_mul, abs_mul, abs_of_nonneg hc]
  calc c * |q| * |D| ≤ c * K * (2 * s ^ 9) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq hc) hD (abs_nonneg _) (by positivity)
    _ = 2 * c * K * s ^ 2 * s ^ 7 := by ring

/-! ## The nodes and `R` against their expansions -/

/-- **`|nodes(s) - nodesT(s)| ≤ C s²`** on `0 < s ≤ 1`. -/
theorem abs_nodesL_sub_nodesT_le :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 → |nodesL s - nodesT s| ≤ C * s ^ 2 := by
  obtain ⟨K1, hK1⟩ := bound_Icc continuous_wq1
  obtain ⟨K2, hK2⟩ := bound_Icc continuous_wq2
  obtain ⟨K3, hK3⟩ := bound_Icc continuous_wq3
  refine ⟨2 * 4 * K1 + 2 * (16 / 3) * K2 + 2 * (64 / 7) * K3, fun s hs0 hs1 => ?_⟩
  have hs : s ≠ 0 := hs0.ne'
  have D1 : |(Real.exp (ellQ (s / 2) + ellQ (s - s / 2) - ellQ s) - 1) - ET1 s| ≤ 2 * s ^ 9 :=
    abs_expW_sub_ET_le (by positivity) (by linarith) hs1
  have D2 : |(Real.exp (ellQ (3 * s / 4) + ellQ (s - 3 * s / 4) - ellQ s) - 1) - ET2 s| ≤ 2 * s ^ 9 :=
    abs_expW_sub_ET_le (by positivity) (by linarith) hs1
  have D3 : |(Real.exp (ellQ (7 * s / 8) + ellQ (s - 7 * s / 8) - ellQ s) - 1) - ET3 s| ≤ 2 * s ^ 9 :=
    abs_expW_sub_ET_le (by positivity) (by linarith) hs1
  have t1 := node_term_le (c := 4) hs0 (by norm_num) (wq1_eq hs) (hK1 s hs0 hs1) D1
  have t2 := node_term_le (c := 16 / 3) hs0 (by norm_num) (wq2_eq hs) (hK2 s hs0 hs1) D2
  have t3 := node_term_le (c := 64 / 7) hs0 (by norm_num) (wq3_eq hs) (hK3 s hs0 hs1) D3
  have e : nodesL s - nodesT s
      = -(4 / s * wn1 s * ((Real.exp (ellQ (s / 2) + ellQ (s - s / 2) - ellQ s) - 1) - ET1 s))
        - 16 / 3 / s * wn2 s * ((Real.exp (ellQ (3 * s / 4) + ellQ (s - 3 * s / 4) - ellQ s) - 1) - ET2 s)
        - 64 / 7 / s * wn3 s * ((Real.exp (ellQ (7 * s / 8) + ellQ (s - 7 * s / 8) - ellQ s) - 1) - ET3 s) := by
    rw [nodesL_eq_exp hs0 hs1]
    unfold nodesT
    ring
  rw [e]
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

/-- **`|e^{ℓ(s) - a₀ s} - RT(s)| ≤ 7 s⁸`** on `0 < s ≤ 1`. -/
theorem abs_R_sub_RT_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    |Real.exp (ellQ s - a0 * s) - RT s| ≤ 7 * s ^ 8 := by
  have ha0 := a0_pos
  have ha1 := a0_lt_one
  have has : 0 < a0 * s := mul_pos ha0 hs0
  have has1 : a0 * s ≤ s := by nlinarith
  have hx : |-(a0 * s)| ≤ 1 := by
    rw [abs_neg, abs_of_pos has]
    linarith
  have hb := Real.exp_bound hx (n := 8) (by norm_num)
  rw [sum_range_eight] at hb
  have hs8 : 0 ≤ s ^ 8 := by positivity
  have h8 : |-(a0 * s)| ^ 8 ≤ s ^ 8 := by
    rw [abs_neg, abs_of_pos has]
    exact pow_le_pow_left₀ has.le has1 8
  have hb' : |Real.exp (-(a0 * s)) - T7 s| ≤ |-(a0 * s)| ^ 8 * (9 / 322560) := by
    unfold T7
    exact hb.trans_eq (by norm_num [Nat.factorial])
  have hT : |Real.exp (-(a0 * s)) - T7 s| ≤ s ^ 8 := by
    have h80 : 0 ≤ |-(a0 * s)| ^ 8 := by positivity
    linarith
  have hl := abs_ellQ_sub_ellT hs0 hs1
  have hT1 := abs_ellT_le hs0.le hs1
  have hs9 : s ^ 9 ≤ s ^ 8 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs91 : s ^ 9 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs81 : s ^ 8 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs90 : 0 ≤ s ^ 9 := by positivity
  have hs30 : 0 ≤ s ^ 3 := by positivity
  have hE : |(Real.exp (ellQ s) - 1) - (ellT s + ellT s ^ 2 / 2)| ≤ 2 * s ^ 9 :=
    exp_quad_alg hs0.le hs1 (hl.trans (by linarith)) (hT1.trans (by linarith))
  have hl1 : ellQ s ≤ 1 := by
    rw [abs_le] at hl hT1
    linarith [hl.1, hl.2, hT1.1, hT1.2]
  have hEl : Real.exp (ellQ s) ≤ 3 :=
    (Real.exp_le_exp.2 hl1).trans (by linarith [Real.exp_one_lt_d9])
  have hEl0 : 0 < Real.exp (ellQ s) := Real.exp_pos _
  have hexp1 : Real.exp (-(a0 * s)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith)
  have hT7 : |T7 s| ≤ 2 := by
    have h0 := Real.exp_pos (-(a0 * s))
    rw [abs_le] at hT ⊢
    constructor <;> linarith [hT.1, hT.2]
  have hR : Real.exp (ellQ s - a0 * s) = Real.exp (ellQ s) * Real.exp (-(a0 * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e : Real.exp (ellQ s - a0 * s) - RT s
      = Real.exp (ellQ s) * (Real.exp (-(a0 * s)) - T7 s)
        + T7 s * ((Real.exp (ellQ s) - 1) - (ellT s + ellT s ^ 2 / 2)) := by
    rw [hR]
    unfold RT
    ring
  rw [e]
  calc |Real.exp (ellQ s) * (Real.exp (-(a0 * s)) - T7 s)
        + T7 s * ((Real.exp (ellQ s) - 1) - (ellT s + ellT s ^ 2 / 2))|
      ≤ |Real.exp (ellQ s) * (Real.exp (-(a0 * s)) - T7 s)|
        + |T7 s * ((Real.exp (ellQ s) - 1) - (ellT s + ellT s ^ 2 / 2))| := abs_add_le _ _
    _ = Real.exp (ellQ s) * |Real.exp (-(a0 * s)) - T7 s|
        + |T7 s| * |(Real.exp (ellQ s) - 1) - (ellT s + ellT s ^ 2 / 2)| := by
        rw [abs_mul, abs_mul, abs_of_pos hEl0]
    _ ≤ 3 * s ^ 8 + 2 * (2 * s ^ 9) :=
        add_le_add (mul_le_mul hEl hT (abs_nonneg _) (by norm_num))
          (mul_le_mul hT7 hE (abs_nonneg _) (by norm_num))
    _ ≤ 7 * s ^ 8 := by linarith

/-! ## The main limit -/

/-- **`R(s)(P₆(s) - nodes(s)) - poleQ(s) → -a₀⁷/7 - 9ζ(7)/112`** as `s → 0+`. -/
theorem tendsto_main :
    Tendsto (fun s : ℝ => Real.exp (ellQ s - a0 * s) * (P6 s - nodesL s) - poleQ s) (𝓝[>] 0)
      (𝓝 (-a0 ^ 7 / 7 - 9 * zeta7 / 112)) := by
  obtain ⟨CN, hCN⟩ := abs_nodesL_sub_nodesT_le
  obtain ⟨C1, hC1⟩ := bound_Icc continuous_Q1
  obtain ⟨C2, hC2⟩ := bound_Icc continuous_Q2
  obtain ⟨C3, hC3⟩ := bound_Icc continuous_Q3
  obtain ⟨CP, hCP⟩ := bound_Icc continuous_PN
  obtain ⟨CR, hCR⟩ := bound_Icc continuous_RT
  refine tendsto_of_abs_sub_le
    (C := |C3| + |C1| * |CP| + |CR| * |C2| + |CR| * |CN| + 7 * (|CP| + |C2| + |CN|)) (fun s hs0 hs1 => ?_)
  show |Real.exp (ellQ s - a0 * s) * (P6 s - nodesL s) - poleQ s - (-a0 ^ 7 / 7 - 9 * zeta7 / 112)|
    ≤ (|C3| + |C1| * |CP| + |CR| * |C2| + |CR| * |CN| + 7 * (|CP| + |C2| + |CN|)) * s
  have hs : s ≠ 0 := hs0.ne'
  have m := main_eq hs
  have r := RT_eq s
  have n := nodesT_eq hs
  have pn := PN_eq hs
  have hid : Real.exp (ellQ s - a0 * s) * (P6 s - nodesL s) - poleQ s - (-a0 ^ 7 / 7 - 9 * zeta7 / 112)
      = s * Q3 s + s * Q1 s * PN s + RT s * (-(s * Q2 s)) + RT s * (nodesT s - nodesL s)
        + (Real.exp (ellQ s - a0 * s) - RT s) * (P6 s - nodesL s) := by
    linear_combination m + (P6 s - nT0 s) * r - RT s * n + s * Q1 s * pn
  rw [hid]
  have q1 := hC1 s hs0 hs1
  have q2 := hC2 s hs0 hs1
  have q3 := hC3 s hs0 hs1
  have qp := hCP s hs0 hs1
  have qr := hCR s hs0 hs1
  have qn := hCN s hs0 hs1
  have qR := abs_R_sub_RT_le hs0 hs1
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs7 : 0 < s ^ 7 := pow_pos hs0 7
  have hs8 : s ^ 8 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs71 : s ^ 7 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hs21 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have b1 : |s * Q3 s| ≤ |C3| * s := by
    rw [abs_mul, abs_of_pos hs0]
    calc s * |Q3 s| ≤ s * |C3| := mul_le_mul_of_nonneg_left (q3.trans (le_abs_self _)) hs0.le
      _ = |C3| * s := by ring
  have b2 : |s * Q1 s * PN s| ≤ |C1| * |CP| * s := by
    rw [abs_mul, abs_mul, abs_of_pos hs0]
    calc s * |Q1 s| * |PN s| ≤ s * |C1| * |CP| :=
          mul_le_mul (mul_le_mul_of_nonneg_left (q1.trans (le_abs_self _)) hs0.le)
            (qp.trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ = |C1| * |CP| * s := by ring
  have b3 : |RT s * (-(s * Q2 s))| ≤ |CR| * |C2| * s := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos hs0]
    calc |RT s| * (s * |Q2 s|) ≤ |CR| * (s * |C2|) :=
          mul_le_mul (qr.trans (le_abs_self _))
            (mul_le_mul_of_nonneg_left (q2.trans (le_abs_self _)) hs0.le) (by positivity) (abs_nonneg _)
      _ = |CR| * |C2| * s := by ring
  have hCNs : CN * s ^ 2 ≤ |CN| * s :=
    calc CN * s ^ 2 ≤ |CN| * s ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |CN| * s := mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)
  have b4 : |RT s * (nodesT s - nodesL s)| ≤ |CR| * |CN| * s := by
    rw [abs_mul, abs_sub_comm]
    calc |RT s| * |nodesL s - nodesT s| ≤ |CR| * (|CN| * s) :=
          mul_le_mul (qr.trans (le_abs_self _)) (qn.trans hCNs) (abs_nonneg _) (abs_nonneg _)
      _ = |CR| * |CN| * s := by ring
  have hP : s ^ 7 * |P6 s - nodesL s| ≤ |CP| + |C2| + |CN| := by
    have e : s ^ 7 * (P6 s - nodesL s) = PN s - s ^ 8 * Q2 s + s ^ 7 * (nodesT s - nodesL s) := by
      linear_combination pn - s ^ 7 * n
    have c1 : |PN s| ≤ |CP| := qp.trans (le_abs_self _)
    have c2 : |s ^ 8 * Q2 s| ≤ |C2| := by
      rw [abs_mul, abs_of_pos (pow_pos hs0 8)]
      calc s ^ 8 * |Q2 s| ≤ 1 * |C2| :=
            mul_le_mul hs8 (q2.trans (le_abs_self _)) (abs_nonneg _) zero_le_one
        _ = |C2| := one_mul _
    have c3 : |s ^ 7 * (nodesT s - nodesL s)| ≤ |CN| := by
      rw [abs_mul, abs_of_pos hs7, abs_sub_comm]
      have hn1 : |nodesL s - nodesT s| ≤ |CN| * 1 :=
        qn.trans (mul_le_mul (le_abs_self _) hs21 (by positivity) (abs_nonneg _))
      calc s ^ 7 * |nodesL s - nodesT s| ≤ 1 * (|CN| * 1) :=
            mul_le_mul hs71 hn1 (abs_nonneg _) zero_le_one
        _ = |CN| := by ring
    rw [← abs_of_pos hs7, ← abs_mul, e]
    rw [abs_le] at c1 c2 c3 ⊢
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]
  have b5 : |(Real.exp (ellQ s - a0 * s) - RT s) * (P6 s - nodesL s)| ≤ 7 * (|CP| + |C2| + |CN|) * s := by
    rw [abs_mul]
    calc |Real.exp (ellQ s - a0 * s) - RT s| * |P6 s - nodesL s|
        ≤ 7 * s ^ 8 * |P6 s - nodesL s| := mul_le_mul_of_nonneg_right qR (abs_nonneg _)
      _ = 7 * s * (s ^ 7 * |P6 s - nodesL s|) := by ring
      _ ≤ 7 * s * (|CP| + |C2| + |CN|) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = 7 * (|CP| + |C2| + |CN|) * s := by ring
  rw [abs_le] at b1 b2 b3 b4 b5 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

/-! ## Lemma QQ, the Bessel side -/

/-- **Lemma QQ, the Bessel side**: `X(s) - poleQ(s) → R₈,₂ - 9ζ(7)/112` as `s → 0+`. -/
theorem rungQQa : RungQQa := by
  obtain ⟨K, hK⟩ := HS_sub_HM_le
  obtain ⟨CN, hCN⟩ := HM_div_sub_nodes_le
  have hR : Tendsto (fun s : ℝ => Real.exp (ellQ s - a0 * s)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : ContinuousAt ellQ 0 := (hasDerivAt_ellQ (by norm_num : |(0 : ℝ)| < 2)).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => ellQ s - a0 * s) 0 := by
      first
        | exact h1.sub (continuousAt_const.mul continuousAt_id)
        | fun_prop
    have h3 : ContinuousAt (fun s : ℝ => Real.exp (ellQ s - a0 * s)) 0 :=
      Real.continuous_exp.continuousAt.comp h2
    have h4 : Tendsto (fun s : ℝ => Real.exp (ellQ s - a0 * s)) (𝓝 0) (𝓝 (Real.exp (ellQ 0 - a0 * 0))) :=
      h3.tendsto
    rw [ellQ_zero, mul_zero, sub_zero, Real.exp_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hT := tendsto_TS_sub_P6
  have hM := tendsto_main
  have h3 : Tendsto (fun s : ℝ => nodesL s - HM s / s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_abs_sub_le (C := CN) (fun s hs0 hs1 => ?_)
    show |nodesL s - HM s / s - 0| ≤ CN * s
    rw [sub_zero, abs_sub_comm]
    exact hCN s hs0 hs1
  have h4 : Tendsto (fun s : ℝ => (HM s - HS s) / s) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_abs_sub_le (C := K) (fun s hs0 hs1 => ?_)
    show |(HM s - HS s) / s - 0| ≤ K * s
    rw [sub_zero, abs_div, abs_of_pos hs0, div_le_iff₀ hs0, abs_sub_comm]
    exact (hK s hs0 hs1).trans_eq (by ring)
  have hsum := ((hR.mul hT).add hM).add ((hR.mul h3).add (hR.mul h4))
  have hlim : (1 : ℝ) * (R82 + a0 ^ 7 / 7) + (-a0 ^ 7 / 7 - 9 * zeta7 / 112) + (1 * 0 + 1 * 0)
      = R82 - 9 * zeta7 / 112 := by ring
  rw [hlim] at hsum
  unfold RungQQa
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  have hs0 : 0 < s := hs.1
  have hs1 : s ≤ 1 := hs.2.le
  have hsj := sjS_eq_exp hs0 (by linarith)
  have hX := XF_eq_sTS_sub_HS hs0 hs1
  show Real.exp (ellQ s - a0 * s) * (TS s - P6 s) + (Real.exp (ellQ s - a0 * s) * (P6 s - nodesL s) - poleQ s)
      + (Real.exp (ellQ s - a0 * s) * (nodesL s - HM s / s) + Real.exp (ellQ s - a0 * s) * ((HM s - HS s) / s))
      = XF s - poleQ s
  rw [hX, ← hsj]
  field_simp
  ring

/-- **Lemma QQ**: `R₈,₂ = (π⁶/64) Q₀₀ + 9ζ(7)/112`, the two limits of `X(s) - poleQ(s)` agreeing. -/
theorem rungQQ : RungQQ := rungQQ_of rungQQa rungQQb

/-- **C6 in Lean now rests on `RungR2` and `RungGram` only.** -/
theorem c6_of_R2_Gram (h2 : RungR2) (hG : RungGram) : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_QQa_Gram h2 rungQQa hG

end Tower.C6
