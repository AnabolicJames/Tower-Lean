import Mathlib
import Tower.C6.Laurent

/-!
# The level-one products from the degenerate Fay identity

Written by `gen/gen_fayzero.py`.  `dfay_0` at `(a, ε)` with `ε → 0⁺` (the second point degenerates to the level-one cusp):
`H̃₁(ε) = cot(πε)/2 + 2 qs₀₀(ε)` has a simple pole, so `G(ε) = sin(πε)·(LHS - RHS)` is smooth across `0` and vanishes on `(0, 1 - a)`
(**`fz_G0`**).  Its derivatives `G⁽¹⁾, G⁽²⁾, G⁽³⁾` vanish there too (`deriv_zero_of_eq`, **`fz_G1`** … **`fz_G3`**), and `G⁽³⁾` is continuous
at `0`, so **`fz_G3_at0`**: `G⁽³⁾(0) = 0`.  With `deg0` and `H̃⁰₂ = 2 qc₁₀(0) - 1/12` this is

  **`fay_level1_two`**: `H̃⁰₂ H̃₂(a) = H̃₄(a)/6 + H̃₁(a)H̃₃(a)/2 - qc₂₁(0) - qc₂₁(a)` on `(0, 1)`,

and its `a`-derivative is **`fay_level1_three`**: `H̃⁰₂ H̃₃(a) = H̃₅(a)/6 - (H̃₂(a)H̃₃(a) + H̃₁(a)H̃₄(a))/2 - qs₃₁(a)`.
**`dfay_2x`** is the `x₁`-derivative of `dfay_2` (the mixed derivative of Fay's identity).
-/

namespace Tower.C6

open Real Filter Topology Set

theorem qs_at_zero (a b : ℕ) (Z : ℝ) : qs a b 0 Z = 0 := by
  simp [qs]

theorem sin_mul_Ht1 {y Z : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.sin (π * y) * Ht 1 y Z = Real.cos (π * y) / 2 + 2 * Real.sin (π * y) * qs 0 0 y Z := by
  have hsin : Real.sin (π * y) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy0) (mul_lt_of_lt_one_right Real.pi_pos hy1)).ne'
  have hH : Ht 1 y Z = 2 * qs 0 0 y Z + Real.cot (π * y) / 2 := by
    unfold Ht Hq
    rw [if_neg (by decide : ¬ Even 1), show (1 - 1 : ℕ) = 0 from rfl, kap_one]
  rw [hH, Real.cot_eq_cos_div_sin]
  first | (field_simp; done) | (field_simp; ring)

theorem fz_G0 {a Z y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) (hy0 : 0 < y) (hy1 : a + y < 1) :
    (((-1 : ℝ) / 4)) * Real.sin (π * y)
      + (((1 : ℝ) / 2) * Ht 1 a Z) * Real.cos (π * y)
      + ((2 : ℝ) * qc 0 1 a Z) * Real.sin (π * y)
      + ((2 : ℝ)) * qc 0 1 (a + y) Z * Real.sin (π * y)
      + ((2 : ℝ)) * qc 0 1 y Z * Real.sin (π * y)
      + (((-1 : ℝ) / 2)) * Ht 1 (a + y) Z * Real.cos (π * y)
      + ((-1 : ℝ) * Ht 1 a Z) * Ht 1 (a + y) Z * Real.sin (π * y)
      + ((-2 : ℝ)) * Ht 1 (a + y) Z * qs 0 0 y Z * Real.sin (π * y)
      + ((2 : ℝ) * Ht 1 a Z) * qs 0 0 y Z * Real.sin (π * y) = 0 := by
  have h := dfay_0 (x1 := a) (x2 := y) ha0 hy0 hy1 hZ
  have hS := sin_mul_Ht1 (Z := Z) hy0 (by linarith)
  linear_combination (Ht 1 (a + y) Z - Ht 1 a Z) * hS + Real.sin (π * y) * h

set_option maxHeartbeats 1000000 in
theorem fz_G1 {a Z y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) (hy0 : 0 < y) (hy1 : a + y < 1) :
    (((-1 : ℝ) / 4) * π ^ 1) * Real.cos (π * y)
      + (((1 : ℝ) / 2) * π ^ 1) * Ht 1 (a + y) Z * Real.sin (π * y)
      + ((-1 : ℝ) * π ^ 1) * Ht 2 (a + y) Z * Real.cos (π * y)
      + ((-4 : ℝ) * π ^ 1) * qs 1 1 (a + y) Z * Real.sin (π * y)
      + ((-4 : ℝ) * π ^ 1) * qs 1 1 y Z * Real.sin (π * y)
      + ((2 : ℝ) * π ^ 1 * qc 0 1 a Z) * Real.cos (π * y)
      + ((2 : ℝ) * π ^ 1) * Real.cos (π * y) * qc 0 1 (a + y) Z
      + ((2 : ℝ) * π ^ 1) * Real.cos (π * y) * qc 0 1 y Z
      + (((-1 : ℝ) / 2) * π ^ 1 * Ht 1 a Z) * Real.sin (π * y)
      + ((-1 : ℝ) * π ^ 1 * Ht 1 a Z) * Ht 1 (a + y) Z * Real.cos (π * y)
      + ((-4 : ℝ) * π ^ 1) * Ht 1 (a + y) Z * qc 1 0 y Z * Real.sin (π * y)
      + ((-4 : ℝ) * π ^ 1) * Ht 2 (a + y) Z * qs 0 0 y Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 1 * Ht 1 a Z) * Ht 2 (a + y) Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 1) * Ht 1 (a + y) Z * Real.cos (π * y) * qs 0 0 y Z
      + ((2 : ℝ) * π ^ 1 * Ht 1 a Z) * Real.cos (π * y) * qs 0 0 y Z
      + ((4 : ℝ) * π ^ 1 * Ht 1 a Z) * qc 1 0 y Z * Real.sin (π * y) = 0 := by
  have hp0 : 0 < a + y := by linarith
  have dH1 : HasDerivAt (fun u => Ht 1 (a + u) Z) (1 * (2 * π) * Ht 2 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_one hp0 hy1 hZ
  have dcos : HasDerivAt (fun u => Real.cos (π * u)) (-Real.sin (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).cos
  have dqcA01 : HasDerivAt (fun u => qc 0 1 (a + u) Z) (-(2 * π) * qs 1 1 (a + y) Z) y :=
    hD_qc_add rfl 1 hZ a y
  have dqcE01 : HasDerivAt (fun u => qc 0 1 u Z) (-(2 * π) * qs 1 1 y Z) y :=
    hD_qc rfl 1 hZ y
  have dqsE00 : HasDerivAt (fun u => qs 0 0 u Z) (2 * π * qc 1 0 y Z) y :=
    hD_qs rfl 0 hZ y
  have dsin : HasDerivAt (fun u => Real.sin (π * u)) (Real.cos (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).sin
  have hF := (((((((((dsin.const_mul (((-1 : ℝ) / 4))).fun_add
        (dcos.const_mul (((1 : ℝ) / 2) * Ht 1 a Z))).fun_add
        (dsin.const_mul ((2 : ℝ) * qc 0 1 a Z))).fun_add
        ((dqcA01.fun_mul dsin).const_mul ((2 : ℝ)))).fun_add
        ((dqcE01.fun_mul dsin).const_mul ((2 : ℝ)))).fun_add
        ((dH1.fun_mul dcos).const_mul (((-1 : ℝ) / 2)))).fun_add
        ((dH1.fun_mul dsin).const_mul ((-1 : ℝ) * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dqsE00.fun_mul dsin)).const_mul ((-2 : ℝ)))).fun_add
        ((dqsE00.fun_mul dsin).const_mul ((2 : ℝ) * Ht 1 a Z)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - a) hy0 (by linarith) hF (fun u hu0 hu1 => by
    linear_combination fz_G0 ha0 ha1 hZ hu0 (by linarith))
  linear_combination hu

set_option maxHeartbeats 1000000 in
theorem fz_G2 {a Z y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) (hy0 : 0 < y) (hy1 : a + y < 1) :
    (((1 : ℝ) / 4) * π ^ 2) * Real.sin (π * y)
      + (((1 : ℝ) / 2) * π ^ 2) * Ht 1 (a + y) Z * Real.cos (π * y)
      + ((-8 : ℝ) * π ^ 2) * Real.cos (π * y) * qs 1 1 (a + y) Z
      + ((-8 : ℝ) * π ^ 2) * Real.cos (π * y) * qs 1 1 y Z
      + ((-8 : ℝ) * π ^ 2) * qc 2 1 (a + y) Z * Real.sin (π * y)
      + ((-8 : ℝ) * π ^ 2) * qc 2 1 y Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 2 * qc 0 1 a Z) * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 2) * qc 0 1 (a + y) Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 2) * qc 0 1 y Z * Real.sin (π * y)
      + ((2 : ℝ) * π ^ 2) * Ht 2 (a + y) Z * Real.sin (π * y)
      + ((2 : ℝ) * π ^ 2) * Ht 3 (a + y) Z * Real.cos (π * y)
      + (((-1 : ℝ) / 2) * π ^ 2 * Ht 1 a Z) * Real.cos (π * y)
      + ((1 : ℝ) * π ^ 2 * Ht 1 a Z) * Ht 1 (a + y) Z * Real.sin (π * y)
      + ((-16 : ℝ) * π ^ 2) * Ht 2 (a + y) Z * qc 1 0 y Z * Real.sin (π * y)
      + ((-8 : ℝ) * π ^ 2 * Ht 1 a Z) * qs 2 0 y Z * Real.sin (π * y)
      + ((-8 : ℝ) * π ^ 2) * Ht 1 (a + y) Z * Real.cos (π * y) * qc 1 0 y Z
      + ((-8 : ℝ) * π ^ 2) * Ht 2 (a + y) Z * Real.cos (π * y) * qs 0 0 y Z
      + ((-4 : ℝ) * π ^ 2 * Ht 1 a Z) * Ht 2 (a + y) Z * Real.cos (π * y)
      + ((-2 : ℝ) * π ^ 2 * Ht 1 a Z) * qs 0 0 y Z * Real.sin (π * y)
      + ((2 : ℝ) * π ^ 2) * Ht 1 (a + y) Z * qs 0 0 y Z * Real.sin (π * y)
      + ((4 : ℝ) * π ^ 2 * Ht 1 a Z) * Ht 3 (a + y) Z * Real.sin (π * y)
      + ((8 : ℝ) * π ^ 2 * Ht 1 a Z) * Real.cos (π * y) * qc 1 0 y Z
      + ((8 : ℝ) * π ^ 2) * Ht 1 (a + y) Z * qs 2 0 y Z * Real.sin (π * y)
      + ((8 : ℝ) * π ^ 2) * Ht 3 (a + y) Z * qs 0 0 y Z * Real.sin (π * y) = 0 := by
  have hp0 : 0 < a + y := by linarith
  have dH1 : HasDerivAt (fun u => Ht 1 (a + u) Z) (1 * (2 * π) * Ht 2 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_one hp0 hy1 hZ
  have dH2 : HasDerivAt (fun u => Ht 2 (a + u) Z) ((-1) * (2 * π) * Ht 3 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_two hp0 hy1 hZ
  have dcos : HasDerivAt (fun u => Real.cos (π * u)) (-Real.sin (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).cos
  have dqcA01 : HasDerivAt (fun u => qc 0 1 (a + u) Z) (-(2 * π) * qs 1 1 (a + y) Z) y :=
    hD_qc_add rfl 1 hZ a y
  have dqcE01 : HasDerivAt (fun u => qc 0 1 u Z) (-(2 * π) * qs 1 1 y Z) y :=
    hD_qc rfl 1 hZ y
  have dqcE10 : HasDerivAt (fun u => qc 1 0 u Z) (-(2 * π) * qs 2 0 y Z) y :=
    hD_qc rfl 0 hZ y
  have dqsA11 : HasDerivAt (fun u => qs 1 1 (a + u) Z) (2 * π * qc 2 1 (a + y) Z) y :=
    hD_qs_add rfl 1 hZ a y
  have dqsE00 : HasDerivAt (fun u => qs 0 0 u Z) (2 * π * qc 1 0 y Z) y :=
    hD_qs rfl 0 hZ y
  have dqsE11 : HasDerivAt (fun u => qs 1 1 u Z) (2 * π * qc 2 1 y Z) y :=
    hD_qs rfl 1 hZ y
  have dsin : HasDerivAt (fun u => Real.sin (π * u)) (Real.cos (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).sin
  have hF := ((((((((((((((((dcos.const_mul (((-1 : ℝ) / 4) * π ^ 1)).fun_add
        ((dH1.fun_mul dsin).const_mul (((1 : ℝ) / 2) * π ^ 1))).fun_add
        ((dH2.fun_mul dcos).const_mul ((-1 : ℝ) * π ^ 1))).fun_add
        ((dqsA11.fun_mul dsin).const_mul ((-4 : ℝ) * π ^ 1))).fun_add
        ((dqsE11.fun_mul dsin).const_mul ((-4 : ℝ) * π ^ 1))).fun_add
        (dcos.const_mul ((2 : ℝ) * π ^ 1 * qc 0 1 a Z))).fun_add
        ((dcos.fun_mul dqcA01).const_mul ((2 : ℝ) * π ^ 1))).fun_add
        ((dcos.fun_mul dqcE01).const_mul ((2 : ℝ) * π ^ 1))).fun_add
        (dsin.const_mul (((-1 : ℝ) / 2) * π ^ 1 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul dcos).const_mul ((-1 : ℝ) * π ^ 1 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dqcE10.fun_mul dsin)).const_mul ((-4 : ℝ) * π ^ 1))).fun_add
        ((dH2.fun_mul (dqsE00.fun_mul dsin)).const_mul ((-4 : ℝ) * π ^ 1))).fun_add
        ((dH2.fun_mul dsin).const_mul ((-2 : ℝ) * π ^ 1 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dcos.fun_mul dqsE00)).const_mul ((-2 : ℝ) * π ^ 1))).fun_add
        ((dcos.fun_mul dqsE00).const_mul ((2 : ℝ) * π ^ 1 * Ht 1 a Z))).fun_add
        ((dqcE10.fun_mul dsin).const_mul ((4 : ℝ) * π ^ 1 * Ht 1 a Z)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - a) hy0 (by linarith) hF (fun u hu0 hu1 => by
    linear_combination fz_G1 ha0 ha1 hZ hu0 (by linarith))
  linear_combination hu

set_option maxHeartbeats 1000000 in
theorem fz_G3 {a Z y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) (hy0 : 0 < y) (hy1 : a + y < 1) :
    (((1 : ℝ) / 4) * π ^ 3) * Real.cos (π * y)
      + (((1 : ℝ) / 2) * π ^ 3 * Ht 1 a Z) * Real.sin (π * y)
      + ((-24 : ℝ) * π ^ 3) * Real.cos (π * y) * qc 2 1 (a + y) Z
      + ((-24 : ℝ) * π ^ 3) * Real.cos (π * y) * qc 2 1 y Z
      + ((-6 : ℝ) * π ^ 3) * Ht 3 (a + y) Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 3 * qc 0 1 a Z) * Real.cos (π * y)
      + ((-2 : ℝ) * π ^ 3) * Real.cos (π * y) * qc 0 1 (a + y) Z
      + ((-2 : ℝ) * π ^ 3) * Real.cos (π * y) * qc 0 1 y Z
      + ((3 : ℝ) * π ^ 3) * Ht 2 (a + y) Z * Real.cos (π * y)
      + ((4 : ℝ) * π ^ 3) * Ht 4 (a + y) Z * Real.cos (π * y)
      + ((12 : ℝ) * π ^ 3) * qs 1 1 (a + y) Z * Real.sin (π * y)
      + ((12 : ℝ) * π ^ 3) * qs 1 1 y Z * Real.sin (π * y)
      + ((16 : ℝ) * π ^ 3) * qs 3 1 (a + y) Z * Real.sin (π * y)
      + ((16 : ℝ) * π ^ 3) * qs 3 1 y Z * Real.sin (π * y)
      + (((-1 : ℝ) / 2) * π ^ 3) * Ht 1 (a + y) Z * Real.sin (π * y)
      + ((1 : ℝ) * π ^ 3 * Ht 1 a Z) * Ht 1 (a + y) Z * Real.cos (π * y)
      + ((-48 : ℝ) * π ^ 3) * Ht 2 (a + y) Z * Real.cos (π * y) * qc 1 0 y Z
      + ((-24 : ℝ) * π ^ 3 * Ht 1 a Z) * Real.cos (π * y) * qs 2 0 y Z
      + ((-16 : ℝ) * π ^ 3 * Ht 1 a Z) * qc 3 0 y Z * Real.sin (π * y)
      + ((-12 : ℝ) * π ^ 3 * Ht 1 a Z) * qc 1 0 y Z * Real.sin (π * y)
      + ((-2 : ℝ) * π ^ 3 * Ht 1 a Z) * Real.cos (π * y) * qs 0 0 y Z
      + ((2 : ℝ) * π ^ 3) * Ht 1 (a + y) Z * Real.cos (π * y) * qs 0 0 y Z
      + ((6 : ℝ) * π ^ 3 * Ht 1 a Z) * Ht 2 (a + y) Z * Real.sin (π * y)
      + ((8 : ℝ) * π ^ 3 * Ht 1 a Z) * Ht 4 (a + y) Z * Real.sin (π * y)
      + ((12 : ℝ) * π ^ 3 * Ht 1 a Z) * Ht 3 (a + y) Z * Real.cos (π * y)
      + ((12 : ℝ) * π ^ 3) * Ht 1 (a + y) Z * qc 1 0 y Z * Real.sin (π * y)
      + ((12 : ℝ) * π ^ 3) * Ht 2 (a + y) Z * qs 0 0 y Z * Real.sin (π * y)
      + ((16 : ℝ) * π ^ 3) * Ht 1 (a + y) Z * qc 3 0 y Z * Real.sin (π * y)
      + ((16 : ℝ) * π ^ 3) * Ht 4 (a + y) Z * qs 0 0 y Z * Real.sin (π * y)
      + ((24 : ℝ) * π ^ 3) * Ht 1 (a + y) Z * Real.cos (π * y) * qs 2 0 y Z
      + ((24 : ℝ) * π ^ 3) * Ht 3 (a + y) Z * Real.cos (π * y) * qs 0 0 y Z
      + ((48 : ℝ) * π ^ 3) * Ht 2 (a + y) Z * qs 2 0 y Z * Real.sin (π * y)
      + ((48 : ℝ) * π ^ 3) * Ht 3 (a + y) Z * qc 1 0 y Z * Real.sin (π * y) = 0 := by
  have hp0 : 0 < a + y := by linarith
  have dH1 : HasDerivAt (fun u => Ht 1 (a + u) Z) (1 * (2 * π) * Ht 2 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_one hp0 hy1 hZ
  have dH2 : HasDerivAt (fun u => Ht 2 (a + u) Z) ((-1) * (2 * π) * Ht 3 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_two hp0 hy1 hZ
  have dH3 : HasDerivAt (fun u => Ht 3 (a + u) Z) (1 * (2 * π) * Ht 4 (a + y) Z) y :=
    hD_Ht_add (by norm_num) rfl sK_three hp0 hy1 hZ
  have dcos : HasDerivAt (fun u => Real.cos (π * u)) (-Real.sin (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).cos
  have dqcA01 : HasDerivAt (fun u => qc 0 1 (a + u) Z) (-(2 * π) * qs 1 1 (a + y) Z) y :=
    hD_qc_add rfl 1 hZ a y
  have dqcA21 : HasDerivAt (fun u => qc 2 1 (a + u) Z) (-(2 * π) * qs 3 1 (a + y) Z) y :=
    hD_qc_add rfl 1 hZ a y
  have dqcE01 : HasDerivAt (fun u => qc 0 1 u Z) (-(2 * π) * qs 1 1 y Z) y :=
    hD_qc rfl 1 hZ y
  have dqcE10 : HasDerivAt (fun u => qc 1 0 u Z) (-(2 * π) * qs 2 0 y Z) y :=
    hD_qc rfl 0 hZ y
  have dqcE21 : HasDerivAt (fun u => qc 2 1 u Z) (-(2 * π) * qs 3 1 y Z) y :=
    hD_qc rfl 1 hZ y
  have dqsA11 : HasDerivAt (fun u => qs 1 1 (a + u) Z) (2 * π * qc 2 1 (a + y) Z) y :=
    hD_qs_add rfl 1 hZ a y
  have dqsE00 : HasDerivAt (fun u => qs 0 0 u Z) (2 * π * qc 1 0 y Z) y :=
    hD_qs rfl 0 hZ y
  have dqsE11 : HasDerivAt (fun u => qs 1 1 u Z) (2 * π * qc 2 1 y Z) y :=
    hD_qs rfl 1 hZ y
  have dqsE20 : HasDerivAt (fun u => qs 2 0 u Z) (2 * π * qc 3 0 y Z) y :=
    hD_qs rfl 0 hZ y
  have dsin : HasDerivAt (fun u => Real.sin (π * u)) (Real.cos (π * y) * (π * 1)) y :=
    ((hasDerivAt_id' y).const_mul π).sin
  have hF := ((((((((((((((((((((((((dsin.const_mul (((1 : ℝ) / 4) * π ^ 2)).fun_add
        ((dH1.fun_mul dcos).const_mul (((1 : ℝ) / 2) * π ^ 2))).fun_add
        ((dcos.fun_mul dqsA11).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        ((dcos.fun_mul dqsE11).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        ((dqcA21.fun_mul dsin).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        ((dqcE21.fun_mul dsin).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        (dsin.const_mul ((-2 : ℝ) * π ^ 2 * qc 0 1 a Z))).fun_add
        ((dqcA01.fun_mul dsin).const_mul ((-2 : ℝ) * π ^ 2))).fun_add
        ((dqcE01.fun_mul dsin).const_mul ((-2 : ℝ) * π ^ 2))).fun_add
        ((dH2.fun_mul dsin).const_mul ((2 : ℝ) * π ^ 2))).fun_add
        ((dH3.fun_mul dcos).const_mul ((2 : ℝ) * π ^ 2))).fun_add
        (dcos.const_mul (((-1 : ℝ) / 2) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul dsin).const_mul ((1 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dH2.fun_mul (dqcE10.fun_mul dsin)).const_mul ((-16 : ℝ) * π ^ 2))).fun_add
        ((dqsE20.fun_mul dsin).const_mul ((-8 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dcos.fun_mul dqcE10)).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        ((dH2.fun_mul (dcos.fun_mul dqsE00)).const_mul ((-8 : ℝ) * π ^ 2))).fun_add
        ((dH2.fun_mul dcos).const_mul ((-4 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dqsE00.fun_mul dsin).const_mul ((-2 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dqsE00.fun_mul dsin)).const_mul ((2 : ℝ) * π ^ 2))).fun_add
        ((dH3.fun_mul dsin).const_mul ((4 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dcos.fun_mul dqcE10).const_mul ((8 : ℝ) * π ^ 2 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dqsE20.fun_mul dsin)).const_mul ((8 : ℝ) * π ^ 2))).fun_add
        ((dH3.fun_mul (dqsE00.fun_mul dsin)).const_mul ((8 : ℝ) * π ^ 2)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - a) hy0 (by linarith) hF (fun u hu0 hu1 => by
    linear_combination fz_G2 ha0 ha1 hZ hu0 (by linarith))
  linear_combination hu

set_option maxHeartbeats 1000000 in
theorem fz_G3_at0 {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    ((1 : ℝ) / 4) * π ^ 3
      + (1 : ℝ) * π ^ 3 * Ht 1 a Z * Ht 1 a Z
      + (-24 : ℝ) * π ^ 3 * qc 2 1 a Z
      + (-24 : ℝ) * π ^ 3 * qc 2 1 0 Z
      + (-4 : ℝ) * π ^ 3 * qc 0 1 a Z
      + (-2 : ℝ) * π ^ 3 * qc 0 1 0 Z
      + (3 : ℝ) * π ^ 3 * Ht 2 a Z
      + (4 : ℝ) * π ^ 3 * Ht 4 a Z
      + (-48 : ℝ) * π ^ 3 * qc 1 0 0 Z * Ht 2 a Z
      + (12 : ℝ) * π ^ 3 * Ht 1 a Z * Ht 3 a Z = 0 := by
  have hp0 : 0 < a + 0 := by linarith
  have hy1 : a + 0 < 1 := by linarith
  have dH1 : HasDerivAt (fun u => Ht 1 (a + u) Z) (1 * (2 * π) * Ht 2 (a + 0) Z) 0 :=
    hD_Ht_add (by norm_num) rfl sK_one hp0 hy1 hZ
  have dH2 : HasDerivAt (fun u => Ht 2 (a + u) Z) ((-1) * (2 * π) * Ht 3 (a + 0) Z) 0 :=
    hD_Ht_add (by norm_num) rfl sK_two hp0 hy1 hZ
  have dH3 : HasDerivAt (fun u => Ht 3 (a + u) Z) (1 * (2 * π) * Ht 4 (a + 0) Z) 0 :=
    hD_Ht_add (by norm_num) rfl sK_three hp0 hy1 hZ
  have dH4 : HasDerivAt (fun u => Ht 4 (a + u) Z) ((-1) * (2 * π) * Ht 5 (a + 0) Z) 0 :=
    hD_Ht_add (by norm_num) rfl sK_four hp0 hy1 hZ
  have dcos : HasDerivAt (fun u => Real.cos (π * u)) (-Real.sin (π * 0) * (π * 1)) 0 :=
    ((hasDerivAt_id' 0).const_mul π).cos
  have dqcA01 : HasDerivAt (fun u => qc 0 1 (a + u) Z) (-(2 * π) * qs 1 1 (a + 0) Z) 0 :=
    hD_qc_add rfl 1 hZ a 0
  have dqcA21 : HasDerivAt (fun u => qc 2 1 (a + u) Z) (-(2 * π) * qs 3 1 (a + 0) Z) 0 :=
    hD_qc_add rfl 1 hZ a 0
  have dqcE01 : HasDerivAt (fun u => qc 0 1 u Z) (-(2 * π) * qs 1 1 0 Z) 0 :=
    hD_qc rfl 1 hZ 0
  have dqcE10 : HasDerivAt (fun u => qc 1 0 u Z) (-(2 * π) * qs 2 0 0 Z) 0 :=
    hD_qc rfl 0 hZ 0
  have dqcE21 : HasDerivAt (fun u => qc 2 1 u Z) (-(2 * π) * qs 3 1 0 Z) 0 :=
    hD_qc rfl 1 hZ 0
  have dqcE30 : HasDerivAt (fun u => qc 3 0 u Z) (-(2 * π) * qs 4 0 0 Z) 0 :=
    hD_qc rfl 0 hZ 0
  have dqsA11 : HasDerivAt (fun u => qs 1 1 (a + u) Z) (2 * π * qc 2 1 (a + 0) Z) 0 :=
    hD_qs_add rfl 1 hZ a 0
  have dqsA31 : HasDerivAt (fun u => qs 3 1 (a + u) Z) (2 * π * qc 4 1 (a + 0) Z) 0 :=
    hD_qs_add rfl 1 hZ a 0
  have dqsE00 : HasDerivAt (fun u => qs 0 0 u Z) (2 * π * qc 1 0 0 Z) 0 :=
    hD_qs rfl 0 hZ 0
  have dqsE11 : HasDerivAt (fun u => qs 1 1 u Z) (2 * π * qc 2 1 0 Z) 0 :=
    hD_qs rfl 1 hZ 0
  have dqsE20 : HasDerivAt (fun u => qs 2 0 u Z) (2 * π * qc 3 0 0 Z) 0 :=
    hD_qs rfl 0 hZ 0
  have dqsE31 : HasDerivAt (fun u => qs 3 1 u Z) (2 * π * qc 4 1 0 Z) 0 :=
    hD_qs rfl 1 hZ 0
  have dsin : HasDerivAt (fun u => Real.sin (π * u)) (Real.cos (π * 0) * (π * 1)) 0 :=
    ((hasDerivAt_id' 0).const_mul π).sin
  have hF := (((((((((((((((((((((((((((((((((dcos.const_mul (((1 : ℝ) / 4) * π ^ 3)).fun_add
        (dsin.const_mul (((1 : ℝ) / 2) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dcos.fun_mul dqcA21).const_mul ((-24 : ℝ) * π ^ 3))).fun_add
        ((dcos.fun_mul dqcE21).const_mul ((-24 : ℝ) * π ^ 3))).fun_add
        ((dH3.fun_mul dsin).const_mul ((-6 : ℝ) * π ^ 3))).fun_add
        (dcos.const_mul ((-2 : ℝ) * π ^ 3 * qc 0 1 a Z))).fun_add
        ((dcos.fun_mul dqcA01).const_mul ((-2 : ℝ) * π ^ 3))).fun_add
        ((dcos.fun_mul dqcE01).const_mul ((-2 : ℝ) * π ^ 3))).fun_add
        ((dH2.fun_mul dcos).const_mul ((3 : ℝ) * π ^ 3))).fun_add
        ((dH4.fun_mul dcos).const_mul ((4 : ℝ) * π ^ 3))).fun_add
        ((dqsA11.fun_mul dsin).const_mul ((12 : ℝ) * π ^ 3))).fun_add
        ((dqsE11.fun_mul dsin).const_mul ((12 : ℝ) * π ^ 3))).fun_add
        ((dqsA31.fun_mul dsin).const_mul ((16 : ℝ) * π ^ 3))).fun_add
        ((dqsE31.fun_mul dsin).const_mul ((16 : ℝ) * π ^ 3))).fun_add
        ((dH1.fun_mul dsin).const_mul (((-1 : ℝ) / 2) * π ^ 3))).fun_add
        ((dH1.fun_mul dcos).const_mul ((1 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dH2.fun_mul (dcos.fun_mul dqcE10)).const_mul ((-48 : ℝ) * π ^ 3))).fun_add
        ((dcos.fun_mul dqsE20).const_mul ((-24 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dqcE30.fun_mul dsin).const_mul ((-16 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dqcE10.fun_mul dsin).const_mul ((-12 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dcos.fun_mul dqsE00).const_mul ((-2 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dcos.fun_mul dqsE00)).const_mul ((2 : ℝ) * π ^ 3))).fun_add
        ((dH2.fun_mul dsin).const_mul ((6 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dH4.fun_mul dsin).const_mul ((8 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dH3.fun_mul dcos).const_mul ((12 : ℝ) * π ^ 3 * Ht 1 a Z))).fun_add
        ((dH1.fun_mul (dqcE10.fun_mul dsin)).const_mul ((12 : ℝ) * π ^ 3))).fun_add
        ((dH2.fun_mul (dqsE00.fun_mul dsin)).const_mul ((12 : ℝ) * π ^ 3))).fun_add
        ((dH1.fun_mul (dqcE30.fun_mul dsin)).const_mul ((16 : ℝ) * π ^ 3))).fun_add
        ((dH4.fun_mul (dqsE00.fun_mul dsin)).const_mul ((16 : ℝ) * π ^ 3))).fun_add
        ((dH1.fun_mul (dcos.fun_mul dqsE20)).const_mul ((24 : ℝ) * π ^ 3))).fun_add
        ((dH3.fun_mul (dcos.fun_mul dqsE00)).const_mul ((24 : ℝ) * π ^ 3))).fun_add
        ((dH2.fun_mul (dqsE20.fun_mul dsin)).const_mul ((48 : ℝ) * π ^ 3))).fun_add
        ((dH3.fun_mul (dqcE10.fun_mul dsin)).const_mul ((48 : ℝ) * π ^ 3)))
  have h1 := hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h3 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 _) := h1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - a by linarith)] with u hu
    linear_combination fz_G3 ha0 ha1 hZ hu.1 (by linarith [hu.2]))
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  try beta_reduce at h4
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, add_zero, qs_at_zero] at h4
  linear_combination h4

theorem Ht0_two_eq (Z : ℝ) : Ht0 2 Z = 2 * qc 1 0 0 Z - 1 / 12 := by
  unfold Ht0 Hq kap0
  rw [if_pos (by decide : Even 2), show (2 - 1 : ℕ) = 1 from rfl, bernoulli_two]
  push_cast
  ring

/-- **The level-one product of weight 4**: `H̃⁰₂ H̃₂(a)` from the degenerate Fay expansion. -/
theorem fay_level1_two {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    Ht0 2 Z * Ht 2 a Z = Ht 4 a Z / 6 + Ht 1 a Z * Ht 3 a Z / 2 - qc 2 1 0 Z - qc 2 1 a Z := by
  have h3 := fz_G3_at0 ha0 ha1 hZ
  have h0 := deg0 ha0 ha1 hZ
  have e2 := Ht0_two_eq Z
  have hpi : π ^ 3 ≠ 0 := pow_ne_zero 3 Real.pi_ne_zero
  have h3' : (-4 : ℝ) * qc 0 1 a Z + Ht 1 a Z ^ 2 + 12 * (Ht 1 a Z * Ht 3 a Z) - 48 * (Ht 2 a Z * qc 1 0 0 Z) + 3 * Ht 2 a Z
      + 4 * Ht 4 a Z - 24 * qc 2 1 a Z - 2 * qc 0 1 0 Z - 24 * qc 2 1 0 Z + 1 / 4 = 0 := by
    have h := h3
    have e : π ^ 3 * ((-4 : ℝ) * qc 0 1 a Z + Ht 1 a Z ^ 2 + 12 * (Ht 1 a Z * Ht 3 a Z) - 48 * (Ht 2 a Z * qc 1 0 0 Z)
        + 3 * Ht 2 a Z + 4 * Ht 4 a Z - 24 * qc 2 1 a Z - 2 * qc 0 1 0 Z - 24 * qc 2 1 0 Z + 1 / 4) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp e).resolve_left hpi
  linear_combination (-1 / 24 : ℝ) * h3' + (1 / 24 : ℝ) * h0 + Ht 2 a Z * e2

/-- **The level-one product of weight 5**: the `a`-derivative of `fay_level1_two`. -/
theorem fay_level1_three {a Z : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hZ : 0 < Z) :
    Ht0 2 Z * Ht 3 a Z = Ht 5 a Z / 6 - (Ht 2 a Z * Ht 3 a Z + Ht 1 a Z * Ht 4 a Z) / 2 - qs 3 1 a Z := by
  have dH1 : HasDerivAt (fun u => Ht 1 u Z) (1 * (2 * π) * Ht 2 a Z) a := hD_Ht (by norm_num) rfl sK_one ha0 ha1 hZ
  have dH2 : HasDerivAt (fun u => Ht 2 u Z) ((-1) * (2 * π) * Ht 3 a Z) a := hD_Ht (by norm_num) rfl sK_two ha0 ha1 hZ
  have dH3 : HasDerivAt (fun u => Ht 3 u Z) (1 * (2 * π) * Ht 4 a Z) a := hD_Ht (by norm_num) rfl sK_three ha0 ha1 hZ
  have dH4 : HasDerivAt (fun u => Ht 4 u Z) ((-1) * (2 * π) * Ht 5 a Z) a := hD_Ht (by norm_num) rfl sK_four ha0 ha1 hZ
  have dq : HasDerivAt (fun u => qc 2 1 u Z) (-(2 * π) * qs 3 1 a Z) a := hD_qc rfl 1 hZ a
  have hF := ((((dH2.const_mul (Ht0 2 Z)).fun_sub (dH4.const_mul (1 / 6 : ℝ))).fun_sub
    ((dH1.fun_mul dH3).const_mul (1 / 2 : ℝ))).fun_add (hasDerivAt_const a (qc 2 1 0 Z))).fun_add dq
  have hu := deriv_zero_of_eq (a := 0) (b := 1) ha0 ha1 hF (fun u hu0 hu1 => by
    linear_combination fay_level1_two hu0 hu1 hZ)
  have h2 : (2 * π) * (Ht0 2 Z * Ht 3 a Z - (Ht 5 a Z / 6 - (Ht 2 a Z * Ht 3 a Z + Ht 1 a Z * Ht 4 a Z) / 2
      - qs 3 1 a Z)) = 0 := by
    linear_combination (-1 : ℝ) * hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

/-- **The mixed derivative of Fay's identity**: `(1/(2π)) ∂/∂x₁` of `dfay_2`. -/
theorem dfay_2x {x1 x2 Z : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) (hZ : 0 < Z) :
    Ht 2 x1 Z * Ht 3 x2 Z
      - (Ht 4 (x1 + x2) Z * Ht 1 x2 Z + 2 * (Ht 3 (x1 + x2) Z * Ht 2 x2 Z) + Ht 2 (x1 + x2) Z * Ht 3 x2 Z)
      - (Ht 4 (x1 + x2) Z * Ht 1 x1 Z + Ht 3 (x1 + x2) Z * Ht 2 x1 Z)
      = 2 * qs 3 1 (x1 + x2) Z := by
  have hx1' : x1 < 1 := by linarith
  have hp0 : 0 < x2 + x1 := by linarith
  have hp1 : x2 + x1 < 1 := by linarith
  have dB1 : HasDerivAt (fun u => Ht 1 u Z) (1 * (2 * π) * Ht 2 x1 Z) x1 := hD_Ht (by norm_num) rfl sK_one hx1 hx1' hZ
  have dA1 : HasDerivAt (fun u => Ht 1 (x2 + u) Z) (1 * (2 * π) * Ht 2 (x2 + x1) Z) x1 :=
    hD_Ht_add (by norm_num) rfl sK_one hp0 hp1 hZ
  have dA2 : HasDerivAt (fun u => Ht 2 (x2 + u) Z) ((-1) * (2 * π) * Ht 3 (x2 + x1) Z) x1 :=
    hD_Ht_add (by norm_num) rfl sK_two hp0 hp1 hZ
  have dA3 : HasDerivAt (fun u => Ht 3 (x2 + u) Z) (1 * (2 * π) * Ht 4 (x2 + x1) Z) x1 :=
    hD_Ht_add (by norm_num) rfl sK_three hp0 hp1 hZ
  have dq : HasDerivAt (fun u => qc 2 1 (x2 + u) Z) (-(2 * π) * qs 3 1 (x2 + x1) Z) x1 := hD_qc_add rfl 1 hZ x2 x1
  have hF := ((((dB1.mul_const (Ht 3 x2 Z)).fun_sub (((dA3.mul_const (Ht 1 x2 Z)).fun_add
      ((dA2.mul_const (Ht 2 x2 Z)).const_mul (-2 : ℝ))).fun_add (dA1.mul_const (Ht 3 x2 Z)))).fun_sub
      (dA3.fun_mul dB1)).fun_add ((dq.fun_add (hasDerivAt_const x1 (qc 2 1 x2 Z))).const_mul (2 : ℝ)))
  have hu := deriv_zero_of_eq (a := 0) (b := 1 - x2) hx1 (by linarith) hF (fun u hu0 hu1 => by
    rw [add_comm x2 u]
    linear_combination dfay_2 hu0 hx2 (by linarith) hZ)
  rw [add_comm x2 x1] at hu
  have h2 : (2 * π) * (Ht 2 x1 Z * Ht 3 x2 Z
      - (Ht 4 (x1 + x2) Z * Ht 1 x2 Z + 2 * (Ht 3 (x1 + x2) Z * Ht 2 x2 Z) + Ht 2 (x1 + x2) Z * Ht 3 x2 Z)
      - (Ht 4 (x1 + x2) Z * Ht 1 x1 Z + Ht 3 (x1 + x2) Z * Ht 2 x1 Z)
      - 2 * qs 3 1 (x1 + x2) Z) = 0 := by
    linear_combination hu
  have h3 := (mul_eq_zero.mp h2).resolve_left Real.two_pi_pos.ne'
  linear_combination h3

end Tower.C6
