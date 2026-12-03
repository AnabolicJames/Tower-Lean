#!/usr/bin/env python3
"""Writes Tower/C6/WordClosed.lean (step 16, part 1 of the Gram rung): the 37 words of fL2 with their single-letter parts in
closed form.

For each word e RI2(L_k(a t), L_l(b t)) the single-letter part sw_i (WordSplit.lean) is

    sw_i = (-1)^ex/pi (corr_i - c_L kap_K(beta) int Z^n H_L(alpha)) [- (B_l/l) M*(lO_k alpha, 2)]
           + (-1)^ex (B_k(alpha)/k) M*(L_l(beta), 2 - k)/(1 - k).

The kappa x Mellin term (A) and the Bernoulli x M* term (D) cancel (AD_i): A by mellin_Hq_* and the Bernoulli Fourier series,
D by the closed forms of M* (MstarSigma, MstarOdd0, MstarLevel1), both multiples of zr(.) B_k(alpha) kap_K(beta).  The T3 term is
M*(lO 3 alpha, 2) = fS 2 alpha/(4 pi^2) or M*(lO 5 alpha, 2) = 0 (MstarOddTwo).  So sw_i = Rw_i (sw_closed_i), Rw_i the correction
and the T3 term.

usage: python3 tools/gen_wordclosed.py  (from the repository root)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_product as G  # noqa: E402
import gen_wordsplit as W  # noqa: E402

OUT = 'Tower/C6/WordClosed.lean'
TY = {1: 't', 2: '2 * t', 3: '3 * t'}

HEAD = r'''import Mathlib
import Tower.C6.MstarOddTwo

/-!
# The Gram rung, step 16 (part 1): the 37 words in closed form

Written by `tools/gen_wordclosed.py`.  The single-letter part `sw_i` of each word (`WordSplit.lean`) contains a `κ × Mellin` term
(A) and a `Bernoulli × M*` term (D).  With the Bernoulli Fourier series (`fC_two`, `fS_three`, `fS_five`), the Mellin transforms
of `H_L` (`mellin_Hq_even`, `mellin_Hq_odd`, the seven values `IH_n_L`) and the closed forms of `M*` of single letters
(`D_*`, from `MstarSigma`, `MstarOdd0`, `MstarLevel1`), both are multiples of `zr(·) B_k(α) κ_K(β)` and **they cancel** (`AD_i`).
With `M*(lO 3 α, 2) = fS 2 α/(4π²)`, `M*(lO 5 α, 2) = 0`: **`sw_closed_i`**: `sw_i t = Rw_i t`, where `Rw_i` is the correction term
(`(α - 1/2) ∫ Z^a H_K(β)` or `-(1/2π) ∫ Z H_1(β)`) and the `T3` term.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Bernoulli Fourier series -/

theorem hasSum_fC_even {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ (2 * i))
      ((-1) ^ (i + 1) * (2 * π) ^ (2 * i) / 2 / ((2 * i).factorial : ℝ) * bernoulliFun (2 * i) x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := i) (by omega) ⟨hx0, hx1⟩
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext m
    push_cast
    ring
  · rw [Finset.sum_range_one]
    have h0 : (0 : ℝ) ^ (2 * i) = 0 := zero_pow (by omega)
    simp only [Nat.cast_zero, h0, div_zero, zero_mul, sub_zero]
    rfl

theorem fC_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 2 x = π ^ 2 * bernoulliFun 2 x := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 2)
      ((-1) ^ (1 + 1) * (2 * π) ^ 2 / 2 / ((Nat.factorial 2 : ℕ) : ℝ) * bernoulliFun 2 x) :=
    hasSum_fC_even (i := 1) le_rfl hx0 hx1
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fS_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 3 x = (2 * π) ^ 3 / 12 * bernoulliFun 3 x := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 3)
      ((-1) ^ (1 + 1) * (2 * π) ^ 3 / 2 / ((Nat.factorial 3 : ℕ) : ℝ) * bernoulliFun 3 x) :=
    hasSum_fS_odd (i := 1) le_rfl hx0 hx1
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring

theorem fS_five {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 5 x = -((2 * π) ^ 5 / 240 * bernoulliFun 5 x) := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 5)
      ((-1) ^ (2 + 1) * (2 * π) ^ 5 / 2 / ((Nat.factorial 5 : ℕ) : ℝ) * bernoulliFun 5 x) :=
    hasSum_fS_odd (i := 2) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring

/-! ### The Mellin transforms of `H_L` -/

theorem mellin_Hq_even {L n k : ℕ} (hL : Even L) (hL1 : 1 ≤ L) (hk2 : 2 ≤ k) (hk : n + 2 = L + k) {x : ℝ} :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq L x Z = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fC k x := by
  have e : ∀ Z : ℝ, Z ^ n * Hq L x Z = Z ^ n * qc (L - 1) 0 x Z := fun Z => by
    unfold Hq
    rw [if_pos hL]
  simp_rw [e]
  rw [mellin_qc (L - 1) 0 n (by omega) (by omega) x, Nat.sub_zero, show n + 1 - (L - 1) = k by omega]

theorem mellin_Hq_odd {L n k : ℕ} (hL : Odd L) (hL1 : 1 ≤ L) (hk2 : 2 ≤ k) (hk : n + 2 = L + k) {x : ℝ} :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq L x Z = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * fS k x := by
  have hL' : ¬ Even L := Nat.not_even_iff_odd.mpr hL
  have e : ∀ Z : ℝ, Z ^ n * Hq L x Z = Z ^ n * qs (L - 1) 0 x Z := fun Z => by
    unfold Hq
    rw [if_neg hL']
  simp_rw [e]
  rw [mellin_qs (L - 1) 0 n (by omega) (by omega) x, Nat.sub_zero, show n + 1 - (L - 1) = k by omega]

theorem IH_2_2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 2 x Z = zr 3 * bernoulliFun 2 x / (4 * π) := by
  rw [mellin_Hq_even (L := 2) (n := 2) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num), fC_two hx0 hx1,
    show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 x Z = 3 * zr 5 * bernoulliFun 2 x / (4 * π ^ 3) := by
  rw [mellin_Hq_even (L := 4) (n := 4) (k := 2) (by decide) (by norm_num) (by norm_num) (by norm_num), fC_two hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_2_1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 2 * Hq 1 x Z = zr 3 * bernoulliFun 3 x / 6 := by
  rw [mellin_Hq_odd (L := 1) (n := 2) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 x Z = zr 5 * bernoulliFun 3 x / (2 * π ^ 2) := by
  rw [mellin_Hq_odd (L := 3) (n := 4) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_6_5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 5 x Z = 15 * zr 7 * bernoulliFun 3 x / (4 * π ^ 4) := by
  rw [mellin_Hq_odd (L := 5) (n := 6) (k := 3) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_three hx0 hx1,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_4_1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 1 x Z = -(zr 5 * bernoulliFun 5 x / 10) := by
  rw [mellin_Hq_odd (L := 1) (n := 4) (k := 5) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_five hx0 hx1,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

theorem IH_6_3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ 6 * Hq 3 x Z = -(3 * zr 7 * bernoulliFun 5 x / (4 * π ^ 2)) := by
  rw [mellin_Hq_odd (L := 3) (n := 6) (k := 5) (by decide) (by norm_num) (by norm_num) (by norm_num), fS_five hx0 hx1,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  first | (field_simp; done) | (field_simp; ring)

/-! ### Constants -/

theorem cl_two : cl 2 = -(4 * π ^ 2) := by
  have h : cl 2 = -(2 * π * sK 1 / ((1 : ℕ) : ℝ)) * cl 1 := rfl
  have h1 : cl 1 = 2 * π := rfl
  rw [h, h1, sK_one]
  push_cast
  ring

theorem cl_three : cl 3 = -(4 * π ^ 3) := by
  have h : cl 3 = -(2 * π * sK 2 / ((2 : ℕ) : ℝ)) * cl 2 := rfl
  rw [h, cl_two, sK_two]
  push_cast
  ring

theorem cl_four : cl 4 = 8 * π ^ 4 / 3 := by
  have h : cl 4 = -(2 * π * sK 3 / ((3 : ℕ) : ℝ)) * cl 3 := rfl
  rw [h, cl_three, sK_three]
  push_cast
  ring

theorem zr_two : zr 2 = π ^ 2 / 6 := by
  have hs := hasSum_zeta_two
  have e : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    hs.summable.tsum_eq_zero_add
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
  rw [hs.tsum_eq, h0, zero_add] at e
  push_cast at e
  unfold zr
  exact e.symm

theorem zr_four : zr 4 = π ^ 4 / 90 := by
  have hs := hasSum_zeta_four
  have e : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 + ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 :=
    hs.summable.tsum_eq_zero_add
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 4 = 0 := by simp
  rw [hs.tsum_eq, h0, zero_add] at e
  push_cast at e
  unfold zr
  exact e.symm

theorem kap0_two : kap0 2 = -1 / 12 := by
  unfold kap0
  rw [neg_div, bernoulli_two_div]
  norm_num

theorem kap0_four : kap0 4 = 1 / 120 := by
  unfold kap0
  rw [neg_div, bernoulli_four_div]
  norm_num

/-! ### `M*` of the second letters, divided by `1 - k` -/

theorem D_lO3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lO 3 β) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)) = -(zr 3 * kap 1 β / (2 * π ^ 2)) := by
  rw [show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, Mstar_lO_zero (l := 3) (by norm_num) (by decide) hβ0 hβ1]
  have hk : kap 1 β = Real.cot (π * β) / 2 := rfl
  rw [hk, show (3 - 1 : ℕ) = 2 from rfl, show (2 / 2 : ℕ) = 1 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lO5 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lO 5 β) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ)) = 3 * zr 5 * kap 1 β / (2 * π ^ 4) := by
  rw [show (2 : ℤ) - ((2 : ℕ) : ℤ) = 0 by norm_num, Mstar_lO_zero (l := 5) (by norm_num) (by decide) hβ0 hβ1]
  have hk : kap 1 β = Real.cot (π * β) / 2 := rfl
  rw [hk, show (5 - 1 : ℕ) = 4 from rfl, show (4 / 2 : ℕ) = 2 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem Mstar_lE_m1 {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE l β) (2 - ((3 : ℕ) : ℤ))
      = -((-1) ^ (l / 2)) * ((l.factorial : ℝ) / (2 * π) ^ (l + 1) * zr (l + 1)) * (-(4 * π ^ 2) * kap 2 β) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_neg (r := 1) hl he hβ0 hβ1 le_rfl odd_one,
    latS_eq 1 hβ0 hβ1, show 1 + l - 1 = l by omega, show (1 + 1 : ℕ) = 2 from rfl, cl_two]

theorem Mstar_lE_m3 {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE l β) (2 - ((5 : ℕ) : ℤ))
      = -((-1) ^ (l / 2)) * (((l + 2).factorial : ℝ) / (2 * π) ^ (l + 2 + 1) * zr (l + 2 + 1))
        * (8 * π ^ 4 / 3 * kap 4 β) := by
  rw [show (2 : ℤ) - ((5 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) by norm_num, Mstar_lE_neg (r := 3) hl he hβ0 hβ1 (by norm_num) (by decide),
    latS_eq 3 hβ0 hβ1, show 3 + l - 1 = l + 2 by omega, show (3 + 1 : ℕ) = 4 from rfl, cl_four]

theorem D_lE2_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 2 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = zr 3 * kap 2 β / (2 * π) := by
  rw [Mstar_lE_m1 (l := 2) (by norm_num) (by decide) hβ0 hβ1, show (2 / 2 : ℕ) = 1 from rfl, show (2 + 1 : ℕ) = 3 from rfl]
  have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE4_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 4 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = -(3 * zr 5 * kap 2 β / (2 * π ^ 3)) := by
  rw [Mstar_lE_m1 (l := 4) (by norm_num) (by decide) hβ0 hβ1, show (4 / 2 : ℕ) = 2 from rfl, show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE6_m1 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 6 β) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = 45 * zr 7 * kap 2 β / (4 * π ^ 5) := by
  rw [Mstar_lE_m1 (l := 6) (by norm_num) (by decide) hβ0 hβ1, show (6 / 2 : ℕ) = 3 from rfl, show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE2_m3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 2 β) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = -(zr 5 * kap 4 β / (2 * π)) := by
  rw [Mstar_lE_m3 (l := 2) (by norm_num) (by decide) hβ0 hβ1, show (2 / 2 : ℕ) = 1 from rfl, show (2 + 2 : ℕ) = 4 from rfl,
    show (4 + 1 : ℕ) = 5 from rfl]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE4_m3 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lE 4 β) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = 15 * zr 7 * kap 4 β / (4 * π ^ 3) := by
  rw [Mstar_lE_m3 (l := 4) (by norm_num) (by decide) hβ0 hβ1, show (4 / 2 : ℕ) = 2 from rfl, show (4 + 2 : ℕ) = 6 from rfl,
    show (6 + 1 : ℕ) = 7 from rfl]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE40_m1 : Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = zr 5 / (8 * π ^ 3) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_four_zero_neg (r := 1) le_rfl,
    show (1 + 3 : ℕ) = 4 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (4 + 1 : ℕ) = 5 from rfl, zr_two]
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE60_m1 : Mstar (lE 6 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ)) = -(15 * zr 7 / (16 * π ^ 5)) := by
  rw [show (2 : ℤ) - ((3 : ℕ) : ℤ) = -((1 : ℕ) : ℤ) by norm_num, Mstar_lE_six_zero_neg (r := 1) le_rfl,
    show (1 + 5 : ℕ) = 6 from rfl, show (1 + 1 : ℕ) = 2 from rfl, show (6 + 1 : ℕ) = 7 from rfl, zr_two]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

theorem D_lE40_m3 : Mstar (lE 4 0) (2 - ((5 : ℕ) : ℤ)) / (1 - ((5 : ℕ) : ℝ)) = zr 7 / (32 * π ^ 3) := by
  rw [show (2 : ℤ) - ((5 : ℕ) : ℤ) = -((3 : ℕ) : ℤ) by norm_num, Mstar_lE_four_zero_neg (r := 3) (by norm_num),
    show (3 + 3 : ℕ) = 6 from rfl, show (3 + 1 : ℕ) = 4 from rfl, show (6 + 1 : ℕ) = 7 from rfl, zr_four]
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hf]
  push_cast
  first | (field_simp; done) | (field_simp; ring)

/-! ### The words -/

'''

IHL = {(2, 2): 'IH_2_2', (4, 4): 'IH_4_4', (2, 1): 'IH_2_1', (4, 3): 'IH_4_3', (6, 5): 'IH_6_5', (4, 1): 'IH_4_1',
       (6, 3): 'IH_6_3'}


def dlemma(d):
    k, l, bp = d['k'], d['l'], d['bp']
    if bp == 0:
        return {(3, 4): 'D_lE40_m1', (3, 6): 'D_lE60_m1', (5, 4): 'D_lE40_m3'}[(k, l)], False
    return {(2, 3): 'D_lO3', (2, 5): 'D_lO5', (3, 2): 'D_lE2_m1', (3, 4): 'D_lE4_m1', (3, 6): 'D_lE6_m1',
            (5, 2): 'D_lE2_m3', (5, 4): 'D_lE4_m3'}[(k, l)], True


def a_expr(d):
    kapt = ('kap0 %d' % d['K']) if d['bp'] == 0 else ('kap %d %s' % (d['K'], d['be']))
    return '(-1) ^ %d / π * (-(%s * (%s * ∫ Z in Ioi (0 : ℝ), Z ^ %d * Hq %d %s Z)))' % (
        d['ex'], W.fnum(d['cLv']), kapt, d['n'], d['L'], d['al'])


def d_expr(d):
    f, g = W.letters(d)
    k = d['k']
    return '(-1) ^ %d * (bernoulliFun %d %s / ((%d : ℕ) : ℝ)) * (Mstar (%s) (2 - ((%d : ℕ) : ℤ)) / (1 - ((%d : ℕ) : ℝ)))' % (
        d['ex'], k, d['al'], k, g, k, k)


def rw_body(d):
    """the closed form Rw_i: correction and T3"""
    c = W.corr(d)
    parts = []
    if c:
        parts.append('(-1) ^ %d / π * (%s)' % (d['ex'], c))
    if d['typ'] == 'OE' and d['k'] == 3:
        parts.append('- (bernoulli %d : ℝ) / ((%d : ℕ) : ℝ) * (fS 2 %s / (4 * π ^ 2))' % (d['l'], d['l'], d['al']))
    if not parts:
        return '0'
    s = parts[0]
    for p in parts[1:]:
        s += '\n  ' + p
    return s


def word(d):
    i = d['i']
    f, g = W.letters(d)
    s = '/-- Word %d: `A + D = 0`. -/\n' % i
    s += 'theorem AD%d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :\n' % i
    s += '    %s\n      + %s = 0 := by\n' % (a_expr(d), d_expr(d))
    s += '  have hα0 : (0 : ℝ) ≤ %s := by linarith\n' % TY[d['ap']]
    s += '  have hα1 : %s ≤ (1 : ℝ) := by linarith\n' % TY[d['ap']]
    dl, needb = dlemma(d)
    if needb:
        s += '  have hβ0 : (0 : ℝ) < %s := by linarith\n' % TY[d['bp']]
        s += '  have hβ1 : %s < (1 : ℝ) := by linarith\n' % TY[d['bp']]
        dcall = '%s hβ0 hβ1' % dl
    else:
        dcall = dl
    rws = ['%s hα0 hα1' % IHL[(d['n'], d['L'])], dcall]
    if d['bp'] == 0:
        rws.append('kap0_two' if d['K'] == 2 else 'kap0_four')
    s += '  have hpi : π ≠ 0 := Real.pi_ne_zero\n'
    s += '  rw [%s]\n' % ', '.join(rws)
    s += '  push_cast\n'
    s += '  first | (field_simp; done) | (field_simp; ring) | ring\n\n'
    s += '/-- The single-letter part of word %d in closed form. -/\n' % i
    s += 'noncomputable def Rw%d (t : ℝ) : ℝ :=\n  %s\n\n' % (i, rw_body(d))
    s += 'theorem sw_closed_%d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : sw%d t = Rw%d t := by\n' % (i, i, i)
    s += '  have h := AD%d ht0 ht1\n' % i
    if d['typ'] == 'OE':
        s += '  have hα0 : (0 : ℝ) < %s := by linarith\n' % TY[d['ap']]
        s += '  have hα1 : %s < (1 : ℝ) := by linarith\n' % TY[d['ap']]
        lem = 'Mstar_lO_three_two' if d['k'] == 3 else 'Mstar_lO_five_two'
        s += '  have h3 := %s hα0 hα1\n' % lem
        s += '  unfold sw%d Rw%d\n' % (i, i)
        s += '  rw [h3]\n'
    else:
        s += '  unfold sw%d Rw%d\n' % (i, i)
    s += '  linear_combination h\n'
    return s


def main():
    words = G.load_words()
    D = [W.word_data(i + 1, w) for i, w in enumerate(words)]
    out = HEAD
    for d in D:
        out += word(d) + '\n'
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    names = ['hasSum_fC_even', 'fC_two', 'fS_three', 'fS_five', 'mellin_Hq_even', 'mellin_Hq_odd'] + sorted(set(IHL.values())) + [
        'cl_two', 'cl_three', 'cl_four', 'zr_two', 'zr_four', 'kap0_two', 'kap0_four', 'D_lO3', 'D_lO5', 'Mstar_lE_m1',
        'Mstar_lE_m3', 'D_lE2_m1', 'D_lE4_m1', 'D_lE6_m1', 'D_lE2_m3', 'D_lE4_m3', 'D_lE40_m1', 'D_lE60_m1', 'D_lE40_m3']
    for d in D:
        names += ['AD%d' % d['i'], 'Rw%d' % d['i'], 'sw_closed_%d' % d['i']]
    print('\n'.join(names))


if __name__ == '__main__':
    main()
