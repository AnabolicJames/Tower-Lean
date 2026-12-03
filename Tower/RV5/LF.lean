import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV5.Defs
import Tower.RV5.RungA2R
import Tower.RV5.Tw5Zeta
import Tower.RV5.Det5
import Tower.RV5.Tw5Quad2

/-!
# `L(f, 4)` and the conjecture of Rodriguez Villegas for five steps, as a statement

`f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`, the newform of weight 3 and level 15 with complex multiplication by `ℚ(√-15)`.

## The definition

By Jacobi's identity `η(τ)³ = ∑_{n ≥ 0} (-1)ⁿ (2n+1) q^{(2n+1)²/8}`, the coefficient of `q^N` in `f` is

`a_N = ∑_{3x²+5y²=8N} χ(x)χ(y) x y + ∑_{x²+15y²=8N} χ(x)χ(y) x y`   (`x, y ≥ 1`, `χ` the character mod 4).

This file DEFINES the coefficients by that formula (`fCoef`), and `Lf4 = ∑_{N ≥ 1} a_N / N⁴`.  Jacobi's identity is
not proved here: that `fCoef N` is the coefficient of the eta quotient is checked outside Lean (exactly, for `N ≤ 300`),
and inside Lean only through the first values (`fCoef_one` … `fCoef_six`: `1, 1, -3, -3, 5, -3`).

What is proved about the definition: the range of summation is large enough (`theta_range`), `|a_N| ≤ 16 N (N+1)`
(`abs_fCoef_le`; for each `x` at most one `y` contributes), and the series converges (`summable_Lf4`).

## The statements

* `RV5Conj : Prop`: `μ₅ = 6 (√15/(2π))⁵ L(f, 4)`.  **Not proved.  It is an open conjecture.**
* `BM101 : Prop`: `detN5 = (45/(8π²)) L(f, 4)`, (101) of Broadhurst, arXiv:1604.03057.  **Not proved.**
* **`rv5_iff_bm101`**: `RV5Conj ↔ BM101`; **`rv5_iff_bessel`**: `RV5Conj ↔ ∫₀^∞ I₀I₁K₀⁵ dt = (225√15/(224π)) L(f, 4)`;
  **`rv5_iff_r51`**: `RV5Conj ↔ R₅,₁ = (45√15/(32π)) L(f, 4)`.  These are theorems, with no hypotheses.
-/

namespace Tower.RV5

open Real
open Tower.RV6 (besselI0 besselI1 besselK0)

/-! ## The coefficients -/

/-- The character mod 4: `1` at `1`, `-1` at `3`, `0` at even numbers. -/
def chi4 (x : ℕ) : ℤ := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

/-- `∑_{p x² + q y² = 8N} χ(x) χ(y) x y`: for `8 ∣ p + q`, the coefficient of `q^N` in `η(pτ)³ η(qτ)³`
(Jacobi's identity; not proved here). -/
def thetaCoef (p q N : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (2 * N + 2), ∑ y ∈ Finset.range (2 * N + 2),
    if p * x ^ 2 + q * y ^ 2 = 8 * N then chi4 x * chi4 y * ((x : ℤ) * (y : ℤ)) else 0

/-- The coefficient of `q^N` in `f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`. -/
def fCoef (N : ℕ) : ℤ := thetaCoef 3 5 N + thetaCoef 1 15 N

set_option maxRecDepth 100000 in
theorem fCoef_one : fCoef 1 = 1 := by decide

set_option maxRecDepth 100000 in
theorem fCoef_two : fCoef 2 = 1 := by decide

set_option maxRecDepth 100000 in
theorem fCoef_three : fCoef 3 = -3 := by decide

set_option maxRecDepth 100000 in
theorem fCoef_four : fCoef 4 = -3 := by decide

set_option maxRecDepth 100000 in
theorem fCoef_five : fCoef 5 = 5 := by decide

set_option maxRecDepth 100000 in
theorem fCoef_six : fCoef 6 = -3 := by decide

/-- Every solution of `p x² + q y² = 8N` is inside the range of summation of `thetaCoef`. -/
theorem theta_range {p q N x y : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p * x ^ 2 + q * y ^ 2 = 8 * N) :
    x < 2 * N + 2 ∧ y < 2 * N + 2 := by
  have hx : x ^ 2 ≤ 8 * N := by nlinarith [Nat.zero_le (q * y ^ 2), Nat.zero_le (x ^ 2)]
  have hy : y ^ 2 ≤ 8 * N := by nlinarith [Nat.zero_le (p * x ^ 2), Nat.zero_le (y ^ 2)]
  constructor
  · by_contra hc
    have hc' : 2 * N + 2 ≤ x := not_lt.mp hc
    nlinarith
  · by_contra hc
    have hc' : 2 * N + 2 ≤ y := not_lt.mp hc
    nlinarith

theorem abs_chi4_le_one (x : ℕ) : |chi4 x| ≤ 1 := by
  unfold chi4
  split_ifs <;> simp

/-- For a fixed `x` at most one `y` contributes, and its term is at most `4N`. -/
theorem abs_inner_le {p q N M x : ℕ} (hp : 0 < p) (hq : 0 < q) :
    |∑ y ∈ Finset.range M,
        (if p * x ^ 2 + q * y ^ 2 = 8 * N then chi4 x * chi4 y * ((x : ℤ) * (y : ℤ)) else 0)|
      ≤ 4 * (N : ℤ) := by
  by_cases h : ∃ y₀ ∈ Finset.range M, p * x ^ 2 + q * y₀ ^ 2 = 8 * N
  · obtain ⟨y₀, hy₀, he⟩ := h
    rw [Finset.sum_eq_single y₀]
    · simp only [he, ↓reduceIte]
      have hxy : (0 : ℤ) ≤ (x : ℤ) * (y₀ : ℤ) := by positivity
      have h1 : |chi4 x * chi4 y₀ * ((x : ℤ) * (y₀ : ℤ))| ≤ (x : ℤ) * (y₀ : ℤ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hxy]
        have hc : |chi4 x| * |chi4 y₀| ≤ 1 := by
          calc |chi4 x| * |chi4 y₀| ≤ 1 * 1 :=
                mul_le_mul (abs_chi4_le_one x) (abs_chi4_le_one y₀) (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        calc |chi4 x| * |chi4 y₀| * ((x : ℤ) * (y₀ : ℤ)) ≤ 1 * ((x : ℤ) * (y₀ : ℤ)) :=
              mul_le_mul_of_nonneg_right hc hxy
          _ = (x : ℤ) * (y₀ : ℤ) := one_mul _
      have h2 : (x : ℤ) * (y₀ : ℤ) ≤ 4 * (N : ℤ) := by
        have he' : (p : ℤ) * (x : ℤ) ^ 2 + (q : ℤ) * (y₀ : ℤ) ^ 2 = 8 * (N : ℤ) := by exact_mod_cast he
        have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
        have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
        nlinarith [sq_nonneg ((x : ℤ) - (y₀ : ℤ)), sq_nonneg (x : ℤ), sq_nonneg (y₀ : ℤ),
          mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (x : ℤ)),
          mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg (y₀ : ℤ))]
      exact h1.trans h2
    · intro y _ hne
      have hne' : ¬(p * x ^ 2 + q * y ^ 2 = 8 * N) := by
        intro he2
        apply hne
        have h3 : q * y ^ 2 = q * y₀ ^ 2 := Nat.add_left_cancel (he2.trans he.symm)
        have h4 : y ^ 2 = y₀ ^ 2 := Nat.eq_of_mul_eq_mul_left hq h3
        exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h4
      simp only [hne', ↓reduceIte]
    · intro hy
      exact absurd hy₀ hy
  · have h' : ∀ y ∈ Finset.range M, ¬(p * x ^ 2 + q * y ^ 2 = 8 * N) := fun y hy he => h ⟨y, hy, he⟩
    rw [Finset.sum_eq_zero (fun y hy => by simp only [h' y hy, ↓reduceIte]), abs_zero]
    positivity

theorem abs_thetaCoef_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    |thetaCoef p q N| ≤ (2 * (N : ℤ) + 2) * (4 * (N : ℤ)) := by
  unfold thetaCoef
  calc |∑ x ∈ Finset.range (2 * N + 2), ∑ y ∈ Finset.range (2 * N + 2),
          (if p * x ^ 2 + q * y ^ 2 = 8 * N then chi4 x * chi4 y * ((x : ℤ) * (y : ℤ)) else 0)|
      ≤ ∑ x ∈ Finset.range (2 * N + 2), |∑ y ∈ Finset.range (2 * N + 2),
          (if p * x ^ 2 + q * y ^ 2 = 8 * N then chi4 x * chi4 y * ((x : ℤ) * (y : ℤ)) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.range (2 * N + 2), 4 * (N : ℤ) :=
        Finset.sum_le_sum (fun x _ => abs_inner_le hp hq)
    _ = (2 * (N : ℤ) + 2) * (4 * (N : ℤ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- `|a_N| ≤ 16 N (N + 1)`. -/
theorem abs_fCoef_le (N : ℕ) : |fCoef N| ≤ 16 * (N : ℤ) * ((N : ℤ) + 1) := by
  have h1 := abs_thetaCoef_le (p := 3) (q := 5) (by norm_num) (by norm_num) N
  have h2 := abs_thetaCoef_le (p := 1) (q := 15) (by norm_num) (by norm_num) N
  unfold fCoef
  calc |thetaCoef 3 5 N + thetaCoef 1 15 N| ≤ |thetaCoef 3 5 N| + |thetaCoef 1 15 N| := abs_add_le _ _
    _ ≤ (2 * (N : ℤ) + 2) * (4 * (N : ℤ)) + (2 * (N : ℤ) + 2) * (4 * (N : ℤ)) := add_le_add h1 h2
    _ = 16 * (N : ℤ) * ((N : ℤ) + 1) := by ring

/-! ## The L-value -/

/-- The Dirichlet series `∑ a_N / N⁴` converges. -/
theorem summable_Lf4 : Summable (fun n : ℕ => (fCoef (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 4) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 32 * (((n : ℝ) + 1) ^ 2)⁻¹)
    (hasSum_inv_succ_pow_two.summable.mul_left 32) (fun n => ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : |(fCoef (n + 1) : ℝ)| ≤ 32 * ((n : ℝ) + 1) ^ 2 := by
    have h := abs_fCoef_le (n + 1)
    have h' : ((|fCoef (n + 1)| : ℤ) : ℝ) ≤ ((16 * ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) + 1) : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [Int.cast_abs] at h'
    push_cast at h'
    nlinarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hn 4), div_le_iff₀ (pow_pos hn 4)]
  have e : 32 * (((n : ℝ) + 1) ^ 2)⁻¹ * ((n : ℝ) + 1) ^ 4 = 32 * ((n : ℝ) + 1) ^ 2 := by
    field_simp
  rw [e]
  exact h1

/-- **`L(f, 4)`** for `f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`: the sum of `a_N / N⁴` over `N ≥ 1`, with `a_N = fCoef N`. -/
noncomputable def Lf4 : ℝ := ∑' n : ℕ, (fCoef (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 4

theorem hasSum_Lf4 : HasSum (fun n : ℕ => (fCoef (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 4) Lf4 :=
  summable_Lf4.hasSum

/-! ## The statements -/

/-- **The conjecture of Rodriguez Villegas for five steps**: `m(1 + x₁ + x₂ + x₃ + x₄) = 6 (√15/(2π))⁵ L(f, 4)`.
A proposition, not a theorem: it is open. -/
def RV5Conj : Prop := mu5 = 6 * (Real.sqrt 15 / (2 * π)) ^ 5 * Lf4

/-- **(101) of Broadhurst, arXiv:1604.03057**: `detN5 = (45/(8π²)) L(f, 4)`.  A proposition, not a theorem. -/
def BM101 : Prop := detN5 = 45 / (8 * π ^ 2) * Lf4

/-- **The two conjectures are equivalent.** -/
theorem rv5_iff_bm101 : RV5Conj ↔ BM101 := rv5_iff_det Lf4

/-- **`RV5Conj` as a statement about one Bessel integral.** -/
theorem rv5_iff_bessel :
    RV5Conj ↔ ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5
      = 225 * Real.sqrt 15 / (224 * π) * Lf4 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h5 : (Real.sqrt 15 / (2 * π)) ^ 5 = 225 * Real.sqrt 15 / (32 * π ^ 5) := by
    rw [div_pow, sqrt15_pow_five]
    ring
  have key : 6 * (225 * Real.sqrt 15 / (32 * π ^ 5)) * Lf4
      = 42 / π ^ 4 * (225 * Real.sqrt 15 / (224 * π) * Lf4) := by
    field_simp
    ring
  have hc : (42 : ℝ) / π ^ 4 ≠ 0 := by positivity
  unfold RV5Conj
  rw [mu5_eq_bessel, h5, key]
  exact ⟨fun h => mul_left_cancel₀ hc h, fun h => by rw [h]⟩

/-- **`RV5Conj` as a statement about `R₅,₁ = FP ∫₀^∞ I₀K₀⁴ dt/t`.** -/
theorem rv5_iff_r51 : RV5Conj ↔ R51 = 45 * Real.sqrt 15 / (32 * π) * Lf4 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hs : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rw [rv5_iff_bm101, r51_eq_det]
  unfold BM101
  have hc : Real.sqrt 15 * π / 4 ≠ 0 := by positivity
  have key : 45 * Real.sqrt 15 / (32 * π) * Lf4 = Real.sqrt 15 * π / 4 * (45 / (8 * π ^ 2) * Lf4) := by
    field_simp
    ring
  rw [key]
  exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hc h⟩

end Tower.RV5
