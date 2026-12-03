import Mathlib
import Tower.C6.T1Terms

/-!
# The Gram rung, step 11 (part 2): the series of `T1` and polynomial bounds

* `exp_neg_le_factorial_div`: `e^{-t} ≤ n!/t^n`; the constant `W2 N = Σ (m+1)^{-N} (n+1)^{-2}`.
* Polynomial bounds at small argument: `twr_zero_le_poly` (`twr 0 c x Y ≤ (c+2)!/(2πY)^{c+2} · x^{-2} · W2 (c+2)`) and
  `mnS_zero_le_poly` (`mnS 0 b y ≤ (b+2)!/(2πy)^{b+2} · W2 (b+2)`).
* The series of `T1`: `SBs a b β y = Σ (ν+1)^b τ(2π(μ+1)β)/(μ+1) e^{-2π(μ+1)(ν+1)y}`; **`hasSum_t1Phi`**: the terms `t1Phi` sum
  to `hT (a+2) x (1/y) / y^{a+2} · SBs a b β y`; **`hasSum_t1Psi`**: the terms `t1Psi` sum to
  `H_{a+1}(β, 1/u) / u^{a+2} · twr b 0 x u` (products of two double series, the second one reindexed by `t1Perm`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `e^{-t} ≤ n!/t^n` for `t > 0`. -/
theorem exp_neg_le_factorial_div (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) ≤ (n.factorial : ℝ) / t ^ n := by
  have h := Real.pow_div_factorial_le_exp t ht.le n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have htn : 0 < t ^ n := pow_pos ht n
  have he : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ he htn, one_mul]
  rw [div_le_iff₀ hf] at h
  linarith

theorem summable_inv_pow_succ {p : ℕ} (hp : 2 ≤ p) : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ p)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (summable_nat_pow_inv.mpr (by omega : 1 < p))
  refine h.congr (fun n => ?_)
  rw [Nat.cast_add, Nat.cast_one]

/-- `W2 N = Σ_{m, n ≥ 1} m^{-N} n^{-2}`. -/
noncomputable def W2 (N : ℕ) : ℝ := ∑' q : ℕ × ℕ, (((q.1 : ℝ) + 1) ^ N)⁻¹ * (((q.2 : ℝ) + 1) ^ 2)⁻¹

theorem summable_norm_inv_pow_succ {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun n : ℕ => ‖(((n : ℝ) + 1) ^ p)⁻¹‖) := by
  refine (summable_inv_pow_succ hp).congr (fun n => ?_)
  have h : (0 : ℝ) ≤ (((n : ℝ) + 1) ^ p)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) _)
  exact (Real.norm_of_nonneg h).symm

theorem summable_W2 {N : ℕ} (hN : 2 ≤ N) :
    Summable (fun q : ℕ × ℕ => (((q.1 : ℝ) + 1) ^ N)⁻¹ * (((q.2 : ℝ) + 1) ^ 2)⁻¹) := by
  have h1 := summable_norm_inv_pow_succ hN
  have h2 := summable_norm_inv_pow_succ (p := 2) (le_refl 2)
  have h := summable_mul_of_summable_norm h1 h2
  exact h

/-- `A^c · K/(C B A)^{c+2} = K/C^{c+2} · B^{-(c+2)} A^{-2}`. -/
theorem pow_div_pow_aux (c : ℕ) {A B C K : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    A ^ c * (K / (C * B * A) ^ (c + 2)) = K / C ^ (c + 2) * ((B ^ (c + 2))⁻¹ * (A ^ 2)⁻¹) := by
  rw [mul_pow, mul_pow, pow_add A c 2]
  have hAc : A ^ c ≠ 0 := pow_ne_zero _ hA.ne'
  have hA2 : A ^ 2 ≠ 0 := pow_ne_zero _ hA.ne'
  have hBn : B ^ (c + 2) ≠ 0 := pow_ne_zero _ hB.ne'
  have hCn : C ^ (c + 2) ≠ 0 := pow_ne_zero _ hC.ne'
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- **`twr 0 c x Y ≤ (c+2)!/(2πY)^{c+2} · x^{-2} · W2 (c+2)`** for `0 < x ≤ 1`, `Y > 0`. -/
theorem twr_zero_le_poly (c : ℕ) {x Y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hY : 0 < Y) :
    twr 0 c x Y ≤ ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2) * (x ^ 2)⁻¹ * W2 (c + 2) := by
  have hS := summable_W2 (N := c + 2) (by omega)
  have hS' := hS.mul_left (((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2) * (x ^ 2)⁻¹)
  have h2πY : 0 < 2 * π * Y := mul_pos (mul_pos two_pos Real.pi_pos) hY
  have hK : 0 ≤ ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg h2πY.le _)
  have hterm : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 0
      * (((p.2 : ℝ) + x) ^ c * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
      ≤ ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2) * (x ^ 2)⁻¹
        * ((((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) := by
    intro p
    have hm : 0 < (p.1 : ℝ) + 1 := by positivity
    have hJ0 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hA : 0 < (p.2 : ℝ) + x := by linarith
    have ht : 0 < 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) :=
      mul_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hm) hY) hA
    have he := exp_neg_le_factorial_div (c + 2) ht
    have step1 : ((p.1 : ℝ) + 1) ^ 0
        * (((p.2 : ℝ) + x) ^ c * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
        ≤ ((p.2 : ℝ) + x) ^ c
          * (((c + 2).factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)) ^ (c + 2)) := by
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left he (pow_nonneg hA.le c)
    have e2 : ((p.2 : ℝ) + x) ^ c
        * (((c + 2).factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x)) ^ (c + 2))
        = ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2)
          * ((((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ * (((p.2 : ℝ) + x) ^ 2)⁻¹) := by
      have ht' : 2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x) = 2 * π * Y * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by
        ring
      rw [ht']
      exact pow_div_pow_aux c hA hm h2πY
    have hx2 : (((p.2 : ℝ) + x) ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← mul_inv]
      have hpos : 0 < x ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := mul_pos (pow_pos hx0 2) (pow_pos (by positivity) 2)
      have h1 : x * ((p.2 : ℝ) + 1) ≤ (p.2 : ℝ) + x := by
        nlinarith [mul_le_mul_of_nonneg_right hx1 hJ0]
      have h2 : 0 ≤ x * ((p.2 : ℝ) + 1) := mul_nonneg hx0.le (by positivity)
      have hle : x ^ 2 * ((p.2 : ℝ) + 1) ^ 2 ≤ ((p.2 : ℝ) + x) ^ 2 :=
        calc x ^ 2 * ((p.2 : ℝ) + 1) ^ 2 = (x * ((p.2 : ℝ) + 1)) ^ 2 := by ring
          _ ≤ ((p.2 : ℝ) + x) ^ 2 := pow_le_pow_left₀ h2 h1 2
      first
        | exact inv_anti₀ hpos hle
        | exact inv_le_inv_of_le hpos hle
        | exact (inv_le_inv₀ (hpos.trans_le hle) hpos).mpr hle
    have hMinv : 0 ≤ (((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ := inv_nonneg.mpr (pow_nonneg hm.le _)
    calc ((p.1 : ℝ) + 1) ^ 0
          * (((p.2 : ℝ) + x) ^ c * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * Y * ((p.2 : ℝ) + x))))
        ≤ ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2)
          * ((((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ * (((p.2 : ℝ) + x) ^ 2)⁻¹) := step1.trans_eq e2
      _ ≤ ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2)
          * ((((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ * ((x ^ 2)⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx2 hMinv) hK
      _ = ((c + 2).factorial : ℝ) / (2 * π * Y) ^ (c + 2) * (x ^ 2)⁻¹
          * ((((p.1 : ℝ) + 1) ^ (c + 2))⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) := by ring
  have hsum := summable_tw 0 c hx0 ⟨le_refl x, hx1⟩ hY
  unfold twr W2
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum hterm hS'

/-- **`mnS 0 b y ≤ (b+2)!/(2πy)^{b+2} · W2 (b+2)`** for `y > 0`. -/
theorem mnS_zero_le_poly (b : ℕ) {y : ℝ} (hy : 0 < y) :
    mnS 0 b y ≤ ((b + 2).factorial : ℝ) / (2 * π * y) ^ (b + 2) * W2 (b + 2) := by
  have hS := summable_W2 (N := b + 2) (by omega)
  have hS' := hS.mul_left (((b + 2).factorial : ℝ) / (2 * π * y) ^ (b + 2))
  have hterm : ∀ p : ℕ × ℕ, ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ b * ew y p
      ≤ ((b + 2).factorial : ℝ) / (2 * π * y) ^ (b + 2)
        * ((((p.1 : ℝ) + 1) ^ (b + 2))⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) := by
    intro p
    have hm : 0 < (p.1 : ℝ) + 1 := by positivity
    have hn : 0 < (p.2 : ℝ) + 1 := by positivity
    have ht : 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y :=
      mul_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hm) hn) hy
    have he := exp_neg_le_factorial_div (b + 2) ht
    have step1 : ((p.1 : ℝ) + 1) ^ 0 * ((p.2 : ℝ) + 1) ^ b * ew y p
        ≤ ((p.2 : ℝ) + 1) ^ b
          * (((b + 2).factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y) ^ (b + 2)) := by
      rw [pow_zero, one_mul]
      exact mul_le_mul_of_nonneg_left he (pow_nonneg hn.le _)
    have e2 : ((p.2 : ℝ) + 1) ^ b
        * (((b + 2).factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y) ^ (b + 2))
        = ((b + 2).factorial : ℝ) / (2 * π * y) ^ (b + 2)
          * ((((p.1 : ℝ) + 1) ^ (b + 2))⁻¹ * (((p.2 : ℝ) + 1) ^ 2)⁻¹) := by
      have ht' : 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) * y = 2 * π * y * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) := by
        ring
      rw [ht']
      exact pow_div_pow_aux b hn hm (mul_pos (mul_pos two_pos Real.pi_pos) hy)
    exact step1.trans_eq e2
  have hsum := summable_mn 0 b hy
  unfold mnS W2
  rw [← tsum_mul_left]
  exact hsum.tsum_le_tsum hterm hS'

/-! ### The series of `T1` -/

/-- The `S2` series: `SBs a b β y = Σ (ν+1)^b τ_{a+1}(2π(μ+1)β)/(μ+1) e^{-2π(μ+1)(ν+1)y}`. -/
noncomputable def SBs (a b : ℕ) (β y : ℝ) : ℝ :=
  ∑' q : ℕ × ℕ, ((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) / ((q.1 : ℝ) + 1)
    * Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) * y))

/-- `H_{j+1}` with the trigonometric factor `trigK`. -/
theorem Hq_eq_trigK (j : ℕ) (x Z : ℝ) :
    Hq (j + 1) x Z = ∑' q : ℕ × ℕ, ((q.1 : ℝ) + 1) ^ j * trigK (j + 1) (2 * π * ((q.1 : ℝ) + 1) * x) * ew Z q := by
  by_cases h : Even (j + 1)
  · rw [Hq_succ_of_even h]
    unfold qc trigK
    refine tsum_congr (fun q => ?_)
    rw [if_pos h, pow_zero, mul_one]
  · rw [Hq_succ_of_odd h]
    unfold qs trigK
    refine tsum_congr (fun q => ?_)
    rw [if_neg h, pow_zero, mul_one]

theorem abs_coef_le {N0 τ M E : ℝ} (hN : 0 ≤ N0) (hτ : |τ| ≤ 1) (hM : 1 ≤ M) (hE : 0 ≤ E) :
    |N0 * τ / M * E| ≤ N0 * E := by
  have hM0 : 0 < M := by linarith
  rw [abs_mul (N0 * τ / M) E, abs_div (N0 * τ) M, abs_mul N0 τ, abs_of_nonneg hN, abs_of_pos hM0,
    abs_of_nonneg hE]
  have h1 : N0 * |τ| ≤ N0 := mul_le_of_le_one_right hN hτ
  have h2 : N0 * |τ| / M ≤ N0 * |τ| := div_le_self (mul_nonneg hN (abs_nonneg τ)) hM
  exact mul_le_mul_of_nonneg_right (h2.trans h1) hE

theorem abs_coef_le2 {N0 τ E : ℝ} (hN : 0 ≤ N0) (hτ : |τ| ≤ 1) (hE : 0 ≤ E) :
    |N0 * τ * E| ≤ N0 * E := by
  rw [abs_mul (N0 * τ) E, abs_mul N0 τ, abs_of_nonneg hN, abs_of_nonneg hE]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hN hτ) hE

/-- **The terms `t1Phi` sum to the `T1` integrand.** -/
theorem hasSum_t1Phi (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (β : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun p => t1Phi a b x β p y) (hT (a + 2) x y⁻¹ / y ^ (a + 2) * SBs a b β y) := by
  have hfs : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + x) ^ (a + 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) / y))) := by
    refine (summable_tw 0 (a + 1) hx0 ⟨le_refl x, hx1⟩ (inv_pos.mpr hy)).congr (fun p => ?_)
    have e : 2 * π * ((p.1 : ℝ) + 1) * y⁻¹ * ((p.2 : ℝ) + x) = 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) / y := by
      rw [div_eq_mul_inv]
      ring
    rw [e, pow_zero, one_mul]
  have hfn : Summable (fun p : ℕ × ℕ => ‖((p.2 : ℝ) + x) ^ (a + 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) / y))‖) := by
    refine hfs.congr (fun p => ?_)
    have hA : 0 ≤ (p.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) p.2; linarith
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg hA _) (Real.exp_pos _).le)).symm
  have hgn : Summable (fun q : ℕ × ℕ => ‖((q.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β)
      / ((q.1 : ℝ) + 1) * Real.exp (-(2 * π * ((q.1 : ℝ) + 1) * ((q.2 : ℝ) + 1) * y))‖) := by
    refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) (summable_mn 0 b hy)
    rw [Real.norm_eq_abs, pow_zero, one_mul]
    exact abs_coef_le (pow_nonneg (by positivity) _) (abs_trigK_le _ _)
      (by have := Nat.cast_nonneg (α := ℝ) q.1; linarith) (Real.exp_pos _).le
  have hprod := tsum_mul_tsum_of_summable_norm hfn hgn
  have hsum := summable_mul_of_summable_norm hfn hgn
  have hH := hsum.hasSum
  rw [← hprod] at hH
  have h2 := hH.div_const (y ^ (a + 2))
  have eT : hT (a + 2) x y⁻¹ = ∑' p : ℕ × ℕ, ((p.2 : ℝ) + x) ^ (a + 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) / y)) := by
    unfold hT
    refine tsum_congr (fun p => ?_)
    rw [div_eq_mul_inv, show a + 2 - 1 = a + 1 by omega]
  have e : (fun p => t1Phi a b x β p y)
      = (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ((z.1.2 : ℝ) + x) ^ (a + 1)
          * Real.exp (-(2 * π * ((z.1.1 : ℝ) + 1) * ((z.1.2 : ℝ) + x) / y))
          * (((z.2.2 : ℝ) + 1) ^ b * trigK (a + 1) (2 * π * ((z.2.1 : ℝ) + 1) * β) / ((z.2.1 : ℝ) + 1)
            * Real.exp (-(2 * π * ((z.2.1 : ℝ) + 1) * ((z.2.2 : ℝ) + 1) * y))) / y ^ (a + 2)) := by
    funext p
    unfold t1Phi
    rw [div_mul_eq_div_div]
    ring
  rw [e, eT]
  unfold SBs
  convert h2 using 1
  ring

/-- The permutation `((m, J), (μ, ν)) ↦ ((μ, m), (ν, J))`. -/
def t1Perm : (ℕ × ℕ) × (ℕ × ℕ) ≃ (ℕ × ℕ) × (ℕ × ℕ) where
  toFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
  invFun z := ((z.1.2, z.2.2), (z.1.1, z.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The terms `t1Psi` sum to the `H`-frame integrand.** -/
theorem hasSum_t1Psi (a b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasSum (fun p => t1Psi a b x β p u) (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 x u) := by
  have hfn : Summable (fun q : ℕ × ℕ =>
      ‖((q.1 : ℝ) + 1) ^ a * trigK (a + 1) (2 * π * ((q.1 : ℝ) + 1) * β) * ew u⁻¹ q‖) := by
    refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) (summable_mn a 0 (inv_pos.mpr hu))
    rw [Real.norm_eq_abs, pow_zero, mul_one]
    exact abs_coef_le2 (pow_nonneg (by positivity) _) (abs_trigK_le _ _) (ew_pos _ _).le
  have hgn : Summable (fun r : ℕ × ℕ => ‖((r.1 : ℝ) + 1) ^ b
      * (((r.2 : ℝ) + x) ^ 0 * Real.exp (-(2 * π * ((r.1 : ℝ) + 1) * u * ((r.2 : ℝ) + x))))‖) := by
    refine (summable_tw b 0 hx0 ⟨le_refl x, hx1⟩ hu).congr (fun r => ?_)
    have hA : 0 ≤ (r.2 : ℝ) + x := by have := Nat.cast_nonneg (α := ℝ) r.2; linarith
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
      (mul_nonneg (pow_nonneg hA _) (Real.exp_pos _).le))).symm
  have hprod := tsum_mul_tsum_of_summable_norm hfn hgn
  have hsum := summable_mul_of_summable_norm hfn hgn
  have hH := hsum.hasSum
  rw [← hprod] at hH
  have h2 := hH.div_const (u ^ (a + 2))
  have h3 := (Equiv.hasSum_iff t1Perm).mpr h2
  rw [Hq_eq_trigK]
  unfold twr
  have e : (fun p => t1Psi a b x β p u)
      = (fun z : (ℕ × ℕ) × (ℕ × ℕ) => ((z.1.1 : ℝ) + 1) ^ a * trigK (a + 1) (2 * π * ((z.1.1 : ℝ) + 1) * β)
          * ew u⁻¹ z.1 * (((z.2.1 : ℝ) + 1) ^ b
            * (((z.2.2 : ℝ) + x) ^ 0 * Real.exp (-(2 * π * ((z.2.1 : ℝ) + 1) * u * ((z.2.2 : ℝ) + x)))))
          / u ^ (a + 2)) ∘ t1Perm := by
    funext p
    show t1Psi a b x β p u
      = ((p.2.1 : ℝ) + 1) ^ a * trigK (a + 1) (2 * π * ((p.2.1 : ℝ) + 1) * β)
          * ew u⁻¹ (p.2.1, p.1.1) * (((p.2.2 : ℝ) + 1) ^ b
            * (((p.1.2 : ℝ) + x) ^ 0 * Real.exp (-(2 * π * ((p.2.2 : ℝ) + 1) * u * ((p.1.2 : ℝ) + x)))))
          / u ^ (a + 2)
    unfold t1Psi ew
    dsimp only
    have e1 : 2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) / u
        = 2 * π * ((p.2.1 : ℝ) + 1) * ((p.1.1 : ℝ) + 1) * u⁻¹ := div_eq_mul_inv _ _
    have e2 : 2 * π * ((p.2.2 : ℝ) + 1) * ((p.1.2 : ℝ) + x) * u
        = 2 * π * ((p.2.2 : ℝ) + 1) * u * ((p.1.2 : ℝ) + x) := by ring
    rw [e1, e2, pow_zero, one_mul]
    ring
  rw [e]
  convert h3 using 1
  ring

end Tower.C6
