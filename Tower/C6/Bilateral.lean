import Mathlib
import Tower.C6.FayPoint

/-!
# The Gram rung, step 9 (part 2): bilateral series and the damped form of Fay's identity

A function `f : ℤ → ℝ` is *tame* for `q ∈ (0, 1)` if it is bounded for `m ≥ 0` and `O(q^{-m})` for `m < 0` (`Tame`); its
bilateral series `BS f z = Σ_{m ∈ ℤ} f(m) z^m` converges absolutely for `q < |z| < 1` (`Tame.summable_norm`).

Products of two such series are double series over `ℤ × ℤ`.  In the coordinates `(m, n)` with the monomial
`z₁^m z₂^{m+n}`:

* `Tame.hasSum_typeA`: `a(m) b(m+n)` sums to `BS a z₁ · BS b z₂`,
* `Tame.hasSum_typeB`: `f(m) g(n)` sums to `BS f (z₁z₂) · BS g z₂`,
* `Tame.hasSum_typeC`: `f(m+n) g(-n)` sums to `BS f (z₁z₂) · BS g z₁`,
* `Tame.hasSum_typeD0/D1/D2`: `[n = 0] h(m)`, `[m = 0] h(n)`, `[m + n = 0] h(m)` sum to `BS h (z₁z₂)`, `BS h z₂`, `BS h z₁`.

**`fay_damped`**: a pointwise identity between coefficients of these six types (the shape of `fayPt_i_j`) gives the
corresponding identity between products of bilateral series, for `q < |z₁|, |z₂|, |z₁z₂|` and `|z₁|, |z₂| < 1`.
-/

namespace Tower.C6

open Real

/-- `f : ℤ → ℝ` is tame for `q`: bounded for `m ≥ 0` and `O(q^{-m})` for `m < 0`. -/
def Tame (q : ℝ) (f : ℤ → ℝ) : Prop := ∃ C : ℝ, ∀ m : ℤ, |f m| ≤ C * min 1 (q ^ (-m))

/-- The bilateral series `Σ_{m ∈ ℤ} f(m) z^m`. -/
noncomputable def BS (f : ℤ → ℝ) (z : ℂ) : ℂ := ∑' m : ℤ, (f m : ℂ) * z ^ m

theorem Tame.const_mul {q : ℝ} {f : ℤ → ℝ} (hf : Tame q f) (c : ℝ) : Tame q (fun m => c * f m) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|c| * C, fun m => ?_⟩
  show |c * f m| ≤ |c| * C * min 1 (q ^ (-m))
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC m) (abs_nonneg c)

/-- Absolute convergence of the bilateral series of a tame function in the annulus `q < |z| < 1`. -/
theorem Tame.summable_norm {q : ℝ} (hq0 : 0 < q) {f : ℤ → ℝ} (hf : Tame q f) {z : ℂ} (hz1 : q < ‖z‖)
    (hz2 : ‖z‖ < 1) : Summable (fun m : ℤ => ‖(f m : ℂ) * z ^ m‖) := by
  obtain ⟨C, hC⟩ := hf
  have hr0 : 0 < ‖z‖ := hq0.trans hz1
  have hC0 : 0 ≤ C := by
    have h := hC 0
    have hmin : min (1 : ℝ) (q ^ (-(0 : ℤ))) = 1 := by simp
    rw [hmin, mul_one] at h
    exact (abs_nonneg _).trans h
  have hnorm : ∀ m : ℤ, ‖(f m : ℂ) * z ^ m‖ = |f m| * ‖z‖ ^ m := by
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow]
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz2).mul_left C)
    show ‖(f (n : ℤ) : ℂ) * z ^ (n : ℤ)‖ ≤ C * ‖z‖ ^ n
    rw [hnorm, zpow_natCast]
    have h1 : |f (n : ℤ)| ≤ C :=
      (hC n).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC0).trans_eq (mul_one C))
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) n)
  · have hρ : q / ‖z‖ < 1 := (div_lt_one hr0).mpr hz1
    have hρ0 : 0 ≤ q / ‖z‖ := (div_pos hq0 hr0).le
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hρ0 hρ).mul_left C)
    show ‖(f (-(n : ℤ)) : ℂ) * z ^ (-(n : ℤ))‖ ≤ C * (q / ‖z‖) ^ n
    rw [hnorm, zpow_neg, zpow_natCast, div_pow]
    have h1 : |f (-(n : ℤ))| ≤ C * q ^ n := by
      refine (hC (-(n : ℤ))).trans ?_
      rw [neg_neg, zpow_natCast]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
    calc |f (-(n : ℤ))| * (‖z‖ ^ n)⁻¹ ≤ C * q ^ n * (‖z‖ ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg (norm_nonneg z) n))
      _ = C * (q ^ n / ‖z‖ ^ n) := by ring

theorem Tame.hasSum_BS {q : ℝ} (hq0 : 0 < q) {f : ℤ → ℝ} (hf : Tame q f) {z : ℂ} (hz1 : q < ‖z‖) (hz2 : ‖z‖ < 1) :
    HasSum (fun m : ℤ => (f m : ℂ) * z ^ m) (BS f z) :=
  (hf.summable_norm hq0 hz1 hz2).of_norm.hasSum

/-- The product of two bilateral series as a double series. -/
theorem Tame.hasSum_mul {q : ℝ} (hq0 : 0 < q) {f g : ℤ → ℝ} (hf : Tame q f) (hg : Tame q g) {z w : ℂ}
    (hz1 : q < ‖z‖) (hz2 : ‖z‖ < 1) (hw1 : q < ‖w‖) (hw2 : ‖w‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((f p.1 : ℂ) * z ^ p.1) * ((g p.2 : ℂ) * w ^ p.2)) (BS f z * BS g w) := by
  have hF : Summable (fun m : ℤ => ‖(f m : ℂ) * z ^ m‖) := hf.summable_norm hq0 hz1 hz2
  have hG : Summable (fun m : ℤ => ‖(g m : ℂ) * w ^ m‖) := hg.summable_norm hq0 hw1 hw2
  have hs : Summable (fun p : ℤ × ℤ => ((f p.1 : ℂ) * z ^ p.1) * ((g p.2 : ℂ) * w ^ p.2)) :=
    summable_mul_of_summable_norm (f := fun m : ℤ => (f m : ℂ) * z ^ m) (g := fun m : ℤ => (g m : ℂ) * w ^ m) hF hG
  have h1 : HasSum (fun m : ℤ => (f m : ℂ) * z ^ m) (BS f z) := hf.hasSum_BS hq0 hz1 hz2
  have h2 : HasSum (fun m : ℤ => (g m : ℂ) * w ^ m) (BS g w) := hg.hasSum_BS hq0 hw1 hw2
  exact HasSum.mul (f := fun m : ℤ => (f m : ℂ) * z ^ m) (g := fun m : ℤ => (g m : ℂ) * w ^ m) h1 h2 hs

/-- The shear `(m, n) ↦ (m, m + n)`. -/
def shearA : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := Prod.ext rfl (by show p.1 + p.2 - p.1 = p.2; omega)
  right_inv p := Prod.ext rfl (by show p.1 + (p.2 - p.1) = p.2; omega)

/-- The involution `(m, n) ↦ (m + n, -n)`. -/
def shearC : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, -p.2)
  invFun p := (p.1 + p.2, -p.2)
  left_inv p := Prod.ext (by show p.1 + p.2 + -p.2 = p.1; omega) (by show - -p.2 = p.2; omega)
  right_inv p := Prod.ext (by show p.1 + p.2 + -p.2 = p.1; omega) (by show - -p.2 = p.2; omega)

/-- Type A: `Σ a(m) b(m+n) z₁^m z₂^{m+n} = BS a z₁ · BS b z₂`. -/
theorem Tame.hasSum_typeA {q : ℝ} (hq0 : 0 < q) {a b : ℤ → ℝ} (ha : Tame q a) (hb : Tame q b) {z1 z2 : ℂ}
    (h11 : q < ‖z1‖) (h12 : ‖z1‖ < 1) (h21 : q < ‖z2‖) (h22 : ‖z2‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((a p.1 * b (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS a z1 * BS b z2) := by
  have h := (Equiv.hasSum_iff shearA).mpr (ha.hasSum_mul hq0 hb h11 h12 h21 h22)
  have e : (fun p : ℤ × ℤ => ((a p.1 * b (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      = (fun p : ℤ × ℤ => ((a p.1 : ℂ) * z1 ^ p.1) * ((b p.2 : ℂ) * z2 ^ p.2)) ∘ shearA := by
    funext p
    show ((a p.1 * b (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
      = ((a p.1 : ℂ) * z1 ^ p.1) * ((b (p.1 + p.2) : ℂ) * z2 ^ (p.1 + p.2))
    rw [Complex.ofReal_mul]
    ring
  rw [e]
  exact h

/-- Type B: `Σ f(m) g(n) z₁^m z₂^{m+n} = BS f (z₁z₂) · BS g z₂`. -/
theorem Tame.hasSum_typeB {q : ℝ} (hq0 : 0 < q) {f g : ℤ → ℝ} (hf : Tame q f) (hg : Tame q g) {z1 z2 : ℂ}
    (hp1 : q < ‖z1 * z2‖) (hp2 : ‖z1 * z2‖ < 1) (h21 : q < ‖z2‖) (h22 : ‖z2‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((f p.1 * g p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS f (z1 * z2) * BS g z2) := by
  have hz2 : z2 ≠ 0 := norm_pos_iff.mp (hq0.trans h21)
  have h := hf.hasSum_mul hq0 hg hp1 hp2 h21 h22
  have e : (fun p : ℤ × ℤ => ((f p.1 * g p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      = fun p : ℤ × ℤ => ((f p.1 : ℂ) * (z1 * z2) ^ p.1) * ((g p.2 : ℂ) * z2 ^ p.2) := by
    funext p
    show ((f p.1 * g p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
      = ((f p.1 : ℂ) * (z1 * z2) ^ p.1) * ((g p.2 : ℂ) * z2 ^ p.2)
    rw [Complex.ofReal_mul, mul_zpow, zpow_add₀ hz2]
    ring
  rw [e]
  exact h

/-- Type C: `Σ f(m+n) g(-n) z₁^m z₂^{m+n} = BS f (z₁z₂) · BS g z₁`. -/
theorem Tame.hasSum_typeC {q : ℝ} (hq0 : 0 < q) {f g : ℤ → ℝ} (hf : Tame q f) (hg : Tame q g) {z1 z2 : ℂ}
    (hp1 : q < ‖z1 * z2‖) (hp2 : ‖z1 * z2‖ < 1) (h11 : q < ‖z1‖) (h12 : ‖z1‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((f (p.1 + p.2) * g (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS f (z1 * z2) * BS g z1) := by
  have hz1 : z1 ≠ 0 := norm_pos_iff.mp (hq0.trans h11)
  have h := (Equiv.hasSum_iff shearC).mpr (hf.hasSum_mul hq0 hg hp1 hp2 h11 h12)
  have e : (fun p : ℤ × ℤ => ((f (p.1 + p.2) * g (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      = (fun p : ℤ × ℤ => ((f p.1 : ℂ) * (z1 * z2) ^ p.1) * ((g p.2 : ℂ) * z1 ^ p.2)) ∘ shearC := by
    funext p
    show ((f (p.1 + p.2) * g (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
      = ((f (p.1 + p.2) : ℂ) * (z1 * z2) ^ (p.1 + p.2)) * ((g (-p.2) : ℂ) * z1 ^ (-p.2))
    have hB : z1 ^ p.2 * (z1 ^ p.2)⁻¹ = 1 := mul_inv_cancel₀ (zpow_ne_zero p.2 hz1)
    rw [Complex.ofReal_mul, mul_zpow, zpow_add₀ hz1, zpow_neg]
    linear_combination (-((f (p.1 + p.2) : ℂ) * (g (-p.2) : ℂ) * z1 ^ p.1 * z2 ^ (p.1 + p.2))) * hB
  rw [e]
  exact h

/-- Type D0: `Σ [n = 0] h(m) z₁^m z₂^{m+n} = BS h (z₁z₂)`. -/
theorem Tame.hasSum_typeD0 {q : ℝ} (hq0 : 0 < q) {h : ℤ → ℝ} (hh : Tame q h) {z1 z2 : ℂ}
    (hp1 : q < ‖z1 * z2‖) (hp2 : ‖z1 * z2‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((if p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS h (z1 * z2)) := by
  have hinj : Function.Injective (fun m : ℤ => ((m, 0) : ℤ × ℤ)) := fun a b hab => (Prod.mk.inj hab).1
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro p hp
    have hp' : p.2 ≠ 0 := by
      intro h0
      exact hp ⟨p.1, Prod.ext rfl h0.symm⟩
    show ((if p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)) = 0
    rw [if_neg hp', Complex.ofReal_zero, zero_mul]
  · have e : (fun p : ℤ × ℤ => ((if p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
          ∘ (fun m : ℤ => ((m, 0) : ℤ × ℤ))
        = fun m : ℤ => (h m : ℂ) * (z1 * z2) ^ m := by
      funext m
      show ((if (0 : ℤ) = 0 then h m else 0 : ℝ) : ℂ) * (z1 ^ m * z2 ^ (m + 0)) = (h m : ℂ) * (z1 * z2) ^ m
      rw [if_pos rfl, add_zero, mul_zpow]
    rw [e]
    exact hh.hasSum_BS hq0 hp1 hp2

/-- Type D1: `Σ [m = 0] h(n) z₁^m z₂^{m+n} = BS h z₂`. -/
theorem Tame.hasSum_typeD1 {q : ℝ} (hq0 : 0 < q) {h : ℤ → ℝ} (hh : Tame q h) {z1 z2 : ℂ}
    (h21 : q < ‖z2‖) (h22 : ‖z2‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((if p.1 = 0 then h p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS h z2) := by
  have hinj : Function.Injective (fun n : ℤ => ((0, n) : ℤ × ℤ)) := fun a b hab => (Prod.mk.inj hab).2
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro p hp
    have hp' : p.1 ≠ 0 := by
      intro h0
      exact hp ⟨p.2, Prod.ext h0.symm rfl⟩
    show ((if p.1 = 0 then h p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)) = 0
    rw [if_neg hp', Complex.ofReal_zero, zero_mul]
  · have e : (fun p : ℤ × ℤ => ((if p.1 = 0 then h p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
          ∘ (fun n : ℤ => ((0, n) : ℤ × ℤ))
        = fun n : ℤ => (h n : ℂ) * z2 ^ n := by
      funext n
      show ((if (0 : ℤ) = 0 then h n else 0 : ℝ) : ℂ) * (z1 ^ (0 : ℤ) * z2 ^ (0 + n)) = (h n : ℂ) * z2 ^ n
      rw [if_pos rfl, zpow_zero, one_mul, zero_add]
    rw [e]
    exact hh.hasSum_BS hq0 h21 h22

/-- Type D2: `Σ [m + n = 0] h(m) z₁^m z₂^{m+n} = BS h z₁`. -/
theorem Tame.hasSum_typeD2 {q : ℝ} (hq0 : 0 < q) {h : ℤ → ℝ} (hh : Tame q h) {z1 z2 : ℂ}
    (h11 : q < ‖z1‖) (h12 : ‖z1‖ < 1) :
    HasSum (fun p : ℤ × ℤ => ((if p.1 + p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS h z1) := by
  have hinj : Function.Injective (fun m : ℤ => ((m, -m) : ℤ × ℤ)) := fun a b hab => (Prod.mk.inj hab).1
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro p hp
    have hp' : p.1 + p.2 ≠ 0 := by
      intro h0
      exact hp ⟨p.1, Prod.ext rfl (by show -p.1 = p.2; omega)⟩
    show ((if p.1 + p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)) = 0
    rw [if_neg hp', Complex.ofReal_zero, zero_mul]
  · have e : (fun p : ℤ × ℤ => ((if p.1 + p.2 = 0 then h p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
          ∘ (fun m : ℤ => ((m, -m) : ℤ × ℤ))
        = fun m : ℤ => (h m : ℂ) * z1 ^ m := by
      funext m
      show ((if m + -m = 0 then h m else 0 : ℝ) : ℂ) * (z1 ^ m * z2 ^ (m + -m)) = (h m : ℂ) * z1 ^ m
      rw [if_pos (add_neg_cancel m), add_neg_cancel, zpow_zero, mul_one]
    rw [e]
    exact hh.hasSum_BS hq0 h11 h12

/-- **The damped form of Fay's identity.**  A pointwise identity between the coefficients (types A, B, C and the three
lines) gives the identity between the products of the bilateral series. -/
theorem fay_damped {q : ℝ} (hq0 : 0 < q) {NA NB NC : ℕ}
    {A B : Fin NA → ℤ → ℝ} {F G : Fin NB → ℤ → ℝ} {F' G' : Fin NC → ℤ → ℝ} {h0 h1 h2 : ℤ → ℝ}
    (hA : ∀ i, Tame q (A i)) (hB : ∀ i, Tame q (B i)) (hF : ∀ i, Tame q (F i)) (hG : ∀ i, Tame q (G i))
    (hF' : ∀ i, Tame q (F' i)) (hG' : ∀ i, Tame q (G' i))
    (hh0 : Tame q h0) (hh1 : Tame q h1) (hh2 : Tame q h2)
    (hpt : ∀ m n : ℤ, ∑ i, A i m * B i (m + n)
        = (if n = 0 then h0 m else 0) + (if m = 0 then h1 n else 0) + (if m + n = 0 then h2 m else 0)
          + ∑ i, F i m * G i n + ∑ i, F' i (m + n) * G' i (-n))
    {z1 z2 : ℂ} (h11 : q < ‖z1‖) (h12 : ‖z1‖ < 1) (h21 : q < ‖z2‖) (h22 : ‖z2‖ < 1) (hp1 : q < ‖z1 * z2‖) :
    ∑ i, BS (A i) z1 * BS (B i) z2
      = BS h0 (z1 * z2) + BS h1 z2 + BS h2 z1 + ∑ i, BS (F i) (z1 * z2) * BS (G i) z2
        + ∑ i, BS (F' i) (z1 * z2) * BS (G' i) z1 := by
  have hp2 : ‖z1 * z2‖ < 1 := by
    rw [norm_mul]
    calc ‖z1‖ * ‖z2‖ ≤ ‖z1‖ * 1 := mul_le_mul_of_nonneg_left h22.le (norm_nonneg z1)
      _ = ‖z1‖ := mul_one _
      _ < 1 := h12
  have hL : HasSum (fun p : ℤ × ℤ => ∑ i, ((A i p.1 * B i (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (∑ i, BS (A i) z1 * BS (B i) z2) :=
    hasSum_sum fun i _ => (hA i).hasSum_typeA hq0 (hB i) h11 h12 h21 h22
  have hR : HasSum (fun p : ℤ × ℤ =>
        ((if p.2 = 0 then h0 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 = 0 then h1 p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 + p.2 = 0 then h2 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F i p.1 * G i p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F' i (p.1 + p.2) * G' i (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      (BS h0 (z1 * z2) + BS h1 z2 + BS h2 z1 + ∑ i, BS (F i) (z1 * z2) * BS (G i) z2
        + ∑ i, BS (F' i) (z1 * z2) * BS (G' i) z1) :=
    ((((hh0.hasSum_typeD0 hq0 hp1 hp2).add (hh1.hasSum_typeD1 hq0 h21 h22)).add
      (hh2.hasSum_typeD2 hq0 h11 h12)).add
      (hasSum_sum fun i _ => (hF i).hasSum_typeB hq0 (hG i) hp1 hp2 h21 h22)).add
      (hasSum_sum fun i _ => (hF' i).hasSum_typeC hq0 (hG' i) hp1 hp2 h11 h12)
  refine hL.unique ?_
  have e : (fun p : ℤ × ℤ => ∑ i, ((A i p.1 * B i (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)))
      = fun p : ℤ × ℤ =>
        ((if p.2 = 0 then h0 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 = 0 then h1 p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 + p.2 = 0 then h2 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F i p.1 * G i p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F' i (p.1 + p.2) * G' i (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2)) := by
    funext p
    show ∑ i, ((A i p.1 * B i (p.1 + p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
      = ((if p.2 = 0 then h0 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 = 0 then h1 p.2 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ((if p.1 + p.2 = 0 then h2 p.1 else 0 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F i p.1 * G i p.2 : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
          + ∑ i, ((F' i (p.1 + p.2) * G' i (-p.2) : ℝ) : ℂ) * (z1 ^ p.1 * z2 ^ (p.1 + p.2))
    have hc := congrArg (fun x : ℝ => (x : ℂ)) (hpt p.1 p.2)
    simp only [Complex.ofReal_add, Complex.ofReal_sum] at hc
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hc]
    ring
  rw [e]
  exact hR

end Tower.C6
