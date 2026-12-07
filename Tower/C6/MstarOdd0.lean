import Mathlib
import Tower.C6.MstarSigma

/-!
# The Gram rung, step 14 (part 5): `M*` of an odd letter at `w = 0`

(i) **`Mstar_sigma0`**: for `IsPP f (C c X^l) (C 0)` with `l ≥ 1`, `M*(f, 0) = ∫₀^∞ (f(y) - c y^{-l}) y^{-1} dy`.
(ii) **`hT_pair_bound`**: the mean value theorem in the lattice variable `s ↦ Z^n s^n e^{-csZ}` on `[J + μ, J + 1]`,
`μ = min(x, 1-x)`, bounds a paired term of `hT(x) - hT(1-x)` by `Z^n e^{-c(J+μ)Z}`-type terms.
(iii) **`mellin_hT_diff0`**: for `n ≥ 1` and `0 < x < 1`,
`∫₀^∞ Z^n (hT (n+1) x Z - hT (n+1) (1-x) Z) dZ = n!/(2π)^{n+1} zr(n+1) latS 1 x` (paired terms; the `J`-sum converges only
after pairing).
(iv) **`Mstar_lO_zero`**: for odd `l ≥ 3`, `0 < β < 1`:
`M*(lO l β, 0) = -(-1)^{(l-1)/2} (l-1)!/(2π)^l zr(l) π cot(πβ)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`M*` at `w = 0` through the remainder at `0`**, when the expansion at `∞` vanishes. -/
theorem Mstar_sigma0 {f : ℝ → ℝ} {c : ℝ} {l : ℕ} (hl : 1 ≤ l)
    (hf : IsPP f (Polynomial.C c * Polynomial.X ^ l) (Polynomial.C 0)) :
    Mstar f 0 = ∫ y in Ioi 0, (f y - c * y⁻¹ ^ l) * y ^ ((0 : ℤ) - 1) := by
  have hA : ∀ y : ℝ, (Polynomial.C c * Polynomial.X ^ l).eval y⁻¹ = c * y⁻¹ ^ l := fun y => by simp
  have hB : ∀ y : ℝ, (Polynomial.C (0 : ℝ)).eval y = 0 := fun y => by simp
  have htop := hf.integrableOn_top 0
  have hbot := hf.integrableOn_bot 0
  simp only [hA, hB] at htop hbot
  have i2 : IntegrableOn (fun y : ℝ => y ^ ((0 : ℤ) - 1 - (l : ℤ))) (Ioi 1) := integrableOn_Ioi_one_zpow (by omega)
  have eR : ∀ y ∈ Ioi (1 : ℝ), (f y - 0) * y ^ ((0 : ℤ) - 1) - c * y ^ ((0 : ℤ) - 1 - (l : ℤ))
      = (f y - c * y⁻¹ ^ l) * y ^ ((0 : ℤ) - 1) := by
    intro y hy
    have hy0 : y ≠ 0 := (lt_trans one_pos (show (1 : ℝ) < y from hy)).ne'
    rw [zpow_sub_nat_eq hy0 0 l]
    ring
  have iC : IntegrableOn (fun y : ℝ => c * y ^ ((0 : ℤ) - 1 - (l : ℤ))) (Ioi 1) := Integrable.const_mul i2 c
  have iS : IntegrableOn (fun y => (f y - 0) * y ^ ((0 : ℤ) - 1) - c * y ^ ((0 : ℤ) - 1 - (l : ℤ))) (Ioi 1) :=
    Integrable.sub htop iC
  have iR1 : IntegrableOn (fun y => (f y - c * y⁻¹ ^ l) * y ^ ((0 : ℤ) - 1)) (Ioi 1) :=
    iS.congr_fun (fun y hy => eR y hy) measurableSet_Ioi
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI : ∫ y in Ioi (1 : ℝ), y ^ ((0 : ℤ) - 1 - (l : ℤ)) = 1 / (l : ℝ) := by
    rw [integral_Ioi_one_zpow (by omega)]
    have e : (((0 : ℤ) - 1 - (l : ℤ) : ℤ) : ℝ) + 1 = -(l : ℝ) := by push_cast; ring
    rw [e, div_neg, neg_div, neg_neg]
  have htop_val : ∫ y in Ioi (1 : ℝ), (f y - c * y⁻¹ ^ l) * y ^ ((0 : ℤ) - 1)
      = (∫ y in Ioi (1 : ℝ), (f y - 0) * y ^ ((0 : ℤ) - 1)) - c * (1 / (l : ℝ)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi eR, integral_sub htop iC, integral_const_mul, hI]
  have hpI : polInf (Polynomial.C (0 : ℝ)) 0 = 0 := by
    have h := polInf_CX 0 0 0
    rw [pow_zero, mul_one] at h
    rw [h]
    simp
  have hpZ : polZero (Polynomial.C c * Polynomial.X ^ l) 0 = -(c / (l : ℝ)) := by
    rw [polZero_CX, if_neg (by omega)]
    have e : (((0 : ℤ) - (l : ℤ) : ℤ) : ℝ) = -(l : ℝ) := by push_cast; ring
    rw [e, div_neg]
  rw [hf.Mstar_eq 0]
  unfold MsAB
  simp only [hA, hB]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hbot iR1, htop_val, hpI, hpZ]
  ring

/-! ### The paired terms -/

/-- **Mean value bound for a paired term.** -/
theorem hT_pair_bound (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (J : ℕ) {c Z : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z) :
    |Z ^ n * (((J : ℝ) + x) ^ n * Real.exp (-(c * ((J : ℝ) + x) * Z)))
      - Z ^ n * (((J : ℝ) + (1 - x)) ^ n * Real.exp (-(c * ((J : ℝ) + (1 - x)) * Z)))|
      ≤ (n : ℝ) * ((1 / min x (1 - x)) * ((J : ℝ) + min x (1 - x))) ^ (n - 1)
          * (Z ^ n * Real.exp (-(c * ((J : ℝ) + min x (1 - x)) * Z)))
        + c * ((1 / min x (1 - x)) * ((J : ℝ) + min x (1 - x))) ^ n
          * (Z ^ (n + 1) * Real.exp (-(c * ((J : ℝ) + min x (1 - x)) * Z))) := by
  have hμ0 : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hμx : min x (1 - x) ≤ x := min_le_left _ _
  have hμx' : min x (1 - x) ≤ 1 - x := min_le_right _ _
  have hμ1 : min x (1 - x) ≤ 1 := by linarith
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  -- `J + 1 ≤ ρ (J + μ)`
  have hρ : (J : ℝ) + 1 ≤ (1 / min x (1 - x)) * ((J : ℝ) + min x (1 - x)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ0]
    nlinarith [mul_le_mul_of_nonneg_left hμ1 hJ0]
  set E0 := Real.exp (-(c * ((J : ℝ) + min x (1 - x)) * Z)) with hE0
  set R := (1 / min x (1 - x)) * ((J : ℝ) + min x (1 - x)) with hR
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Z ^ n * (s ^ n * Real.exp (-(c * s * Z))))
      (Z ^ n * ((n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z))))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(c * s * Z)) (-(c * Z)) s := by
      have e : (fun s : ℝ => -(c * s * Z)) = fun s => s * (-(c * Z)) := by
        funext y
        ring
      rw [e]
      exact hasDerivAt_mul_const _
    exact ((hasDerivAt_pow n s).mul h1.exp).const_mul (Z ^ n)
  have hbound : ∀ s ∈ Icc ((J : ℝ) + min x (1 - x)) ((J : ℝ) + 1),
      ‖Z ^ n * ((n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z))))‖
        ≤ (n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have hs0 : 0 ≤ s := by linarith
    have hsR : s ≤ R := le_trans hs2 hρ
    have hE : Real.exp (-(c * s * Z)) ≤ E0 := by
      rw [hE0]
      apply Real.exp_le_exp.mpr
      have : c * ((J : ℝ) + min x (1 - x)) * Z ≤ c * s * Z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hc.le) hZ
      linarith
    have hEp : 0 < Real.exp (-(c * s * Z)) := Real.exp_pos _
    have hp1 : s ^ (n - 1) ≤ R ^ (n - 1) := pow_le_pow_left₀ hs0 hsR _
    have hp2 : s ^ n ≤ R ^ n := pow_le_pow_left₀ hs0 hsR _
    have hZn : 0 ≤ Z ^ n := pow_nonneg hZ n
    have hR0 : 0 ≤ R := le_trans hs0 hsR
    have ha : 0 ≤ (n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) := by positivity
    have hb : 0 ≤ c * Z * s ^ n * Real.exp (-(c * s * Z)) := by positivity
    have key : |(n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z)))|
        ≤ (n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + c * Z * s ^ n * Real.exp (-(c * s * Z)) := by
      have e : (n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z)))
          = (n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) - c * Z * s ^ n * Real.exp (-(c * s * Z)) := by ring
      rw [e, abs_le]
      constructor <;> linarith
    have t1 : (n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) ≤ (n : ℝ) * R ^ (n - 1) * E0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg n)) hE hEp.le (by positivity)
    have t2 : c * Z * s ^ n * Real.exp (-(c * s * Z)) ≤ c * Z * R ^ n * E0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) hE hEp.le (by positivity)
    calc ‖Z ^ n * ((n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z))))‖
        = Z ^ n * |(n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + s ^ n * (Real.exp (-(c * s * Z)) * (-(c * Z)))| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hZn]
      _ ≤ Z ^ n * ((n : ℝ) * s ^ (n - 1) * Real.exp (-(c * s * Z)) + c * Z * s ^ n * Real.exp (-(c * s * Z))) :=
          mul_le_mul_of_nonneg_left key hZn
      _ ≤ Z ^ n * ((n : ℝ) * R ^ (n - 1) * E0 + c * Z * R ^ n * E0) :=
          mul_le_mul_of_nonneg_left (add_le_add t1 t2) hZn
      _ = (n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0) := by ring
  have hxS : (J : ℝ) + x ∈ Icc ((J : ℝ) + min x (1 - x)) ((J : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hyS : (J : ℝ) + (1 - x) ∈ Icc ((J : ℝ) + min x (1 - x)) ((J : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hmv := (convex_Icc ((J : ℝ) + min x (1 - x)) ((J : ℝ) + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound hyS hxS
  have hC : 0 ≤ (n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0) := by
    have hR0 : 0 ≤ R := le_trans (by linarith) hρ
    have hE0p : 0 < E0 := Real.exp_pos _
    positivity
  have hd1 : ‖((J : ℝ) + x) - ((J : ℝ) + (1 - x))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hmv' : |Z ^ n * (((J : ℝ) + x) ^ n * Real.exp (-(c * ((J : ℝ) + x) * Z)))
      - Z ^ n * (((J : ℝ) + (1 - x)) ^ n * Real.exp (-(c * ((J : ℝ) + (1 - x)) * Z)))|
      ≤ ((n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0))
        * ‖((J : ℝ) + x) - ((J : ℝ) + (1 - x))‖ := hmv
  calc _ ≤ ((n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0))
        * ‖((J : ℝ) + x) - ((J : ℝ) + (1 - x))‖ := hmv'
    _ ≤ ((n : ℝ) * R ^ (n - 1) * (Z ^ n * E0) + c * R ^ n * (Z ^ (n + 1) * E0)) * 1 :=
        mul_le_mul_of_nonneg_left hd1 hC
    _ = _ := mul_one _

/-- The value of a term at `r = 0`. -/
theorem term_value0 (n : ℕ) {a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    a ^ n * ((n.factorial : ℝ) / (2 * π * M * a) ^ (n + 1))
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * (1 / M ^ (n + 1) * a⁻¹) := by
  have hpi : 0 < 2 * π := by positivity
  have ha' : a ≠ 0 := ha.ne'
  have hM' : M ≠ 0 := hM.ne'
  rw [mul_pow, mul_pow, pow_succ a n]
  first | (field_simp; done) | (field_simp; ring)

/-- The value of the bound. -/
theorem bound_value {n : ℕ} (hn : 1 ≤ n) {M a ρ : ℝ} (hM : 0 < M) (ha : 0 < a) (hρ : 0 < ρ) :
    (n : ℝ) * (ρ * a) ^ (n - 1) * ((n.factorial : ℝ) / (2 * π * M * a) ^ (n + 1))
      + 2 * π * M * (ρ * a) ^ n * (((n + 1).factorial : ℝ) / (2 * π * M * a) ^ (n + 1 + 1))
      = ((n : ℝ) * ρ ^ (n - 1) * n.factorial + ρ ^ n * (n + 1).factorial) / (2 * π) ^ (n + 1)
        * (1 / M ^ (n + 1) * a ^ (-((2 : ℕ) : ℤ))) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [zpow_neg, zpow_natCast]
  have hpi : 0 < π := Real.pi_pos
  have hpi' : π ≠ 0 := hpi.ne'
  have ha' : a ≠ 0 := ha.ne'
  have hM' : M ≠ 0 := hM.ne'
  have hρ' : ρ ≠ 0 := hρ.ne'
  rw [mul_pow ρ a, mul_pow ρ a]
  field_simp
  ring

/-- `|1/(J+x) - 1/(J+1-x)| ≤ (J+μ)^{-2}`. -/
theorem pair_inv_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (J : ℕ) :
    |((J : ℝ) + x)⁻¹ - ((J : ℝ) + (1 - x))⁻¹| ≤ ((J : ℝ) + min x (1 - x)) ^ (-((2 : ℕ) : ℤ)) := by
  have hμ0 : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hμx : min x (1 - x) ≤ x := min_le_left _ _
  have hμx' : min x (1 - x) ≤ 1 - x := min_le_right _ _
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hm : 0 < (J : ℝ) + min x (1 - x) := by linarith
  have ha : (J : ℝ) + min x (1 - x) ≤ (J : ℝ) + x := by linarith
  have hb : (J : ℝ) + min x (1 - x) ≤ (J : ℝ) + (1 - x) := by linarith
  have ha0 : 0 < (J : ℝ) + x := by linarith
  have hb0 : 0 < (J : ℝ) + (1 - x) := by linarith
  rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_of_pos (mul_pos ha0 hb0), zpow_neg, zpow_natCast]
  have hd : |(J : ℝ) + (1 - x) - ((J : ℝ) + x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hab : ((J : ℝ) + min x (1 - x)) ^ 2 ≤ ((J : ℝ) + x) * ((J : ℝ) + (1 - x)) := by
    rw [sq]
    exact mul_le_mul ha hb hm.le ha0.le
  calc |(J : ℝ) + (1 - x) - ((J : ℝ) + x)| / (((J : ℝ) + x) * ((J : ℝ) + (1 - x)))
      ≤ 1 / (((J : ℝ) + x) * ((J : ℝ) + (1 - x))) :=
        div_le_div_of_nonneg_right hd (mul_pos ha0 hb0).le
    _ ≤ 1 / ((J : ℝ) + min x (1 - x)) ^ 2 := one_div_le_one_div_of_le (by positivity) hab
    _ = (((J : ℝ) + min x (1 - x)) ^ 2)⁻¹ := one_div _

/-! ### The paired Mellin transform at `r = 0` -/

/-- **The Mellin transform of a paired tower at `r = 0`.** -/
theorem mellin_hT_diff0 (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * (hT (n + 1) x Z - hT (n + 1) (1 - x) Z)
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * zr (n + 1) * latS 1 x := by
  have hx0' : 0 < 1 - x := by linarith
  have hμ0 : 0 < min x (1 - x) := lt_min hx0 hx0'
  have hρ0 : 0 < 1 / min x (1 - x) := by positivity
  -- the single terms with exponent `n`
  have hI : ∀ y : ℝ, 0 < y → ∀ p : ℕ × ℕ, Integrable (fun Z => Z ^ n * (((p.2 : ℝ) + y) ^ n
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + y) * Z)))) (volume.restrict (Ioi 0)) := by
    intro y hy p
    have h := integrable_hT_term (n + 1) n hy p
    simpa only [Nat.add_sub_cancel] using h
  have hIv : ∀ y : ℝ, 0 < y → ∀ p : ℕ × ℕ, ∫ Z in Ioi (0 : ℝ), Z ^ n * (((p.2 : ℝ) + y) ^ n
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + y) * Z)))
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1) * (1 / ((p.1 : ℝ) + 1) ^ (n + 1) * ((p.2 : ℝ) + y)⁻¹) := by
    intro y hy p
    have h := integral_hT_term (n + 1) n hy p
    simp only [Nat.add_sub_cancel] at h
    rw [h, term_value0 n (by positivity) (by positivity)]
  set F : ℕ × ℕ → ℝ → ℝ := fun p Z => Z ^ n * (((p.2 : ℝ) + x) ^ n
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))
      - Z ^ n * (((p.2 : ℝ) + (1 - x)) ^ n * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - x)) * Z)))
    with hF
  have hint : ∀ p, Integrable (F p) (volume.restrict (Ioi 0)) := fun p =>
    Integrable.sub (hI x hx0 p) (hI (1 - x) hx0' p)
  have hval : ∀ p, ∫ Z in Ioi (0 : ℝ), F p Z
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1)
        * (1 / ((p.1 : ℝ) + 1) ^ (n + 1) * (((p.2 : ℝ) + x)⁻¹ - ((p.2 : ℝ) + (1 - x))⁻¹)) := by
    intro p
    rw [hF]
    simp only []
    rw [integral_sub (hI x hx0 p) (hI (1 - x) hx0' p), hIv x hx0 p, hIv (1 - x) hx0' p]
    ring
  -- the bound of the integral norms
  have hS1 := summable_one_div_succ_pow (s := n + 1) (by omega)
  have hJμ := summable_shift_zpow hμ0 (m := 2) (by norm_num)
  set K : ℝ := ((n : ℝ) * (1 / min x (1 - x)) ^ (n - 1) * n.factorial
      + (1 / min x (1 - x)) ^ n * (n + 1).factorial) / (2 * π) ^ (n + 1) with hK
  have hsB : Summable (fun p : ℕ × ℕ =>
      K * (1 / ((p.1 : ℝ) + 1) ^ (n + 1) * ((p.2 : ℝ) + min x (1 - x)) ^ (-((2 : ℕ) : ℤ)))) :=
    (summable_mul_of_summable_norm (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1))
      (g := fun J : ℕ => ((J : ℝ) + min x (1 - x)) ^ (-((2 : ℕ) : ℤ)))
      (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hJμ)).mul_left K
  have hsum : Summable (fun p => ∫ Z in Ioi (0 : ℝ), ‖F p Z‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun Z => norm_nonneg _)) (fun p => ?_) hsB
    have hc : 0 < 2 * π * ((p.1 : ℝ) + 1) := by positivity
    have hca : 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + min x (1 - x)) := by positivity
    have hG1 := Integrable.const_mul (integrableOn_pow_mul_exp_neg hca n)
      ((n : ℝ) * ((1 / min x (1 - x)) * ((p.2 : ℝ) + min x (1 - x))) ^ (n - 1))
    have hG2 := Integrable.const_mul (integrableOn_pow_mul_exp_neg hca (n + 1))
      (2 * π * ((p.1 : ℝ) + 1) * ((1 / min x (1 - x)) * ((p.2 : ℝ) + min x (1 - x))) ^ n)
    have hmono : ∫ Z in Ioi (0 : ℝ), ‖F p Z‖
        ≤ ∫ Z in Ioi (0 : ℝ), ((n : ℝ) * ((1 / min x (1 - x)) * ((p.2 : ℝ) + min x (1 - x))) ^ (n - 1)
            * (Z ^ n * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + min x (1 - x)) * Z)))
          + 2 * π * ((p.1 : ℝ) + 1) * ((1 / min x (1 - x)) * ((p.2 : ℝ) + min x (1 - x))) ^ n
            * (Z ^ (n + 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + min x (1 - x)) * Z)))) := by
      refine setIntegral_mono_on (hint p).norm (Integrable.add (ε' := ℝ) hG1 hG2) measurableSet_Ioi (fun Z hZ => ?_)
      rw [Real.norm_eq_abs]
      exact hT_pair_bound n hx0 hx1 p.2 hc (le_of_lt hZ)
    rw [integral_add hG1 hG2, integral_const_mul, integral_const_mul, integral_pow_mul_exp_neg hca n,
      integral_pow_mul_exp_neg hca (n + 1),
      bound_value hn (by positivity : (0 : ℝ) < (p.1 : ℝ) + 1) (by positivity : (0 : ℝ) < (p.2 : ℝ) + min x (1 - x)) hρ0]
      at hmono
    exact hmono
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  -- the left side
  have hL : ∫ Z in Ioi (0 : ℝ), Z ^ n * (hT (n + 1) x Z - hT (n + 1) (1 - x) Z)
      = ∫ Z in Ioi (0 : ℝ), ∑' p, F p Z := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have hs1 : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + x) ^ n
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z))) := by
      have h := summable_hT_term (n + 1) hx0 hx1.le hZ
      simpa only [Nat.add_sub_cancel] using h
    have hs2 : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + (1 - x)) ^ n
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + (1 - x)) * Z))) := by
      have h := summable_hT_term (n + 1) hx0' (by linarith) hZ
      simpa only [Nat.add_sub_cancel] using h
    simp only [hF]
    rw [Summable.tsum_sub (hs1.mul_left (Z ^ n)) (hs2.mul_left (Z ^ n)), tsum_mul_left, tsum_mul_left]
    unfold hT
    simp only [Nat.add_sub_cancel]
    ring
  rw [hL, ← hswap, tsum_congr hval, tsum_mul_left]
  -- the double sum
  have hD : Summable (fun J : ℕ => ‖((J : ℝ) + x)⁻¹ - ((J : ℝ) + (1 - x))⁻¹‖) := by
    refine Summable.of_nonneg_of_le (fun J => norm_nonneg _) (fun J => ?_) hJμ
    rw [Real.norm_eq_abs]
    exact pair_inv_le hx0 hx1 J
  rw [← tsum_mul_tsum_of_summable_norm (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1))
    (g := fun J : ℕ => ((J : ℝ) + x)⁻¹ - ((J : ℝ) + (1 - x))⁻¹) (summable_norm_iff.mpr hS1) hD]
  have hlat : ∑' J : ℕ, (((J : ℝ) + x)⁻¹ - ((J : ℝ) + (1 - x))⁻¹) = latS 1 x := by
    unfold latS
    refine tsum_congr (fun J => ?_)
    rw [show (J : ℝ) + (1 - x) = (J : ℝ) + 1 - x by ring]
    simp only [Nat.cast_one, zpow_neg, zpow_one, pow_one]
    ring
  rw [hlat]
  unfold zr
  ring

/-- **`M*` of an odd letter at `w = 0`.** -/
theorem Mstar_lO_zero {l : ℕ} (hl : 3 ≤ l) (ho : Odd l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Mstar (lO l β) 0
      = -((-1) ^ ((l - 1) / 2)) * (((l - 1).factorial : ℝ) / (2 * π) ^ l * zr l) * (π * Real.cot (π * β)) := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  have hf := isPP_lO hl ho hβ0 hβ1
  rw [Mstar_sigma0 (by omega) hf]
  have hR : ∀ y ∈ Ioi (0 : ℝ),
      (lO (n + 1) β y - (-1) ^ ((n + 1 - 1) / 2) * (bernoulliFun (n + 1) β / ((n + 1 : ℕ) : ℝ)) * y⁻¹ ^ (n + 1))
        * y ^ ((0 : ℤ) - 1)
      = (y ^ 2)⁻¹ * (-((-1) ^ ((n + 1 - 1) / 2)) * (y⁻¹ ^ n * (hT (n + 1) β y⁻¹ - hT (n + 1) (1 - β) y⁻¹))) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [RF_lO hl ho hβ0 hβ1 hy0]
    have hz : y ^ ((0 : ℤ) - 1) = y⁻¹ := by rw [zero_sub, zpow_neg_one]
    rw [hz]
    have hpow : y⁻¹ * (y ^ (n + 1))⁻¹ = (y ^ 2)⁻¹ * y⁻¹ ^ n := by
      rw [← inv_pow, ← inv_pow]
      ring
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-((-1 : ℝ) ^ ((n + 1 - 1) / 2)) * (hT (n + 1) β y⁻¹ - hT (n + 1) (1 - β) y⁻¹)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => -((-1) ^ ((n + 1 - 1) / 2)) * (Z ^ n * (hT (n + 1) β Z - hT (n + 1) (1 - β) Z))),
    integral_const_mul, mellin_hT_diff0 n (by omega) hβ0 hβ1, latS_one hβ0 hβ1]
  simp only [Nat.add_sub_cancel]
  ring

end Tower.C6
