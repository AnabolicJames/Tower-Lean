import Mathlib
import Tower.C6.LatticeKappa

/-!
# The Gram rung, step 14 (part 4): `M*` of an even letter at a negative odd exponent

(i) **`Mstar_sigma`**: for `IsPP f (C c X^l) (C B)` and `w ≤ -1`, `M*(f, w) = ∫₀^∞ (f(y) - c y^{-l}) y^{w-1} dy` (the polynomial
corrections of `MsAB` cancel against `∫₁^∞ (c y^{-l} - B) y^{w-1}`).
(ii) **`mellin_hT_pair`**: `∫₀^∞ Z^n (hT l x₁ Z + σ hT l x₂ Z) dZ = n!/(2π)^{n+1} zr(n+1) (Σ_J (J+x₁)^{-(r+1)} + σ Σ_J (J+x₂)^{-(r+1)})`,
`n = r + l - 1` (termwise).
(iii) **`Mstar_lE_neg`**: for even `l ≥ 2`, `0 < β < 1`, odd `r ≥ 1`:
`M*(lE l β, -r) = -(-1)^{l/2} (r+l-1)!/(2π)^{r+l} zr(r+l) latS (r+1) β` (σ-form `RF_lE` and `y = 1/Z`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem integrableOn_Ioi_one_zpow {m : ℤ} (hm : m ≤ -2) : IntegrableOn (fun y : ℝ => y ^ m) (Ioi 1) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := (m : ℝ)) (by exact_mod_cast (by omega : m < -1)) one_pos
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  exact Real.rpow_intCast y m

theorem integral_Ioi_one_zpow {m : ℤ} (hm : m ≤ -2) : ∫ y in Ioi (1 : ℝ), y ^ m = -1 / ((m : ℝ) + 1) := by
  have h := integral_Ioi_rpow_of_lt (a := (m : ℝ)) (by exact_mod_cast (by omega : m < -1)) one_pos
  rw [Real.one_rpow] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  exact (Real.rpow_intCast y m).symm

theorem zpow_sub_nat_eq {y : ℝ} (hy : y ≠ 0) (w : ℤ) (l : ℕ) : y ^ (w - 1 - (l : ℤ)) = y⁻¹ ^ l * y ^ (w - 1) := by
  rw [zpow_sub₀ hy, zpow_natCast, div_eq_mul_inv, ← inv_pow, mul_comm]

/-- **`M*` at a negative exponent through the remainder at `0`.** -/
theorem Mstar_sigma {f : ℝ → ℝ} {c B : ℝ} {l : ℕ}
    (hf : IsPP f (Polynomial.C c * Polynomial.X ^ l) (Polynomial.C B)) {w : ℤ} (hw : w ≤ -1) :
    Mstar f w = ∫ y in Ioi 0, (f y - c * y⁻¹ ^ l) * y ^ (w - 1) := by
  have hA : ∀ y : ℝ, (Polynomial.C c * Polynomial.X ^ l).eval y⁻¹ = c * y⁻¹ ^ l := fun y => by simp
  have hB : ∀ y : ℝ, (Polynomial.C B).eval y = B := fun y => by simp
  have htop := hf.integrableOn_top w
  have hbot := hf.integrableOn_bot w
  simp only [hA, hB] at htop hbot
  have i1 : IntegrableOn (fun y : ℝ => y ^ (w - 1)) (Ioi 1) := integrableOn_Ioi_one_zpow (by omega)
  have i2 : IntegrableOn (fun y : ℝ => y ^ (w - 1 - (l : ℤ))) (Ioi 1) := integrableOn_Ioi_one_zpow (by omega)
  have eR : ∀ y ∈ Ioi (1 : ℝ), (f y - B) * y ^ (w - 1) + B * y ^ (w - 1) - c * y ^ (w - 1 - (l : ℤ))
      = (f y - c * y⁻¹ ^ l) * y ^ (w - 1) := by
    intro y hy
    have hy0 : y ≠ 0 := (lt_trans one_pos (show (1 : ℝ) < y from hy)).ne'
    rw [zpow_sub_nat_eq hy0 w l]
    ring
  have iA : IntegrableOn (fun y => (f y - B) * y ^ (w - 1) + B * y ^ (w - 1)) (Ioi 1) :=
    Integrable.add (ε' := ℝ) htop (Integrable.const_mul i1 B)
  have iC : IntegrableOn (fun y : ℝ => c * y ^ (w - 1 - (l : ℤ))) (Ioi 1) := Integrable.const_mul i2 c
  have iS : IntegrableOn (fun y => (f y - B) * y ^ (w - 1) + B * y ^ (w - 1) - c * y ^ (w - 1 - (l : ℤ))) (Ioi 1) :=
    Integrable.sub iA iC
  have iR1 : IntegrableOn (fun y => (f y - c * y⁻¹ ^ l) * y ^ (w - 1)) (Ioi 1) :=
    iS.congr_fun (fun y hy => eR y hy) measurableSet_Ioi
  have iB : IntegrableOn (fun y : ℝ => B * y ^ (w - 1)) (Ioi 1) := Integrable.const_mul i1 B
  have htop_val : ∫ y in Ioi (1 : ℝ), (f y - c * y⁻¹ ^ l) * y ^ (w - 1)
      = (∫ y in Ioi (1 : ℝ), (f y - B) * y ^ (w - 1)) + B * (-1 / (((w - 1 : ℤ) : ℝ) + 1))
        - c * (-1 / (((w - 1 - (l : ℤ) : ℤ) : ℝ) + 1)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi eR, integral_sub iA iC, integral_add htop iB, integral_const_mul,
      integral_const_mul, integral_Ioi_one_zpow (by omega), integral_Ioi_one_zpow (by omega)]
  have hpI : polInf (Polynomial.C B) w = B / (w : ℝ) := by
    have h := polInf_CX B 0 w
    rw [pow_zero, mul_one] at h
    rw [h, if_neg (by omega)]
    simp
  have hpZ : polZero (Polynomial.C c * Polynomial.X ^ l) w = c / ((w : ℝ) - l) := by
    rw [polZero_CX, if_neg (by omega)]
    norm_num
  rw [hf.Mstar_eq w]
  unfold MsAB
  simp only [hA, hB]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hbot iR1, htop_val, hpI, hpZ]
  push_cast
  have e1 : (w : ℝ) - 1 + 1 = w := by ring
  have e2 : (w : ℝ) - 1 - l + 1 = w - l := by ring
  rw [e1, e2]
  ring

/-! ### The Mellin transform of a pair of towers -/

theorem scaled_le_of_pos {c x : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hcx : c ≤ x) (J : ℕ) : c * ((J : ℝ) + 1) ≤ (J : ℝ) + x :=
  scaled_le hc hc1 hcx J

theorem summable_shift_zpow {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun J : ℕ => ((J : ℝ) + x) ^ (-(m : ℤ))) := by
  obtain ⟨c, hc0, hc1, hcx⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ x := ⟨min x 1, lt_min hx one_pos, min_le_right _ _, min_le_left _ _⟩
  refine Summable.of_nonneg_of_le (fun J => (zpow_neg_pos (by positivity) m).le) (fun J => ?_)
    (summable_scaled_zpow hc0 hm)
  exact zpow_neg_le_of_le (by positivity) (scaled_le hc0 hc1 hcx J) m

/-- The terms of `hT` and the value of their Mellin integrals. -/
theorem integral_hT_term (l n : ℕ) {x : ℝ} (hx : 0 < x) (p : ℕ × ℕ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * (((p.2 : ℝ) + x) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))
      = ((p.2 : ℝ) + x) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) ^ (n + 1)) := by
  have hc : 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by positivity
  have e : ∀ Z : ℝ, Z ^ n * (((p.2 : ℝ) + x) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))
      = ((p.2 : ℝ) + x) ^ (l - 1) * (Z ^ n * Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * Z))) := by
    intro Z
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_pow_mul_exp_neg hc n]

theorem integrable_hT_term (l n : ℕ) {x : ℝ} (hx : 0 < x) (p : ℕ × ℕ) :
    Integrable (fun Z => Z ^ n * (((p.2 : ℝ) + x) ^ (l - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))) (volume.restrict (Ioi 0)) := by
  have hc : 0 < 2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) := by positivity
  have h := Integrable.const_mul (integrableOn_pow_mul_exp_neg hc n) (((p.2 : ℝ) + x) ^ (l - 1))
  refine h.congr (Eventually.of_forall (fun Z => ?_))
  show ((p.2 : ℝ) + x) ^ (l - 1) * (Z ^ n * Real.exp (-((2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) * Z)))
    = Z ^ n * (((p.2 : ℝ) + x) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))
  ring

/-- The value of a term, in factored form. -/
theorem hT_term_value (l r : ℕ) (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) (p : ℕ × ℕ) :
    ((p.2 : ℝ) + x) ^ (l - 1) * (((r + l - 1).factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) ^ (r + l - 1 + 1))
      = ((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1)
        * ((1 / ((p.1 : ℝ) + 1) ^ (r + l - 1 + 1)) * ((p.2 : ℝ) + x) ^ (-((r + 1 : ℕ) : ℤ))) := by
  have hx' : 0 < (p.2 : ℝ) + x := by positivity
  have hm : 0 < (p.1 : ℝ) + 1 := by positivity
  have hpi : 0 < 2 * π := by positivity
  have hsplit : ((p.2 : ℝ) + x) ^ (r + l - 1 + 1) = ((p.2 : ℝ) + x) ^ (l - 1) * ((p.2 : ℝ) + x) ^ (r + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [zpow_neg, zpow_natCast, mul_pow, mul_pow, hsplit]
  first | (field_simp; done) | (field_simp; ring)

/-- **The Mellin transform of a pair of towers.** -/
theorem mellin_hT_pair (l r : ℕ) (hl : 1 ≤ l) (hr : 1 ≤ r) {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hx1' : x1 ≤ 1) (hx2' : x2 ≤ 1) (σ : ℝ) :
    ∫ Z in Ioi (0 : ℝ), Z ^ (r + l - 1) * (hT l x1 Z + σ * hT l x2 Z)
      = ((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1)
        * ((∑' J : ℕ, ((J : ℝ) + x1) ^ (-((r + 1 : ℕ) : ℤ))) + σ * ∑' J : ℕ, ((J : ℝ) + x2) ^ (-((r + 1 : ℕ) : ℤ))) := by
  set n := r + l - 1 with hn
  -- the combined terms
  set F : ℕ × ℕ → ℝ → ℝ := fun p Z => Z ^ n * (((p.2 : ℝ) + x1) ^ (l - 1)
      * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1) * Z)))
      + σ * (Z ^ n * (((p.2 : ℝ) + x2) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2) * Z))))
    with hF
  have hint : ∀ p, Integrable (F p) (volume.restrict (Ioi 0)) := fun p =>
    Integrable.add (ε' := ℝ) (integrable_hT_term l n hx1 p) (Integrable.const_mul (integrable_hT_term l n hx2 p) σ)
  have hval : ∀ p, ∫ Z in Ioi (0 : ℝ), F p Z
      = ((p.2 : ℝ) + x1) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1)) ^ (n + 1))
        + σ * (((p.2 : ℝ) + x2) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2)) ^ (n + 1))) := by
    intro p
    rw [hF]
    simp only []
    rw [integral_add (integrable_hT_term l n hx1 p) (Integrable.const_mul (integrable_hT_term l n hx2 p) σ),
      integral_const_mul, integral_hT_term l n hx1 p, integral_hT_term l n hx2 p]
  -- the bound of the integral norms
  have hS1 := summable_one_div_succ_pow (s := n + 1) (by omega)
  have hJ1 := summable_shift_zpow hx1 (m := r + 1) (by omega)
  have hJ2 := summable_shift_zpow hx2 (m := r + 1) (by omega)
  have hprod1 : Summable (fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x1) ^ (-((r + 1 : ℕ) : ℤ))) :=
    summable_mul_of_summable_norm (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1))
      (g := fun J : ℕ => ((J : ℝ) + x1) ^ (-((r + 1 : ℕ) : ℤ))) (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hJ1)
  have hprod2 : Summable (fun p : ℕ × ℕ => (1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x2) ^ (-((r + 1 : ℕ) : ℤ))) :=
    summable_mul_of_summable_norm (f := fun m : ℕ => 1 / ((m : ℝ) + 1) ^ (n + 1))
      (g := fun J : ℕ => ((J : ℝ) + x2) ^ (-((r + 1 : ℕ) : ℤ))) (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hJ2)
  have hK : (0 : ℝ) ≤ (n.factorial : ℝ) / (2 * π) ^ (n + 1) := by positivity
  have hsum : Summable (fun p => ∫ Z in Ioi (0 : ℝ), ‖F p Z‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun Z => norm_nonneg _)) (fun p => ?_)
      ((hprod1.add (hprod2.mul_left |σ|)).mul_left ((n.factorial : ℝ) / (2 * π) ^ (n + 1)))
    have hN1 := (integrable_hT_term l n hx1 p).norm
    have hN2 := Integrable.const_mul (integrable_hT_term l n hx2 p).norm |σ|
    have hmono : ∫ Z in Ioi (0 : ℝ), ‖F p Z‖
        ≤ ∫ Z in Ioi (0 : ℝ), (‖Z ^ n * (((p.2 : ℝ) + x1) ^ (l - 1)
            * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1) * Z)))‖
          + |σ| * ‖Z ^ n * (((p.2 : ℝ) + x2) ^ (l - 1)
            * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2) * Z)))‖) := by
      refine integral_mono (hint p).norm (Integrable.add (ε' := ℝ) hN1 hN2) (fun Z => ?_)
      show ‖F p Z‖ ≤ _
      simp only [hF]
      calc ‖Z ^ n * (((p.2 : ℝ) + x1) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1) * Z)))
            + σ * (Z ^ n * (((p.2 : ℝ) + x2) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2) * Z))))‖
          ≤ ‖Z ^ n * (((p.2 : ℝ) + x1) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1) * Z)))‖
            + ‖σ * (Z ^ n * (((p.2 : ℝ) + x2) ^ (l - 1) * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2) * Z))))‖ :=
            norm_add_le _ _
        _ = _ := by rw [norm_mul σ, Real.norm_eq_abs σ]
    have hnorm : ∀ x : ℝ, 0 < x → ∫ Z in Ioi (0 : ℝ), ‖Z ^ n * (((p.2 : ℝ) + x) ^ (l - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x) * Z)))‖
        = ((p.2 : ℝ) + x) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x)) ^ (n + 1)) := by
      intro x hx
      rw [← integral_hT_term l n hx p]
      refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
      have hZ0 : (0 : ℝ) ≤ Z := le_of_lt hZ
      rw [Real.norm_eq_abs, abs_of_nonneg]
      have : 0 < (p.2 : ℝ) + x := by positivity
      positivity
    rw [integral_add hN1 hN2, integral_const_mul, hnorm x1 hx1, hnorm x2 hx2, hn,
      hT_term_value l r hl hx1 p, hT_term_value l r hl hx2 p] at hmono
    rw [← hn] at hmono
    calc ∫ Z in Ioi (0 : ℝ), ‖F p Z‖
        ≤ _ := hmono
      _ = (n.factorial : ℝ) / (2 * π) ^ (n + 1)
          * ((1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x1) ^ (-((r + 1 : ℕ) : ℤ))
            + |σ| * ((1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x2) ^ (-((r + 1 : ℕ) : ℤ)))) := by ring
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  -- the left side
  have hL : ∫ Z in Ioi (0 : ℝ), Z ^ n * (hT l x1 Z + σ * hT l x2 Z) = ∫ Z in Ioi (0 : ℝ), ∑' p, F p Z := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
    have hs1 : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + x1) ^ (l - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1) * Z))) := summable_hT_term l hx1 hx1' hZ
    have hs2 : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + x2) ^ (l - 1)
        * Real.exp (-(2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2) * Z))) := summable_hT_term l hx2 hx2' hZ
    rw [hF]
    simp only []
    rw [Summable.tsum_add (hs1.mul_left (Z ^ n)) ((hs2.mul_left (Z ^ n)).mul_left σ), tsum_mul_left, tsum_mul_left,
      tsum_mul_left]
    unfold hT
    ring
  rw [hL, ← hswap, tsum_congr hval]
  -- the double sums
  have e3 : ∀ p : ℕ × ℕ,
      ((p.2 : ℝ) + x1) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x1)) ^ (n + 1))
        + σ * (((p.2 : ℝ) + x2) ^ (l - 1) * ((n.factorial : ℝ) / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + x2)) ^ (n + 1)))
      = (n.factorial : ℝ) / (2 * π) ^ (n + 1)
        * ((1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x1) ^ (-((r + 1 : ℕ) : ℤ))
          + σ * ((1 / ((p.1 : ℝ) + 1) ^ (n + 1)) * ((p.2 : ℝ) + x2) ^ (-((r + 1 : ℕ) : ℤ)))) := by
    intro p
    rw [hn, hT_term_value l r hl hx1 p, hT_term_value l r hl hx2 p]
    ring
  rw [tsum_congr e3, tsum_mul_left, Summable.tsum_add hprod1 (hprod2.mul_left σ), tsum_mul_left]
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hJ1),
    ← tsum_mul_tsum_of_summable_norm (summable_norm_iff.mpr hS1) (summable_norm_iff.mpr hJ2)]
  unfold zr
  ring

/-- **`M*` of an even letter at a negative odd exponent.** -/
theorem Mstar_lE_neg {l : ℕ} (hl : 2 ≤ l) (he : Even l) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {r : ℕ} (hr : 1 ≤ r)
    (hro : Odd r) :
    Mstar (lE l β) (-(r : ℤ))
      = -((-1) ^ (l / 2)) * (((r + l - 1).factorial : ℝ) / (2 * π) ^ (r + l - 1 + 1) * zr (r + l - 1 + 1))
        * latS (r + 1) β := by
  have hf := isPP_lE hl he hβ0 hβ1
  rw [Mstar_sigma hf (by omega)]
  -- the σ-form of the remainder
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lE l β y - (-1) ^ (l / 2) * (bernoulliFun l β / l) * y⁻¹ ^ l) * y ^ (-(r : ℤ) - 1)
      = (y ^ 2)⁻¹ * (-((-1) ^ (l / 2)) * (y⁻¹ ^ (r + l - 1) * (hT l β y⁻¹ + 1 * hT l (1 - β) y⁻¹))) := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    rw [RF_lE hl he hβ0 hβ1 hy0]
    have hyne : y ≠ 0 := hy0.ne'
    have hz : y ^ (-(r : ℤ) - 1) = y⁻¹ ^ (r + 1) := by
      rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
    rw [hz]
    have hpow : y⁻¹ ^ (r + 1) * (y ^ l)⁻¹ = (y ^ 2)⁻¹ * y⁻¹ ^ (r + l - 1) := by
      rw [← inv_pow, ← inv_pow, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (-((-1 : ℝ) ^ (l / 2)) * (hT l β y⁻¹ + hT l (1 - β) y⁻¹)) * hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hR,
    integral_inv_Ioi (fun Z => -((-1) ^ (l / 2)) * (Z ^ (r + l - 1) * (hT l β Z + 1 * hT l (1 - β) Z))),
    integral_const_mul, mellin_hT_pair l r (by omega) hr hβ0 (by linarith) hβ1.le (by linarith) 1]
  -- the lattice sum
  have hS : (∑' J : ℕ, ((J : ℝ) + β) ^ (-((r + 1 : ℕ) : ℤ))) + 1 * ∑' J : ℕ, ((J : ℝ) + (1 - β)) ^ (-((r + 1 : ℕ) : ℤ))
      = latS (r + 1) β := by
    have h1 := summable_shift_zpow hβ0 (m := r + 1) (by omega)
    have h2 := summable_shift_zpow (by linarith : (0 : ℝ) < 1 - β) (m := r + 1) (by omega)
    have hev : Even (r + 1) := hro.add_one
    unfold latS
    rw [one_mul, ← Summable.tsum_add h1 h2]
    refine tsum_congr (fun J => ?_)
    rw [hev.neg_one_pow, one_mul, show (J : ℝ) + (1 - β) = (J : ℝ) + 1 - β by ring]
  rw [hS]
  ring

end Tower.C6
