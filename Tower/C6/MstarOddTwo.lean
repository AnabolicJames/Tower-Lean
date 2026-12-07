import Mathlib
import Tower.C6.AxisMellin

/-!
# The Gram rung, step 15 (part 3): `M*` of an odd letter at `w = 2` (the `T3` terms)

Summing the `n`-series of `lO_k(x, y)` first and using the Lipschitz formula on the axis, the remainder at `0` is a sum
of rows (`lO_rem_rows`, `k = 2i+1`):
`lO_k(x, y) - c y^{-k} = -2 (2i)! Σ_m sin(2π(m+1)x) axS k (2π(m+1)y)`, `c = (-1)^i B_k(x)/k`.
Each row is integrable against `y dy` with integral `(2π(m+1))^{-2} ∫₀^∞ u axS k u du` (`integral_mul_axS_scale`), and the rows
are summable in norm, so (with `Mstar_sigmaZ` at `w = 2`)
* **`Mstar_lO_two`**: `M*(lO (2i+1) x, 2) = -2 (2i)! (∫₀^∞ u axS (2i+1) u du) Σ_m sin(2π(m+1)x)/(2π(m+1))²`,
* **`Mstar_lO_three_two`**: `M*(lO 3 x, 2) = fS 2 x/(4π²)`, **`Mstar_lO_five_two`**: `M*(lO 5 x, 2) = 0`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`M*` below the pole when the expansion at `∞` vanishes.** -/
theorem Mstar_sigmaZ {f : ℝ → ℝ} {c : ℝ} {l : ℕ}
    (hf : IsPP f (Polynomial.C c * Polynomial.X ^ l) (Polynomial.C 0)) {w : ℤ} (hw : w + 1 ≤ l) :
    Mstar f w = ∫ y in Ioi 0, (f y - c * y⁻¹ ^ l) * y ^ (w - 1) := by
  have hA : ∀ y : ℝ, (Polynomial.C c * Polynomial.X ^ l).eval y⁻¹ = c * y⁻¹ ^ l := fun y => by simp
  have hB : ∀ y : ℝ, (Polynomial.C (0 : ℝ)).eval y = 0 := fun y => by simp
  have htop := hf.integrableOn_top w
  have hbot := hf.integrableOn_bot w
  simp only [hA, hB] at htop hbot
  have i2 : IntegrableOn (fun y : ℝ => y ^ (w - 1 - (l : ℤ))) (Ioi 1) := integrableOn_Ioi_one_zpow (by omega)
  have eR : ∀ y ∈ Ioi (1 : ℝ), (f y - 0) * y ^ (w - 1) - c * y ^ (w - 1 - (l : ℤ))
      = (f y - c * y⁻¹ ^ l) * y ^ (w - 1) := by
    intro y hy
    have hy0 : y ≠ 0 := (lt_trans one_pos (show (1 : ℝ) < y from hy)).ne'
    rw [zpow_sub_nat_eq hy0 w l]
    ring
  have iC : IntegrableOn (fun y : ℝ => c * y ^ (w - 1 - (l : ℤ))) (Ioi 1) := Integrable.const_mul i2 c
  have iS : IntegrableOn (fun y => (f y - 0) * y ^ (w - 1) - c * y ^ (w - 1 - (l : ℤ))) (Ioi 1) :=
    Integrable.sub htop iC
  have iR1 : IntegrableOn (fun y => (f y - c * y⁻¹ ^ l) * y ^ (w - 1)) (Ioi 1) :=
    iS.congr_fun (fun y hy => eR y hy) measurableSet_Ioi
  have hwl : (w : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast hw
  have hlw : (l : ℝ) - w ≠ 0 := by
    intro h
    linarith
  have hI : ∫ y in Ioi (1 : ℝ), y ^ (w - 1 - (l : ℤ)) = 1 / ((l : ℝ) - w) := by
    rw [integral_Ioi_one_zpow (by omega)]
    have e : (((w - 1 - (l : ℤ)) : ℤ) : ℝ) + 1 = -((l : ℝ) - w) := by push_cast; ring
    rw [e, div_neg, neg_div, neg_neg]
  have htop_val : ∫ y in Ioi (1 : ℝ), (f y - c * y⁻¹ ^ l) * y ^ (w - 1)
      = (∫ y in Ioi (1 : ℝ), (f y - 0) * y ^ (w - 1)) - c * (1 / ((l : ℝ) - w)) := by
    rw [← setIntegral_congr_fun measurableSet_Ioi eR, integral_sub htop iC, integral_const_mul, hI]
  have hpI : polInf (Polynomial.C (0 : ℝ)) w = 0 := by
    have h := polInf_CX 0 0 w
    rw [pow_zero, mul_one] at h
    rw [h]
    simp
  have hpZ : polZero (Polynomial.C c * Polynomial.X ^ l) w = -(c / ((l : ℝ) - w)) := by
    rw [polZero_CX, if_neg (by omega)]
    have e : (((w - (l : ℤ)) : ℤ) : ℝ) = -((l : ℝ) - w) := by push_cast; ring
    rw [e, div_neg]
  rw [hf.Mstar_eq w]
  unfold MsAB
  simp only [hA, hB]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hbot iR1, htop_val, hpI, hpZ]
  ring

/-! ### The Bernoulli sine series, shifted -/

theorem hasSum_fS_odd {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ (2 * i + 1))
      ((-1) ^ (i + 1) * (2 * π) ^ (2 * i + 1) / 2 / ((2 * i + 1).factorial : ℝ) * bernoulliFun (2 * i + 1) x) := by
  have h := hasSum_one_div_nat_pow_mul_sin (k := i) (by omega) ⟨hx0, hx1⟩
  rw [← hasSum_nat_add_iff' 1] at h
  convert h using 1
  · funext m
    push_cast
    ring
  · rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero, sub_zero]
    rfl

/-! ### The rows of an odd letter -/

theorem ls_row (k : ℕ) (x y : ℝ) (m : ℕ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (k - 1) * Real.sin (2 * π * ((m : ℝ) + 1) * x) * ew y (m, n)
      = Real.sin (2 * π * ((m : ℝ) + 1) * x) * PhiS (k - 1) (2 * π * ((m : ℝ) + 1) * y) := by
  unfold PhiS
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  have e : ew y (m, n) = Real.exp (-(((n : ℝ) + 1) * (2 * π * ((m : ℝ) + 1) * y))) := by
    show Real.exp (-(2 * π * ((m : ℝ) + 1) * ((n : ℝ) + 1) * y)) = _
    congr 1
    ring
  rw [e]
  ring

theorem ls_eq_rows (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ls k x y = ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) * PhiS (k - 1) (2 * π * ((m : ℝ) + 1) * y) := by
  unfold ls
  rw [(summable_ls_term (k - 1) hy x).tsum_prod]
  exact tsum_congr (fun m => ls_row k x y m)

theorem summable_rows (k : ℕ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) * PhiS (k - 1) (2 * π * ((m : ℝ) + 1) * y)) := by
  have h := (summable_ls_term (k - 1) hy x).prod
  refine h.congr (fun m => ?_)
  exact ls_row k x y m

/-- **The remainder of an odd letter at `0` as a sum of rows.** -/
theorem lO_rem_rows {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {y : ℝ} (hy : 0 < y) :
    lO (2 * i + 1) x y - (-1) ^ ((2 * i + 1 - 1) / 2) * (bernoulliFun (2 * i + 1) x / ((2 * i + 1 : ℕ) : ℝ))
        * y⁻¹ ^ (2 * i + 1)
      = -2 * ((2 * i).factorial : ℝ)
        * ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y) := by
  have hpi : 0 < π := Real.pi_pos
  have hsub : 2 * i + 1 - 1 = 2 * i := by omega
  have hdiv : (2 * i + 1 - 1) / 2 = i := by omega
  rw [hdiv]
  -- the rows with `PhiS`
  have hls := ls_eq_rows (2 * i + 1) x hy
  rw [hsub] at hls
  have hS := summable_rows (2 * i + 1) x hy
  rw [hsub] at hS
  -- `PhiS (2i) u = (2i)!/u^(2i+1) + (2i)! axS (2i+1) u`
  have hPhi : ∀ m : ℕ, PhiS (2 * i) (2 * π * ((m : ℝ) + 1) * y)
      = ((2 * i).factorial : ℝ) / (2 * π * ((m : ℝ) + 1) * y) ^ (2 * i + 1)
        + ((2 * i).factorial : ℝ) * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y) := by
    intro m
    have hu : 0 < 2 * π * ((m : ℝ) + 1) * y := by positivity
    have h := lipschitz_axis (2 * i) hu
    rw [if_neg (by omega)] at h
    linarith
  -- the Bernoulli part
  have hB := (hasSum_fS_odd hi hx0.le hx1.le).mul_left (((2 * i).factorial : ℝ) / (2 * π * y) ^ (2 * i + 1))
  have hA : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x)
      * (((2 * i).factorial : ℝ) / (2 * π * ((m : ℝ) + 1) * y) ^ (2 * i + 1)))
      (((2 * i).factorial : ℝ) / (2 * π * y) ^ (2 * i + 1)
        * ((-1) ^ (i + 1) * (2 * π) ^ (2 * i + 1) / 2 / ((2 * i + 1).factorial : ℝ) * bernoulliFun (2 * i + 1) x)) := by
    have ef : (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x)
        * (((2 * i).factorial : ℝ) / (2 * π * ((m : ℝ) + 1) * y) ^ (2 * i + 1)))
        = fun m : ℕ => ((2 * i).factorial : ℝ) / (2 * π * y) ^ (2 * i + 1)
          * (Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ (2 * i + 1)) := by
      funext m
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      have hy' : y ≠ 0 := hy.ne'
      rw [show 2 * π * ((m : ℝ) + 1) * y = (2 * π * y) * ((m : ℝ) + 1) by ring, mul_pow]
      first | (field_simp; done) | (field_simp; ring)
    rw [ef]
    exact hB
  -- the `axS` part
  have hT : Summable (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x)
      * (((2 * i).factorial : ℝ) * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y))) := by
    refine (hS.sub hA.summable).congr (fun m => ?_)
    rw [hPhi m]
    ring
  have hrows : ls (2 * i + 1) x y
      = ((2 * i).factorial : ℝ) / (2 * π * y) ^ (2 * i + 1)
          * ((-1) ^ (i + 1) * (2 * π) ^ (2 * i + 1) / 2 / ((2 * i + 1).factorial : ℝ) * bernoulliFun (2 * i + 1) x)
        + ((2 * i).factorial : ℝ)
          * ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y) := by
    rw [hls, ← hA.tsum_eq, ← tsum_mul_left, ← Summable.tsum_add hA.summable (by
      refine hT.congr (fun m => ?_)
      ring)]
    refine tsum_congr (fun m => ?_)
    rw [hPhi m]
    ring
  unfold lO
  rw [hrows]
  -- the constant
  have hf : ((2 * i + 1).factorial : ℝ) = ((2 * i + 1 : ℕ) : ℝ) * ((2 * i).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hf]
  have hy' : y ≠ 0 := hy.ne'
  have hfac : ((2 * i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hk : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ (i + 1) = -(-1) ^ i := by rw [pow_succ]; ring
  have key : ((2 * i).factorial : ℝ) / (2 * π * y) ^ (2 * i + 1)
      * ((-1) ^ (i + 1) * (2 * π) ^ (2 * i + 1) / 2 / (((2 * i + 1 : ℕ) : ℝ) * ((2 * i).factorial : ℝ))
        * bernoulliFun (2 * i + 1) x)
      = -((-1) ^ i * (bernoulliFun (2 * i + 1) x / ((2 * i + 1 : ℕ) : ℝ)) * y⁻¹ ^ (2 * i + 1)) / 2 := by
    rw [hpow, mul_pow (2 * π) y (2 * i + 1), inv_pow]
    have hpy : y ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hy'
    have hpp : (2 * π) ^ (2 * i + 1) ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  linear_combination (-2) * key

/-! ### The integral of a row -/

theorem integral_mul_scale (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi (0 : ℝ), y * g (c * y) = (c ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * g u := by
  have h := integral_comp_mul_left_Ioi (fun u => u * g u) 0 hc
  rw [mul_zero, smul_eq_mul] at h
  have e : ∫ y in Ioi (0 : ℝ), (c * y) * g (c * y) = c * ∫ y in Ioi (0 : ℝ), y * g (c * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    ring
  have h' : c * ∫ y in Ioi (0 : ℝ), y * g (c * y) = c⁻¹ * ∫ u in Ioi (0 : ℝ), u * g u := by
    rw [← e]
    exact h
  have hc' : c ≠ 0 := hc.ne'
  calc ∫ y in Ioi (0 : ℝ), y * g (c * y) = c⁻¹ * (c * ∫ y in Ioi (0 : ℝ), y * g (c * y)) :=
        (inv_mul_cancel_left₀ hc' _).symm
    _ = c⁻¹ * (c⁻¹ * ∫ u in Ioi (0 : ℝ), u * g u) := by rw [h']
    _ = (c ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * g u := by ring

theorem integrableOn_mul_scale {g : ℝ → ℝ} (hg : IntegrableOn (fun u => u * g u) (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y => y * g (c * y)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun u => u * g u) 0 hc).mpr (by rwa [mul_zero])
  have h2 : IntegrableOn (fun y => c⁻¹ * ((c * y) * g (c * y))) (Ioi 0) := h.const_mul c⁻¹
  refine IntegrableOn.congr_fun h2 (fun y _ => ?_) measurableSet_Ioi
  have hc' : c ≠ 0 := hc.ne'
  show c⁻¹ * ((c * y) * g (c * y)) = y * g (c * y)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

/-- **`M*` of an odd letter at `w = 2`.** -/
theorem Mstar_lO_two {i : ℕ} (hi : 1 ≤ i) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Mstar (lO (2 * i + 1) x) 2
      = -2 * ((2 * i).factorial : ℝ) * (∫ u in Ioi (0 : ℝ), u * axS (2 * i + 1) u)
        * ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) / (2 * π * ((m : ℝ) + 1)) ^ 2 := by
  have hk : 3 ≤ 2 * i + 1 := by omega
  have hf := isPP_lO hk (⟨i, rfl⟩ : Odd (2 * i + 1)) hx0 hx1
  rw [Mstar_sigmaZ hf (by push_cast; omega)]
  have hint := integrableOn_mul_axS hk
  -- the rows as functions of `y`
  set F : ℕ → ℝ → ℝ := fun m y => Real.sin (2 * π * ((m : ℝ) + 1) * x)
      * (y * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y)) with hF
  have hcm : ∀ m : ℕ, 0 < 2 * π * ((m : ℝ) + 1) := fun m => by positivity
  have hFint : ∀ m, Integrable (F m) (volume.restrict (Ioi 0)) := fun m =>
    Integrable.const_mul (integrableOn_mul_scale hint (hcm m)) _
  have hFval : ∀ m, ∫ y in Ioi (0 : ℝ), F m y
      = Real.sin (2 * π * ((m : ℝ) + 1) * x)
        * (((2 * π * ((m : ℝ) + 1)) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * axS (2 * i + 1) u) := by
    intro m
    rw [hF]
    simp only []
    rw [integral_const_mul, integral_mul_scale (axS (2 * i + 1)) (hcm m)]
  -- the norms
  have hFnorm : ∀ m, ∫ y in Ioi (0 : ℝ), ‖F m y‖
      = |Real.sin (2 * π * ((m : ℝ) + 1) * x)|
        * (((2 * π * ((m : ℝ) + 1)) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|) := by
    intro m
    have e : ∀ y ∈ Ioi (0 : ℝ), ‖F m y‖
        = |Real.sin (2 * π * ((m : ℝ) + 1) * x)| * (y * |axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y)|) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := hy
      rw [hF]
      simp only []
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy0]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_mul_scale (fun u => |axS (2 * i + 1) u|) (hcm m)]
  have hJ0 : 0 ≤ ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u| :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu => by
      have hu0 : (0 : ℝ) < u := hu
      positivity)
  have hsum : Summable (fun m => ∫ y in Ioi (0 : ℝ), ‖F m y‖) := by
    have hb : Summable (fun m : ℕ => (((2 * π) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|)
        * (1 / ((m : ℝ) + 1) ^ 2)) :=
      (summable_one_div_succ_pow (le_refl 2)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg (fun y => norm_nonneg _)) (fun m => ?_) hb
    rw [hFnorm m]
    have hs := Real.abs_sin_le_one (2 * π * ((m : ℝ) + 1) * x)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpi : (0 : ℝ) < π := Real.pi_pos
    have e : ((2 * π * ((m : ℝ) + 1)) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|
        = (((2 * π) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|) * (1 / ((m : ℝ) + 1) ^ 2) := by
      first | (field_simp; done) | (field_simp; ring)
    rw [e]
    have hc0 : 0 ≤ (((2 * π) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|) * (1 / ((m : ℝ) + 1) ^ 2) := by
      positivity
    calc |Real.sin (2 * π * ((m : ℝ) + 1) * x)|
          * ((((2 * π) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|) * (1 / ((m : ℝ) + 1) ^ 2))
        ≤ 1 * ((((2 * π) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * |axS (2 * i + 1) u|) * (1 / ((m : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hs hc0
      _ = _ := one_mul _
  have hswap := integral_tsum_of_summable_integral_norm hFint hsum
  -- the integrand
  have hR : ∀ y ∈ Ioi (0 : ℝ), (lO (2 * i + 1) x y - (-1) ^ ((2 * i + 1 - 1) / 2)
      * (bernoulliFun (2 * i + 1) x / ((2 * i + 1 : ℕ) : ℝ)) * y⁻¹ ^ (2 * i + 1)) * y ^ ((2 : ℤ) - 1)
      = -2 * ((2 * i).factorial : ℝ) * ∑' m : ℕ, F m y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := hy
    have ht : (∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y)) * y
        = ∑' m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x) * (y * axS (2 * i + 1) (2 * π * ((m : ℝ) + 1) * y)) := by
      rw [← tsum_mul_right]
      exact tsum_congr (fun m => by ring)
    rw [lO_rem_rows hi hx0 hx1 hy0, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one, hF]
    simp only []
    rw [← ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hR, integral_const_mul, ← hswap, tsum_congr hFval]
  have e2 : ∀ m : ℕ, Real.sin (2 * π * ((m : ℝ) + 1) * x)
      * (((2 * π * ((m : ℝ) + 1)) ^ 2)⁻¹ * ∫ u in Ioi (0 : ℝ), u * axS (2 * i + 1) u)
      = (∫ u in Ioi (0 : ℝ), u * axS (2 * i + 1) u)
        * (Real.sin (2 * π * ((m : ℝ) + 1) * x) / (2 * π * ((m : ℝ) + 1)) ^ 2) := by
    intro m
    rw [div_eq_mul_inv]
    ring
  rw [tsum_congr e2, tsum_mul_left]
  ring

/-- **`M*(lO 3 x, 2) = fS 2 x/(4π²)`.** -/
theorem Mstar_lO_three_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : Mstar (lO 3 x) 2 = fS 2 x / (4 * π ^ 2) := by
  have h := Mstar_lO_two (i := 1) le_rfl hx0 hx1
  have e : 2 * 1 + 1 = 3 := by norm_num
  rw [e, integral_mul_axS_three] at h
  rw [h]
  unfold fS
  have hfac : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac, ← tsum_div_const, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < π := Real.pi_pos
  first | (field_simp; done) | (field_simp; ring)

/-- **`M*(lO 5 x, 2) = 0`.** -/
theorem Mstar_lO_five_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : Mstar (lO 5 x) 2 = 0 := by
  have h := Mstar_lO_two (i := 2) (by norm_num) hx0 hx1
  have e : 2 * 2 + 1 = 5 := by norm_num
  rw [e, integral_mul_axS_five] at h
  rw [h]
  ring

end Tower.C6
