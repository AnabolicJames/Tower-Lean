import Mathlib
import Tower.C6.FayZero

/-!
# The odd products at `1/3` and the value `RD₃(1/3) = -2304 ζ(5)/π⁵`

At the point `1/3` the weight-5 products reduce to the single letter `H̃₅(1/3)`:

* **`third_14`**: `H̃₁H̃₄ = H̃₅/6` — `dfay_2x` at `(1/3, 1/3)` (parity moves `2/3` to `1/3`) gives `3H̃₂H̃₃ - 2H̃₁H̃₄ = -2qs₃₁`, and with
  `deg3` the products separate;
* **`third_0223`**: `(H̃⁰₂ - H̃₂)H̃₃ = -H̃₅/12` — the level-one product `fay_level1_three` at `1/3`;
* the constants by `Z → ∞` (**`kap_14_third`**, **`kap_0223_third`**).

So `Π̃(1,⅓;4,⅓;5) = M/3` and `Π̃⁰(2;3,⅓;5) - Π̃(2,⅓;3,⅓;5) = -M/6` with `M = ∫ Z⁴ H₅(⅓) = ζ(5)/(8π⁴)` (**`mellin_Hq5_third`**, the
`x`-derivative of `∫ Z⁴ H₄(x) = 24ζ(5)/(2π)⁵ · π²B₂(x)`).  The words 3, 8, 9 of `WordSplit.lean` hold on `(0, 1)` (**`word3_gen`**,
**`word8_gen`**, **`word9_gen`**, same proofs), their single-letter parts satisfy `sw₃ = 0`, `sw₈ = sw₉` (**`AD3_gen`**, **`AD8_gen`**,
**`AD9_gen`**), and parity of the letters gives **`RD3_third`**: `RD₃(1/3) = -2304 ζ(5)/π⁵`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem qs31_twothirds (Z : ℝ) : qs 3 1 (2 / 3) Z = -qs 3 1 (1 / 3) Z := by
  rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num]
  exact qs_one_sub 3 1 (1 / 3) Z

/-- `dfay_2x` at `(1/3, 1/3)`: `3H̃₂H̃₃ - 2H̃₁H̃₄ = -2 qs₃₁`. -/
theorem third_mixed {Z : ℝ} (hZ : 0 < Z) :
    3 * (Ht 2 (1 / 3) Z * Ht 3 (1 / 3) Z) - 2 * (Ht 1 (1 / 3) Z * Ht 4 (1 / 3) Z) = -2 * qs 3 1 (1 / 3) Z := by
  have h := dfay_2x (x1 := 1 / 3) (x2 := 1 / 3) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_2_twothirds hZ, Ht_3_twothirds hZ, Ht_4_twothirds hZ,
    qs31_twothirds] at h
  linear_combination h

/-- **`H̃₁H̃₄ = H̃₅/6` at `1/3`.** -/
theorem third_14 {Z : ℝ} (hZ : 0 < Z) : Ht 1 (1 / 3) Z * Ht 4 (1 / 3) Z = Ht 5 (1 / 3) Z / 6 := by
  have h := third_mixed hZ
  have d3 := deg3 (a := 1 / 3) (by norm_num) (by norm_num) hZ
  linear_combination (-1 / 3 : ℝ) * h + (-1 / 6 : ℝ) * d3

/-- **`(H̃⁰₂ - H̃₂)H̃₃ = -H̃₅/12` at `1/3`.** -/
theorem third_0223 {Z : ℝ} (hZ : 0 < Z) :
    (Ht0 2 Z - Ht 2 (1 / 3) Z) * Ht 3 (1 / 3) Z = -(Ht 5 (1 / 3) Z / 12) := by
  have h := third_mixed hZ
  have hl := fay_level1_three (a := 1 / 3) (by norm_num) (by norm_num) hZ
  have h14 := third_14 hZ
  linear_combination hl + (-1 / 2 : ℝ) * h + (-3 / 2 : ℝ) * h14

theorem tendsto_Ht0_two : Tendsto (fun Z => Ht0 2 Z) atTop (𝓝 (kap0 2)) := by
  have h := ((tendsto_qc 1 0 0).const_mul (2 : ℝ)).sub_const (1 / 12 : ℝ)
  have e : (2 : ℝ) * 0 - 1 / 12 = kap0 2 := by
    rw [kap0_two]
    norm_num
  rw [e] at h
  exact h.congr (fun Z => (Ht0_two_eq Z).symm)

theorem kap_14_third : kap 1 (1 / 3) * kap 4 (1 / 3) = kap 5 (1 / 3) / 6 := by
  have h1 : Tendsto (fun Z => Ht 1 (1 / 3) Z * Ht 4 (1 / 3) Z) atTop (𝓝 (kap 1 (1 / 3) * kap 4 (1 / 3))) :=
    (tendsto_Ht 0 (1 / 3)).mul (tendsto_Ht 3 (1 / 3))
  have h2 : Tendsto (fun Z => Ht 1 (1 / 3) Z * Ht 4 (1 / 3) Z) atTop (𝓝 (kap 5 (1 / 3) / 6)) := by
    have h : Tendsto (fun Z => Ht 5 (1 / 3) Z / 6) atTop (𝓝 (kap 5 (1 / 3) / 6)) := (tendsto_Ht 4 (1 / 3)).div_const 6
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (third_14 hZ).symm
  exact tendsto_nhds_unique h1 h2

theorem kap_0223_third : (kap0 2 - kap 2 (1 / 3)) * kap 3 (1 / 3) = -(kap 5 (1 / 3) / 12) := by
  have h1 : Tendsto (fun Z => (Ht0 2 Z - Ht 2 (1 / 3) Z) * Ht 3 (1 / 3) Z) atTop
      (𝓝 ((kap0 2 - kap 2 (1 / 3)) * kap 3 (1 / 3))) :=
    (tendsto_Ht0_two.sub (tendsto_Ht 1 (1 / 3))).mul (tendsto_Ht 2 (1 / 3))
  have h2 : Tendsto (fun Z => (Ht0 2 Z - Ht 2 (1 / 3) Z) * Ht 3 (1 / 3) Z) atTop (𝓝 (-(kap 5 (1 / 3) / 12))) := by
    have h : Tendsto (fun Z => -(Ht 5 (1 / 3) Z / 12)) atTop (𝓝 (-(kap 5 (1 / 3) / 12))) :=
      ((tendsto_Ht 4 (1 / 3)).div_const 12).neg
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Z hZ
    exact (third_0223 hZ).symm
  exact tendsto_nhds_unique h1 h2

/-- **`Π̃(1, ⅓; 4, ⅓; 5) = M/3`.** -/
theorem PiT14_third : PiT 1 4 (1 / 3) (1 / 3) 4 = (1 / 3) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 5 (1 / 3) Z := by
  unfold PiT
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
  have h := third_14 (mem_Ioi.mp hZ)
  have hk := kap_14_third
  have e5 : Ht 5 (1 / 3) Z = 2 * Hq 5 (1 / 3) Z + kap 5 (1 / 3) := rfl
  show PiF 1 4 (1 / 3) (1 / 3) 4 Z = 1 / 3 * (Z ^ 4 * Hq 5 (1 / 3) Z)
  unfold PiF
  linear_combination Z ^ 4 * h - Z ^ 4 * hk + (Z ^ 4 / 6) * e5

/-- **`Π̃⁰(2; 3, ⅓; 5) - Π̃(2, ⅓; 3, ⅓; 5) = -M/6`.** -/
theorem PiT0_sub_third :
    PiT0 2 3 (1 / 3) 4 - PiT 2 3 (1 / 3) (1 / 3) 4 = (-1 / 6) * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 5 (1 / 3) Z := by
  have i0 : IntegrableOn (PiF0 2 3 (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF0 1 2 4 (by norm_num) (by norm_num) (by norm_num)
  have i1 : IntegrableOn (PiF 2 3 (1 / 3) (1 / 3) 4) (Ioi 0) :=
    integrableOn_PiF 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold PiT0 PiT
  rw [← integral_sub i0 i1, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)
  have h := third_0223 (mem_Ioi.mp hZ)
  have hk := kap_0223_third
  have e5 : Ht 5 (1 / 3) Z = 2 * Hq 5 (1 / 3) Z + kap 5 (1 / 3) := rfl
  show PiF0 2 3 (1 / 3) 4 Z - PiF 2 3 (1 / 3) (1 / 3) 4 Z = -1 / 6 * (Z ^ 4 * Hq 5 (1 / 3) Z)
  unfold PiF0 PiF
  linear_combination Z ^ 4 * h - Z ^ 4 * hk + (-Z ^ 4 / 12) * e5

/-- **`∫₀^∞ Z⁴ H₅(1/3, Z) dZ = ζ(5)/(8π⁴)`.** -/
theorem mellin_Hq5_third : ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 5 (1 / 3) Z = zr 5 / (8 * π ^ 4) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ x : ℝ, 0 < x → x < 1 →
      ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 x Z = (24 : ℝ) / (2 * π) ^ 5 * zr 5 * (π ^ 2 * (x ^ 2 - x + 1 / 6)) := by
    intro x hx0 hx1
    have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [mellin_Hq_even (L := 4) (n := 4) (k := 2) (by decide) (by norm_num) le_rfl (by norm_num), fC_two hx0.le hx1.le,
      bernoulliFun_two_poly', hf, show (4 + 1 : ℕ) = 5 from rfl]
  have hd := hasDerivAt_mellinHq 3 4 (by norm_num) (x := 1 / 3) (by norm_num) (by norm_num)
  have hg : HasDerivAt (fun x : ℝ => (24 : ℝ) / (2 * π) ^ 5 * zr 5 * (π ^ 2 * (x ^ 2 - x + 1 / 6)))
      ((24 : ℝ) / (2 * π) ^ 5 * zr 5 * (π ^ 2 * (2 * (1 / 3) - 1))) (1 / 3) := by
    have h := ((((hasDerivAt_pow 2 (1 / 3 : ℝ)).sub (hasDerivAt_id' (1 / 3 : ℝ))).add_const (1 / 6 : ℝ)).const_mul
      (π ^ 2)).const_mul ((24 : ℝ) / (2 * π) ^ 5 * zr 5)
    convert h using 1
    norm_num
  have heq : (fun x : ℝ => ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq (3 + 1) x Z) =ᶠ[𝓝 (1 / 3)]
      (fun x : ℝ => (24 : ℝ) / (2 * π) ^ 5 * zr 5 * (π ^ 2 * (x ^ 2 - x + 1 / 6))) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num) (show (1 / 3 : ℝ) < 1 by norm_num)] with x hx
    exact e x hx.1 hx.2
  have hu := hd.unique (hg.congr_of_eventuallyEq heq)
  have hs : sK (3 + 1) = -1 := sK_four
  have hI : ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq (3 + 1 + 1) (1 / 3) Z = ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 5 (1 / 3) Z := rfl
  rw [hs, hI] at hu
  have key : (2 * π) * (∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 5 (1 / 3) Z) = (2 * π) * (zr 5 / (8 * π ^ 4)) := by
    have e2 : (2 * π) * (zr 5 / (8 * π ^ 4)) = -((24 : ℝ) / (2 * π) ^ 5 * zr 5 * (π ^ 2 * (2 * (1 / 3) - 1))) := by
      field_simp
      ring
    rw [e2, ← hu]
    ring
  exact mul_left_cancel₀ (by positivity) key

/-! ### The words 3, 8, 9 on `(0, 1)` -/

theorem word3_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    RI2 (lE 2 t) (lO 5 t) = (-1 : ℝ) / (2 * π) * PiT 1 4 t t 4 + sw3 t := by
  have h : RI2 (lE 2 t) (lO 5 t)
      = (-1) ^ 1 / π * (cL 4 * (1 / 2 * PiT 1 4 t t 4 - kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z))
        - 0 * Mstar (lE 2 t) 2
        + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) := by
    have h0 := lemmaR_lE_lO 0 3 (by decide) (by decide) ht0 ht1 ht0 ht1
    rw [perword_bge2 0 3 (by norm_num) ht0 ht1 ht0 ht1] at h0
    exact h0
  rw [h]
  unfold sw3
  simp only [cL_four]
  ring

theorem word8_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    RI2 (lO 3 t) (lE 4 0) = (1 : ℝ) / (2 * π) * PiT0 2 3 t 4 + sw8 t := by
  have h : RI2 (lO 3 t) (lE 4 0)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT0 2 3 t 4 - kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg : IsPP (lE 4 0) (Polynomial.C (-1 / 120) * Polynomial.X ^ 4)
        (Polynomial.C ((bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ))) := by
      rw [bernoulli_four_div]
      exact isPP_lE_four_zero
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) ht0 ht1 hg
    rw [perword0_bge2 1 2 (by norm_num) ht0 ht1] at h0
    exact h0
  rw [h]
  unfold sw8
  simp only [cL_three]
  ring

theorem word9_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    RI2 (lO 3 t) (lE 4 t) = (1 : ℝ) / (2 * π) * PiT 2 3 t t 4 + sw9 t := by
  have h : RI2 (lO 3 t) (lE 4 t)
      = (-1) ^ 1 / π * (cL 3 * (1 / 2 * PiT 2 3 t t 4 - kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z))
        - (bernoulli 4 : ℝ) / ((4 : ℕ) : ℝ) * Mstar (lO 3 t) 2
        + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) := by
    have hg := isPP_lE (k := 4) (by norm_num) (by decide) ht0 ht1
    have h0 := lemmaR_lO_lE 1 2 (by decide) (by decide) ht0 ht1 hg
    rw [perword_bge2 1 2 (by norm_num) ht0 ht1 ht0 ht1] at h0
    exact h0
  rw [h]
  unfold sw9
  simp only [cL_three]
  ring

theorem AD3_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (-1) ^ 1 / π * (-((1 : ℝ) * (kap 1 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 4 t Z)))
      + (-1) ^ 1 * (bernoulliFun 2 t / ((2 : ℕ) : ℝ)) * (Mstar (lO 5 t) (2 - ((2 : ℕ) : ℤ)) / (1 - ((2 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := ht0.le
  have hα1 : t ≤ (1 : ℝ) := ht1.le
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_4 hα0 hα1, D_lO5 ht0 ht1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

theorem AD8_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap0 2 * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 0) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := ht0.le
  have hα1 : t ≤ (1 : ℝ) := ht1.le
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE40_m1, kap0_two]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

theorem AD9_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (-1) ^ 1 / π * (-((-1 : ℝ) * (kap 2 t * ∫ Z in Ioi (0 : ℝ), Z ^ 4 * Hq 3 t Z)))
      + (-1) ^ 1 * (bernoulliFun 3 t / ((3 : ℕ) : ℝ)) * (Mstar (lE 4 t) (2 - ((3 : ℕ) : ℤ)) / (1 - ((3 : ℕ) : ℝ))) = 0 := by
  have hα0 : (0 : ℝ) ≤ t := ht0.le
  have hα1 : t ≤ (1 : ℝ) := ht1.le
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [IH_4_3 hα0 hα1, D_lE4_m1 ht0 ht1]
  push_cast
  first | (field_simp; done) | (field_simp; ring) | ring

theorem sw3_gen {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : sw3 t = 0 := by
  unfold sw3
  linear_combination AD3_gen ht0 ht1

theorem sw8_sub_sw9 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : sw8 t - sw9 t = 0 := by
  unfold sw8 sw9
  linear_combination AD8_gen ht0 ht1 - AD9_gen ht0 ht1

/-! ### `RD₃(1/3)` -/

theorem RI2_lO5_twothirds :
    RI2 (lE 2 (1 / 3)) (lO 5 (2 / 3)) = -RI2 (lE 2 (1 / 3)) (lO 5 (1 / 3)) := by
  have e : RI2 (lE 2 (1 / 3)) (lO 5 (2 / 3)) = RI2 (lE 2 (1 / 3)) (fun y => (-1) * lO 5 (1 / 3) y) := by
    refine RI2_congr (fun y _ => rfl) (fun y _ => ?_)
    show lO 5 (2 / 3) y = (-1) * lO 5 (1 / 3) y
    rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, lO_one_sub]
    ring
  rw [e, RI2_const_mul_right (isLetter_lE (k := 2) (by norm_num) (⟨1, rfl⟩ : Even 2) (x := 1 / 3) (by norm_num) (by norm_num))
    (isLetter_lO (k := 5) (by norm_num) (⟨2, rfl⟩ : Odd 5) (x := 1 / 3) (by norm_num) (by norm_num))]
  ring

theorem RI2_lE4_twothirds :
    RI2 (lO 3 (1 / 3)) (lE 4 (2 / 3)) = RI2 (lO 3 (1 / 3)) (lE 4 (1 / 3)) := by
  refine RI2_congr (fun y _ => rfl) (fun y _ => ?_)
  rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, lE_one_sub]

/-- **`RD₃(1/3) = -2304 ζ(5)/π⁵`.** -/
theorem RD3_third : RD3 (1 / 3) = -2304 * zr 5 / π ^ 5 := by
  have h3 := word3_gen (t := 1 / 3) (by norm_num) (by norm_num)
  have h8 := word8_gen (t := 1 / 3) (by norm_num) (by norm_num)
  have h9 := word9_gen (t := 1 / 3) (by norm_num) (by norm_num)
  have hs3 := sw3_gen (t := 1 / 3) (by norm_num) (by norm_num)
  have hs89 := sw8_sub_sw9 (t := 1 / 3) (by norm_num) (by norm_num)
  have h14 := PiT14_third
  have h0 := PiT0_sub_third
  have hM := mellin_Hq5_third
  unfold RD3
  rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num, RI2_lO5_twothirds, RI2_lE4_twothirds, h3, h8, h9]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  linear_combination (-221184 / π) * h14 + (-331776 / π) * h0 + (442368 : ℝ) * hs3 + (-663552 : ℝ) * hs89
    + (-18432 / π) * hM

end Tower.C6
