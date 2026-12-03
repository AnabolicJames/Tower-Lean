import Mathlib
import Tower.C6.KappaTower

/-!
# The Gram rung, step 10 (part 3): small-`Z` bounds and the completed product integrals

The completed letter `Ht K x Z = 2 H_K(x, Z) + κ_K(x)` is controlled at both ends of `(0, ∞)`:

* `Z → 0` (`abs_Ht_le_small`): through the tower (`Hq_eq_tower`), `|Ht (j+1) x Z| ≤ CH j x₀ / Z` on `(0, 1]` for
  `x ∈ [x₀, 1 - x₀]`; the towers decay like `e^{-π x₀ / Z}` (`abs_GTw_le`) and the corrections of weight one and two
  give the single power `1/Z` (`abs_corrT_le`).
* `Z → ∞` (`abs_Ht_sub_kap_le`): `|Ht K x Z - κ_K(x)| ≤ 2 mnS (K-1) 0 (1/2) e^{-πZ}` for `Z ≥ 1`.
* `κ_K` is bounded on `[x₀, 1 - x₀]` (`abs_kap_le`, from the relation at `t = 1`).

So `PiF A B x y n Z = Z^n (Ht A x Z Ht B y Z - κ_A(x) κ_B(y))` is dominated by `PM (Z^n + e^π) e^{-πZ}` for `n ≥ 2`
(`abs_PiF_le`), hence integrable on `(0, ∞)` (`integrableOn_PiF`); `PiT A B x y n` is its integral
(`PiT A B x y (s - 1)` is the completed product integral `Π̃(A, x; B, y; s)`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-! ### Elementary inequalities -/

theorem absSub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  calc |a + -b| ≤ |a| + |-b| := abs_add_le a (-b)
    _ = |a| + |b| := by rw [abs_neg]

theorem absAdd3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (by linarith [abs_add_le a b])

/-- `Y^j e^{-cY} ≤ j!/c^j` for `c > 0`, `Y ≥ 0`. -/
theorem pow_mul_exp_le (j : ℕ) {c Y : ℝ} (hc : 0 < c) (hY : 0 ≤ Y) :
    Y ^ j * Real.exp (-(c * Y)) ≤ (j.factorial : ℝ) / c ^ j := by
  have h := Real.pow_div_factorial_le_exp (c * Y) (mul_nonneg hc.le hY) j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hcj : 0 < c ^ j := pow_pos hc j
  have he : 0 < Real.exp (c * Y) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he hcj]
  rw [div_le_iff₀ hf, mul_pow] at h
  linarith

theorem abs_cL (j : ℕ) : |cL (j + 1)| = 1 := by
  rcases mul_self_eq_one_iff.mp (cL_mul_self j) with h | h
  · rw [h, abs_one]
  · rw [h, abs_neg, abs_one]

/-! ### The completed letters -/

/-- The completed letter `H̃_K(x, Z) = 2 H_K(x, Z) + κ_K(x)`. -/
noncomputable def Ht (K : ℕ) (x Z : ℝ) : ℝ := 2 * Hq K x Z + kap K x

theorem abs_corrT_le (j : ℕ) {x Y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hY : 1 ≤ Y) :
    Y ^ (j + 1) * |corrT j x Y| ≤ Y / 2 := by
  have hY0 : 0 < Y := by linarith
  match j with
  | 0 =>
    show Y ^ 1 * |x - 1 / 2| ≤ Y / 2
    have h : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_left h hY0.le
    rw [pow_one]
    linarith
  | 1 =>
    show Y ^ 2 * |-(2 * π * Y)⁻¹| ≤ Y / 2
    have hp : 0 < 2 * π * Y := by positivity
    rw [abs_neg, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp]
    have h3 : 0 ≤ (π - 1) * Y ^ 2 := mul_nonneg (by linarith [Real.pi_gt_three]) (sq_nonneg Y)
    nlinarith [h3]
  | (n + 2) =>
    show Y ^ (n + 2 + 1) * |(0 : ℝ)| ≤ Y / 2
    rw [abs_zero, mul_zero]
    linarith

theorem abs_GTw_le (j : ℕ) {x0 x Y : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0) (hY : 1 ≤ Y) :
    |GTw j x Y| ≤ 2 * twU j 0 x0 (1 / 2) * Real.exp (-(π * x0 * Y)) := by
  have hY0 : 0 < Y := by linarith
  have h1 := abs_tw_le j 0 hx0 ⟨hxl, by linarith⟩ hY0
  have h2 := abs_tw_le j 0 (x := 1 - x) hx0 ⟨by linarith, by linarith⟩ hY0
  have hU := twU_le j 0 hx0 hY
  have hs : |((-1 : ℝ) ^ (j + 1))| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have h3 : |(-1 : ℝ) ^ (j + 1) * twr j 0 (1 - x) Y| = |twr j 0 (1 - x) Y| := by
    rw [abs_mul, hs, one_mul]
  unfold GTw
  have h4 := abs_add_le (twr j 0 x Y) ((-1 : ℝ) ^ (j + 1) * twr j 0 (1 - x) Y)
  rw [h3] at h4
  linarith

/-- The constant of the small-`Z` bound. -/
noncomputable def CH (j : ℕ) (x0 : ℝ) : ℝ :=
  2 * twU j 0 x0 (1 / 2) * ((j.factorial : ℝ) / (π * x0) ^ j) + 1 / 2

theorem CH_nonneg (j : ℕ) {x0 : ℝ} (hx0 : 0 < x0) : 0 ≤ CH j x0 := by
  unfold CH
  have h1 := twU_nonneg j 0 x0 (1 / 2)
  have h2 : 0 ≤ (j.factorial : ℝ) / (π * x0) ^ j :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_pos Real.pi_pos hx0).le _)
  have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1) h2
  linarith

/-- **Small `Z`**: `|H̃_{j+1}(x, Z)| ≤ CH j x₀ / Z` for `0 < Z ≤ 1`, `x ∈ [x₀, 1 - x₀]`. -/
theorem abs_Ht_le_small (j : ℕ) {x0 x Z : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    (hZ0 : 0 < Z) (hZ1 : Z ≤ 1) : |Ht (j + 1) x Z| ≤ CH j x0 / Z := by
  have hYp : 0 < Z⁻¹ := inv_pos.mpr hZ0
  have hY : 1 ≤ Z⁻¹ := (one_le_inv₀ hZ0).mpr hZ1
  have he : Ht (j + 1) x Z = cL (j + 1) * Z⁻¹ ^ (j + 1) * (GTw j x Z⁻¹ - corrT j x Z⁻¹) :=
    Hq_eq_tower j (by linarith) (by linarith) hZ0
  have hG := abs_GTw_le j hx0 hxl hxu hY
  have hC := abs_corrT_le j (x := x) (by linarith) (by linarith) hY
  have hP := pow_mul_exp_le j (mul_pos Real.pi_pos hx0) hYp.le
  have hU0 := twU_nonneg j 0 x0 (1 / 2)
  have hpow : 0 ≤ Z⁻¹ ^ (j + 1) := pow_nonneg hYp.le _
  rw [he, abs_mul, abs_mul, abs_cL, one_mul, abs_of_nonneg hpow, div_eq_mul_inv]
  have h1 : Z⁻¹ ^ (j + 1) * |GTw j x Z⁻¹ - corrT j x Z⁻¹|
      ≤ Z⁻¹ ^ (j + 1) * |GTw j x Z⁻¹| + Z⁻¹ ^ (j + 1) * |corrT j x Z⁻¹| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (absSub_le _ _) hpow
  have h2 : Z⁻¹ ^ (j + 1) * |GTw j x Z⁻¹|
      ≤ Z⁻¹ * (2 * twU j 0 x0 (1 / 2) * ((j.factorial : ℝ) / (π * x0) ^ j)) := by
    calc Z⁻¹ ^ (j + 1) * |GTw j x Z⁻¹|
        ≤ Z⁻¹ ^ (j + 1) * (2 * twU j 0 x0 (1 / 2) * Real.exp (-(π * x0 * Z⁻¹))) :=
          mul_le_mul_of_nonneg_left hG hpow
      _ = Z⁻¹ * (2 * twU j 0 x0 (1 / 2)) * (Z⁻¹ ^ j * Real.exp (-(π * x0 * Z⁻¹))) := by ring
      _ ≤ Z⁻¹ * (2 * twU j 0 x0 (1 / 2)) * ((j.factorial : ℝ) / (π * x0) ^ j) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg hYp.le (mul_nonneg (by norm_num) hU0))
      _ = Z⁻¹ * (2 * twU j 0 x0 (1 / 2) * ((j.factorial : ℝ) / (π * x0) ^ j)) := by ring
  unfold CH
  nlinarith [h1, h2, hC]

/-- The constant of the bound of `κ_K` on `[x₀, 1 - x₀]`. -/
noncomputable def CK (j : ℕ) (x0 : ℝ) : ℝ := 2 * twU j 0 x0 (1 / 2) + 1 / 2 + 2 * mnS j 0 1

theorem CK_nonneg (j : ℕ) (x0 : ℝ) : 0 ≤ CK j x0 := by
  unfold CK
  have h1 := twU_nonneg j 0 x0 (1 / 2)
  have h2 := mnS_nonneg j 0 1
  linarith

theorem abs_kap_le (j : ℕ) {x0 x : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0) :
    |kap (j + 1) x| ≤ CK j x0 := by
  have he := kap_eq_of_tower j (tower_eq_Hq j) (x := x) (by linarith) (by linarith)
  have hG := abs_GTw_le j hx0 hxl hxu (le_refl (1 : ℝ))
  have hC := abs_corrT_le j (x := x) (Y := 1) (by linarith) (by linarith) (le_refl 1)
  have hH := abs_Hq_le (j + 1) x one_pos
  rw [Nat.add_sub_cancel] at hH
  have he1 : Real.exp (-(π * x0 * 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_pos Real.pi_pos hx0
    linarith
  have hU0 := twU_nonneg j 0 x0 (1 / 2)
  have hE : 2 * twU j 0 x0 (1 / 2) * Real.exp (-(π * x0 * 1)) ≤ 2 * twU j 0 x0 (1 / 2) := by
    have := mul_nonneg hU0 (sub_nonneg.mpr he1)
    nlinarith [this]
  rw [one_pow, one_mul] at hC
  have hs1 := absSub_le (cL (j + 1) * (GTw j x 1 - corrT j x 1)) (2 * Hq (j + 1) x 1)
  have hs2 := absSub_le (GTw j x 1) (corrT j x 1)
  rw [abs_mul (cL (j + 1)) (GTw j x 1 - corrT j x 1), abs_cL, one_mul, abs_mul (2 : ℝ) (Hq (j + 1) x 1),
    abs_two] at hs1
  rw [he]
  unfold CK
  linarith

/-- The constant of the large-`Z` bound. -/
noncomputable def EH (j : ℕ) : ℝ := 2 * mnS j 0 (1 / 2)

theorem EH_nonneg (j : ℕ) : 0 ≤ EH j := by
  unfold EH
  have := mnS_nonneg j 0 (1 / 2)
  linarith

/-- **Large `Z`**: `|H̃_{j+1}(x, Z) - κ_{j+1}(x)| ≤ EH j e^{-πZ}` for `Z ≥ 1`. -/
theorem abs_Ht_sub_kap_le (j : ℕ) (x : ℝ) {Z : ℝ} (hZ : 1 ≤ Z) :
    |Ht (j + 1) x Z - kap (j + 1) x| ≤ EH j * Real.exp (-(π * Z)) := by
  have h1 := abs_Hq_le (j + 1) x (by linarith : (0 : ℝ) < Z)
  rw [Nat.add_sub_cancel] at h1
  have h2 := mnS_le j 0 hZ
  have e : Ht (j + 1) x Z - kap (j + 1) x = 2 * Hq (j + 1) x Z := by
    unfold Ht
    ring
  rw [e, abs_mul, abs_two]
  unfold EH
  linarith

/-! ### Products -/

theorem prod_sub_bound {a b p q E1 E2 K1 K2 e : ℝ} (hd : |a - p| ≤ E1 * e) (hf : |b - q| ≤ E2 * e)
    (hp : |p| ≤ K1) (hq : |q| ≤ K2) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) :
    |a * b - p * q| ≤ (E1 * K2 + K1 * E2 + E1 * E2) * e := by
  have e1 : a * b - p * q = (a - p) * q + p * (b - q) + (a - p) * (b - q) := by ring
  have hq0 : 0 ≤ |q| := abs_nonneg q
  have hp0 : 0 ≤ |p| := abs_nonneg p
  have hf0 : 0 ≤ |b - q| := abs_nonneg _
  have t1 : |a - p| * |q| ≤ E1 * e * K2 := mul_le_mul hd hq hq0 (mul_nonneg hE1 he0)
  have t2 : |p| * |b - q| ≤ K1 * (E2 * e) := mul_le_mul hp hf hf0 (hp0.trans hp)
  have t3 : |a - p| * |b - q| ≤ E1 * e * (E2 * e) := mul_le_mul hd hf hf0 (mul_nonneg hE1 he0)
  have t4 : E1 * e * (E2 * e) ≤ E1 * E2 * e := by
    have h : E1 * e * (E2 * e) = (E1 * E2 * e) * e := by ring
    rw [h]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hE1 hE2) he0) he1
  have h3 := absAdd3_le ((a - p) * q) (p * (b - q)) ((a - p) * (b - q))
  rw [abs_mul, abs_mul, abs_mul] at h3
  rw [e1]
  nlinarith [t1, t2, t3, t4, h3]

theorem prod_sub_bound_small {a b p q C1 C2 K1 K2 Z : ℝ} (hZ : 0 < Z) (hZ1 : Z ≤ 1) (m : ℕ)
    (ha : |a| * Z ≤ C1) (hb : |b| * Z ≤ C2) (hp : |p| ≤ K1) (hq : |q| ≤ K2) :
    Z ^ (m + 2) * |a * b - p * q| ≤ C1 * C2 + K1 * K2 := by
  have hZm : Z ^ m ≤ 1 := pow_le_one₀ hZ.le hZ1
  have hZm0 : 0 ≤ Z ^ m := pow_nonneg hZ.le m
  have hZ2 : Z ^ (m + 2) ≤ 1 := pow_le_one₀ hZ.le hZ1
  have hZ20 : 0 ≤ Z ^ (m + 2) := pow_nonneg hZ.le _
  have ha0 : 0 ≤ |a| * Z := mul_nonneg (abs_nonneg a) hZ.le
  have hb0 : 0 ≤ |b| * Z := mul_nonneg (abs_nonneg b) hZ.le
  have hC1 : 0 ≤ C1 := ha0.trans ha
  have hC2 : 0 ≤ C2 := hb0.trans hb
  have t1 : (|a| * Z) * (|b| * Z) ≤ C1 * C2 := mul_le_mul ha hb hb0 hC1
  have t1' : Z ^ m * ((|a| * Z) * (|b| * Z)) ≤ C1 * C2 :=
    (mul_le_mul_of_nonneg_left t1 hZm0).trans (mul_le_of_le_one_left (mul_nonneg hC1 hC2) hZm)
  have t2 : |p| * |q| ≤ K1 * K2 := mul_le_mul hp hq (abs_nonneg q) ((abs_nonneg p).trans hp)
  have t2' : Z ^ (m + 2) * (|p| * |q|) ≤ K1 * K2 :=
    (mul_le_of_le_one_left (mul_nonneg (abs_nonneg p) (abs_nonneg q)) hZ2).trans t2
  have hs := absSub_le (a * b) (p * q)
  rw [abs_mul, abs_mul] at hs
  have e : Z ^ (m + 2) * (|a| * |b| + |p| * |q|)
      = Z ^ m * ((|a| * Z) * (|b| * Z)) + Z ^ (m + 2) * (|p| * |q|) := by ring
  calc Z ^ (m + 2) * |a * b - p * q| ≤ Z ^ (m + 2) * (|a| * |b| + |p| * |q|) :=
        mul_le_mul_of_nonneg_left hs hZ20
    _ = Z ^ m * ((|a| * Z) * (|b| * Z)) + Z ^ (m + 2) * (|p| * |q|) := e
    _ ≤ C1 * C2 + K1 * K2 := add_le_add t1' t2'

/-! ### The completed product integrals -/

/-- `Z^n (H̃_A(x, Z) H̃_B(y, Z) - κ_A(x) κ_B(y))`. -/
noncomputable def PiF (A B : ℕ) (x y : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  Z ^ n * (Ht A x Z * Ht B y Z - kap A x * kap B y)

/-- The completed product integral: `PiT A B x y (s - 1) = Π̃(A, x; B, y; s)`. -/
noncomputable def PiT (A B : ℕ) (x y : ℝ) (n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), PiF A B x y n Z

/-- The constant of the majorant of `PiF`. -/
noncomputable def PM (i j : ℕ) (x0 : ℝ) : ℝ :=
  CH i x0 * CH j x0 + CK i x0 * CK j x0 + EH i * CK j x0 + CK i x0 * EH j + EH i * EH j

/-- **The majorant**: `|PiF (i+1) (j+1) x y (m+2) Z| ≤ PM (Z^{m+2} + e^π) e^{-πZ}` for `x, y ∈ [x₀, 1 - x₀]`. -/
theorem abs_PiF_le (i j : ℕ) {x0 x y : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    (hyl : x0 ≤ y) (hyu : y ≤ 1 - x0) (m : ℕ) {Z : ℝ} (hZ : 0 < Z) :
    |PiF (i + 1) (j + 1) x y (m + 2) Z|
      ≤ PM i j x0 * (Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
  have hEi := EH_nonneg i
  have hEj := EH_nonneg j
  have hKi := CK_nonneg i x0
  have hKj := CK_nonneg j x0
  have hHi := CH_nonneg i hx0
  have hHj := CH_nonneg j hx0
  have hPM0 : 0 ≤ PM i j x0 := by
    unfold PM
    have := mul_nonneg hHi hHj
    have := mul_nonneg hKi hKj
    have := mul_nonneg hEi hKj
    have := mul_nonneg hKi hEj
    have := mul_nonneg hEi hEj
    linarith
  have he0 : 0 ≤ Real.exp (-(π * Z)) := (Real.exp_pos _).le
  have hZn : 0 ≤ Z ^ (m + 2) := pow_nonneg hZ.le _
  have hb2 : 0 ≤ Z ^ (m + 2) * Real.exp (-(π * Z)) := mul_nonneg hZn he0
  unfold PiF
  rw [abs_mul, abs_of_nonneg hZn]
  rcases le_total Z 1 with hZ1 | hZ1
  · have hA := (le_div_iff₀ hZ).mp (abs_Ht_le_small i hx0 hxl hxu hZ hZ1)
    have hB := (le_div_iff₀ hZ).mp (abs_Ht_le_small j hx0 hyl hyu hZ hZ1)
    have h := prod_sub_bound_small hZ hZ1 m hA hB (abs_kap_le i hx0 hxl hxu) (abs_kap_le j hx0 hyl hyu)
    have hb1 : 1 ≤ Real.exp π * Real.exp (-(π * Z)) := by
      rw [← Real.exp_add]
      have h0 : 0 ≤ π + -(π * Z) := by nlinarith [Real.pi_pos]
      linarith [Real.add_one_le_exp (π + -(π * Z))]
    have hPM : CH i x0 * CH j x0 + CK i x0 * CK j x0 ≤ PM i j x0 := by
      unfold PM
      have := mul_nonneg hEi hKj
      have := mul_nonneg hKi hEj
      have := mul_nonneg hEi hEj
      linarith
    have hfin : PM i j x0 ≤ PM i j x0 * (Z ^ (m + 2) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Z ^ (m + 2) * Real.exp (-(π * Z))
        + Real.exp π * Real.exp (-(π * Z))) hPM0
      linarith
    linarith
  · have hd := abs_Ht_sub_kap_le i x hZ1
    have hf := abs_Ht_sub_kap_le j y hZ1
    have he1 : Real.exp (-(π * Z)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.pi_pos]
    have h := prod_sub_bound hd hf (abs_kap_le i hx0 hxl hxu) (abs_kap_le j hx0 hyl hyu) he0 he1 hEi hEj
    have hPM : EH i * CK j x0 + CK i x0 * EH j + EH i * EH j ≤ PM i j x0 := by
      unfold PM
      have := mul_nonneg hHi hHj
      have := mul_nonneg hKi hKj
      linarith
    have h5 : Z ^ (m + 2) * |Ht (i + 1) x Z * Ht (j + 1) y Z - kap (i + 1) x * kap (j + 1) y|
        ≤ Z ^ (m + 2) * (PM i j x0 * Real.exp (-(π * Z))) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hPM he0)) hZn
    have h6 := mul_nonneg hPM0 (mul_nonneg (Real.exp_pos π).le he0)
    nlinarith [h5, h6]

theorem integrableOn_pow_mul_exp_neg_pi (n : ℕ) :
    IntegrableOn (fun Z : ℝ => Z ^ n * Real.exp (-(π * Z))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := π)
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith) one_pos Real.pi_pos
  refine h.congr_fun (fun Z _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem integrableOn_exp_neg_pi : IntegrableOn (fun Z : ℝ => Real.exp (-(π * Z))) (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_pi 0).congr_fun (fun Z _ => ?_) measurableSet_Ioi
  simp only [pow_zero, one_mul]

theorem integrableOn_PiB (M : ℝ) (n : ℕ) :
    IntegrableOn (fun Z : ℝ => M * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))))
      (Ioi 0) := by
  have h1 := integrableOn_pow_mul_exp_neg_pi n
  have h2 := Integrable.const_mul integrableOn_exp_neg_pi (Real.exp π)
  exact Integrable.const_mul (Integrable.add h1 h2) M

theorem continuousOn_PiF (A B : ℕ) (x y : ℝ) (n : ℕ) : ContinuousOn (PiF A B x y n) (Ioi 0) := by
  have hA : ContinuousOn (fun Z => 2 * Hq A x Z + kap A x) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_Hq A x)).add continuousOn_const
  have hB : ContinuousOn (fun Z => 2 * Hq B y Z + kap B y) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_Hq B y)).add continuousOn_const
  show ContinuousOn (fun Z => Z ^ n * ((2 * Hq A x Z + kap A x) * (2 * Hq B y Z + kap B y) - kap A x * kap B y))
    (Ioi 0)
  exact (continuous_pow n).continuousOn.mul ((hA.mul hB).sub continuousOn_const)

/-- **The completed products are integrable** on `(0, ∞)` for `0 < x, y < 1` and exponent `n ≥ 2`. -/
theorem integrableOn_PiF (i j m : ℕ) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    IntegrableOn (PiF (i + 1) (j + 1) x y (m + 2)) (Ioi 0) := by
  obtain ⟨x0, hp, h1, h2, h3, h4⟩ : ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ x ∧ x0 ≤ 1 - x ∧ x0 ≤ y ∧ x0 ≤ 1 - y :=
    ⟨min (min x (1 - x)) (min y (1 - y)), lt_min (lt_min hx0 (by linarith)) (lt_min hy0 (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine (integrableOn_PiB (PM i j x0) (m + 2)).mono'
    ((continuousOn_PiF _ _ x y _).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ => ?_))
  rw [Real.norm_eq_abs]
  exact abs_PiF_le i j hp h1 (by linarith) h3 (by linarith) m hZ

end Tower.C6
