import Mathlib
import Tower.C6.LemmaRword

/-!
# Wave C6-L73: the split of the per-word integrand (second letter off the lattice)

Step 12, part 1.  For `0 < α, β < 1` the per-word integral of Lemma R′ splits into the correction terms
and `c_{b+1} [(1/2) Π̃(K, β; L, α) - κ_K(β) ∫ Z^n H_L(α, Z) dZ]`, `K = a+1`, `L = b+1`, `n = a+b+1`, using
`Z^n H_K(β) H̃_L(α) = (1/2) PiF - κ_K(β) Z^n H_L(α)` and the integrability of `Z^n H_L(α)` (`n ≥ 1`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem abs_Hq_small (j : ℕ) {x0 x Z : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    (hZ0 : 0 < Z) (hZ1 : Z ≤ 1) : |Hq (j + 1) x Z| ≤ (CH j x0 / Z + CK j x0) / 2 := by
  have h1 := abs_Ht_le_small j hx0 hxl hxu hZ0 hZ1
  have h2 := abs_kap_le j hx0 hxl hxu
  have e : Hq (j + 1) x Z = (Ht (j + 1) x Z - kap (j + 1) x) / 2 := by
    unfold Ht
    ring
  have h3 := absSub_le (Ht (j + 1) x Z) (kap (j + 1) x)
  rw [e, abs_div, abs_two]
  linarith

theorem abs_Hq_large (K : ℕ) (x : ℝ) {Z : ℝ} (hZ : 1 ≤ Z) :
    |Hq K x Z| ≤ mnS (K - 1) 0 (1 / 2) * Real.exp (-(π * Z)) :=
  (abs_Hq_le K x (by linarith)).trans (mnS_le (K - 1) 0 hZ)

/-- The constant of the majorant of `Z^n H_{j+1}(x, Z)`. -/
noncomputable def MH (j : ℕ) (x0 : ℝ) : ℝ := (CH j x0 + CK j x0) / 2 + mnS j 0 (1 / 2)

theorem pow_succ_mul_small {Z A B : ℝ} (hZ : Z ≠ 0) (m : ℕ) :
    Z ^ (m + 1) * ((A / Z + B) / 2) = (Z ^ m * A + Z ^ (m + 1) * B) / 2 := by
  rw [pow_succ]
  first
    | (field_simp; done)
    | (field_simp; ring)

theorem abs_powHq_le (j n : ℕ) (hn : 1 ≤ n) {x0 x : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    {Z : ℝ} (hZ : 0 < Z) :
    |Z ^ n * Hq (j + 1) x Z| ≤ MH j x0 * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
  have hCH := CH_nonneg j hx0
  have hCK := CK_nonneg j x0
  have hmn := mnS_nonneg j 0 (1 / 2)
  have hMH : 0 ≤ MH j x0 := by
    unfold MH
    linarith
  have hZn : 0 ≤ Z ^ n := pow_nonneg hZ.le n
  have he : 0 < Real.exp (-(π * Z)) := Real.exp_pos _
  have hep : 0 ≤ Real.exp π * Real.exp (-(π * Z)) := by positivity
  have hZe : 0 ≤ Z ^ n * Real.exp (-(π * Z)) := mul_nonneg hZn he.le
  rw [abs_mul, abs_of_nonneg hZn]
  rcases le_total Z 1 with h1 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs := abs_Hq_small j hx0 hxl hxu hZ h1
    have hZm : Z ^ m ≤ 1 := pow_le_one₀ hZ.le h1
    have hZm1 : Z ^ (m + 1) ≤ 1 := pow_le_one₀ hZ.le h1
    have hE : 1 ≤ Real.exp π * Real.exp (-(π * Z)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    have t1 : Z ^ m * CH j x0 ≤ CH j x0 := mul_le_of_le_one_left hCH hZm
    have t2 : Z ^ (m + 1) * CK j x0 ≤ CK j x0 := mul_le_of_le_one_left hCK hZm1
    calc Z ^ (m + 1) * |Hq (j + 1) x Z| ≤ Z ^ (m + 1) * ((CH j x0 / Z + CK j x0) / 2) :=
          mul_le_mul_of_nonneg_left hs hZn
      _ = (Z ^ m * CH j x0 + Z ^ (m + 1) * CK j x0) / 2 := pow_succ_mul_small hZ.ne' m
      _ ≤ MH j x0 := by
          unfold MH
          linarith
      _ ≤ MH j x0 * (Real.exp π * Real.exp (-(π * Z))) := le_mul_of_one_le_right hMH hE
      _ ≤ MH j x0 * (Z ^ (m + 1) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) :=
          mul_le_mul_of_nonneg_left (by linarith) hMH
  · have hl := abs_Hq_large (j + 1) x h1
    rw [Nat.add_sub_cancel] at hl
    have hle : mnS j 0 (1 / 2) ≤ MH j x0 := by
      unfold MH
      linarith
    calc Z ^ n * |Hq (j + 1) x Z| ≤ Z ^ n * (mnS j 0 (1 / 2) * Real.exp (-(π * Z))) :=
          mul_le_mul_of_nonneg_left hl hZn
      _ = mnS j 0 (1 / 2) * (Z ^ n * Real.exp (-(π * Z))) := by ring
      _ ≤ MH j x0 * (Z ^ n * Real.exp (-(π * Z))) := mul_le_mul_of_nonneg_right hle hZe
      _ ≤ MH j x0 * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) :=
          mul_le_mul_of_nonneg_left (by linarith) hMH

/-- `Z^n H_{j+1}(x, Z)` is integrable on `(0, ∞)` for `n ≥ 1`, `0 < x < 1`. -/
theorem integrableOn_powHq (j n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun Z => Z ^ n * Hq (j + 1) x Z) (Ioi 0) := by
  obtain ⟨x0, hp, h1, h2⟩ : ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ x ∧ x0 ≤ 1 - x :=
    ⟨min x (1 - x), lt_min hx0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hc : ContinuousOn (fun Z => Z ^ n * Hq (j + 1) x Z) (Ioi 0) :=
    (continuous_pow n).continuousOn.mul (continuousOn_Hq (j + 1) x)
  refine (integrableOn_PiB (MH j x0) n).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ => ?_))
  rw [Real.norm_eq_abs]
  exact abs_powHq_le j n hn hp h1 (by linarith) hZ

/-- `Z^n H_K(β) H̃_L(α) = (1/2) PiF - κ_K(β) Z^n H_L(α)`. -/
theorem qt_pt (K L n : ℕ) (α β Z : ℝ) :
    Z ^ n * Hq K β Z * Ht L α Z = 1 / 2 * PiF K L β α n Z - kap K β * (Z ^ n * Hq L α Z) := by
  unfold PiF Ht
  ring

theorem integrableOn_QT (i j n : ℕ) (hn : 2 ≤ n) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    IntegrableOn (fun Z => Z ^ n * Hq (i + 1) β Z * Ht (j + 1) α Z) (Ioi 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := integrableOn_PiF i j m hβ0 hβ1 hα0 hα1
  have h2 := integrableOn_powHq j (m + 2) (by omega) hα0 hα1
  have h3 := Integrable.sub (Integrable.const_mul h1 (1 / 2)) (Integrable.const_mul h2 (kap (i + 1) β))
  refine IntegrableOn.congr_fun h3 (fun Z _ => ?_) measurableSet_Ioi
  exact (qt_pt (i + 1) (j + 1) (m + 2) α β Z).symm

/-- `∫ Z^n H_K(β) H̃_L(α) = (1/2) Π̃ - κ_K(β) ∫ Z^n H_L(α)`. -/
theorem integral_QT (i j n : ℕ) (hn : 2 ≤ n) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (i + 1) β Z * Ht (j + 1) α Z
      = 1 / 2 * PiT (i + 1) (j + 1) β α n - kap (i + 1) β * ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (j + 1) α Z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := integrableOn_PiF i j m hβ0 hβ1 hα0 hα1
  have h2 := integrableOn_powHq j (m + 2) (by omega) hα0 hα1
  have hc := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => qt_pt (i + 1) (j + 1) (m + 2) α β Z)
  rw [hc, integral_sub (Integrable.const_mul h1 (1 / 2)) (Integrable.const_mul h2 (kap (i + 1) β)),
    integral_const_mul, integral_const_mul]
  rfl

/-- **The per-word integral, `b ≥ 2`** (no correction term). -/
theorem perword_bge2 (a b : ℕ) (hb : 2 ≤ b) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = cL (b + 1) * (1 / 2 * PiT (a + 1) (b + 1) β α (a + b + 1)
        - kap (a + 1) β * ∫ Z in Ioi (0 : ℝ), Z ^ (a + b + 1) * Hq (b + 1) α Z) := by
  have hc : ∀ Z : ℝ, corrT b α Z⁻¹ = 0 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    intro Z
    rfl
  have hpt : ∀ Z : ℝ, Z ^ a * Hq (a + 1) β Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = cL (b + 1) * (Z ^ (a + b + 1) * Hq (a + 1) β Z * Ht (b + 1) α Z) := by
    intro Z
    rw [hc Z]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => hpt Z), integral_const_mul,
    integral_QT a b (a + b + 1) (by omega) hα0 hα1 hβ0 hβ1]

/-- **The per-word integral, `b = 0`.** -/
theorem perword_b0 (a b : ℕ) (hb : b = 0) (ha : 1 ≤ a) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = (α - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z)
        + cL (b + 1) * (1 / 2 * PiT (a + 1) (b + 1) β α (a + b + 1)
          - kap (a + 1) β * ∫ Z in Ioi (0 : ℝ), Z ^ (a + b + 1) * Hq (b + 1) α Z) := by
  subst hb
  have hpt : ∀ Z : ℝ, Z ^ a * Hq (a + 1) β Z * (corrT 0 α Z⁻¹ + cL (0 + 1) * Z ^ (0 + 1) * Ht (0 + 1) α Z)
      = (α - 1 / 2) * (Z ^ a * Hq (a + 1) β Z) + cL (0 + 1) * (Z ^ (a + 0 + 1) * Hq (a + 1) β Z * Ht (0 + 1) α Z) := by
    intro Z
    show Z ^ a * Hq (a + 1) β Z * ((α - 1 / 2) + cL (0 + 1) * Z ^ (0 + 1) * Ht (0 + 1) α Z) = _
    ring
  have i1 := integrableOn_powHq a a ha hβ0 hβ1
  have i2 := integrableOn_QT a 0 (a + 0 + 1) (by omega) hα0 hα1 hβ0 hβ1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => hpt Z),
    integral_add (Integrable.const_mul i1 (α - 1 / 2)) (Integrable.const_mul i2 (cL (0 + 1))),
    integral_const_mul, integral_const_mul, integral_QT a 0 (a + 0 + 1) (by omega) hα0 hα1 hβ0 hβ1]

/-- **The per-word integral, `b = 1`.** -/
theorem perword_b1 (a b : ℕ) (hb : b = 1) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = -(1 / (2 * π)) * (∫ Z in Ioi (0 : ℝ), Z ^ (a + 1) * Hq (a + 1) β Z)
        + cL (b + 1) * (1 / 2 * PiT (a + 1) (b + 1) β α (a + b + 1)
          - kap (a + 1) β * ∫ Z in Ioi (0 : ℝ), Z ^ (a + b + 1) * Hq (b + 1) α Z) := by
  subst hb
  have hpt : ∀ Z : ℝ, Z ^ a * Hq (a + 1) β Z * (corrT 1 α Z⁻¹ + cL (1 + 1) * Z ^ (1 + 1) * Ht (1 + 1) α Z)
      = -(1 / (2 * π)) * (Z ^ (a + 1) * Hq (a + 1) β Z)
        + cL (1 + 1) * (Z ^ (a + 1 + 1) * Hq (a + 1) β Z * Ht (1 + 1) α Z) := by
    intro Z
    show Z ^ a * Hq (a + 1) β Z * (-(2 * π * Z⁻¹)⁻¹ + cL (1 + 1) * Z ^ (1 + 1) * Ht (1 + 1) α Z) = _
    rw [mul_inv, inv_inv]
    ring
  have i1 := integrableOn_powHq a (a + 1) (by omega) hβ0 hβ1
  have i2 := integrableOn_QT a 1 (a + 1 + 1) (by omega) hα0 hα1 hβ0 hβ1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => hpt Z),
    integral_add (Integrable.const_mul i1 (-(1 / (2 * π)))) (Integrable.const_mul i2 (cL (1 + 1))),
    integral_const_mul, integral_const_mul, integral_QT a 1 (a + 1 + 1) (by omega) hα0 hα1 hβ0 hβ1]

end Tower.C6
