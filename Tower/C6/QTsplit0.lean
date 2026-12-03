import Mathlib
import Tower.C6.QTsplit

/-!
# Wave C6-L74: the split at a level-1 second letter (`β = 0`)

Step 12, part 2.  For the words with the second letter at `0` (`K = a + 1` even, `b ≥ 2`), the per-word integral
is `c_{b+1} [(1/2) Π̃₀(K; L, α; n) - κ⁰_K ∫ Z^n H_L(α, Z) dZ]` with the level-1 completion `κ⁰_K = -B_K/K`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem mnS_swap (a b : ℕ) (y : ℝ) : mnS a b y = mnS b a y := by
  unfold mnS
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr (fun p => ?_)
  have he : ew y ((Equiv.prodComm ℕ ℕ) p) = ew y p := by
    unfold ew
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    congr 1
    ring
  rw [he]
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-- The level-1 constant `κ⁰_K = -B_K/K`. -/
noncomputable def kap0 (K : ℕ) : ℝ := -(bernoulli K : ℝ) / K

/-- The completed level-1 letter `H̃⁰_K(Z) = 2 H_K(0, Z) + κ⁰_K`. -/
noncomputable def Ht0 (K : ℕ) (Z : ℝ) : ℝ := 2 * Hq K 0 Z + kap0 K

noncomputable def PiF0 (A B : ℕ) (y : ℝ) (n : ℕ) (Z : ℝ) : ℝ :=
  Z ^ n * (Ht0 A Z * Ht B y Z - kap0 A * kap B y)

/-- The completed product with a level-1 first factor. -/
noncomputable def PiT0 (A B : ℕ) (y : ℝ) (n : ℕ) : ℝ := ∫ Z in Ioi (0 : ℝ), PiF0 A B y n Z

theorem prod0_alg {Z P F W C : ℝ} (hZ : Z ≠ 0) (hP : P ≠ 0) (i r : ℕ) :
    Z ^ (i + 3 + r) * (F / (P * Z) ^ (i + 2) * W) * (C / Z) = F / P ^ (i + 2) * W * C * Z ^ r := by
  have e1 : Z ^ (i + 3 + r) = Z ^ (i + 2) * Z * Z ^ r := by ring
  rw [e1, mul_pow]
  have hu : Z ^ (i + 2) ≠ 0 := pow_ne_zero _ hZ
  have hp : P ^ (i + 2) ≠ 0 := pow_ne_zero _ hP
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- The constant of the majorant of the level-1 product. -/
noncomputable def P0 (i j : ℕ) (x0 : ℝ) : ℝ :=
  ((i + 2).factorial : ℝ) / (2 * π) ^ (i + 2) * W2 (i + 2) * CH j x0 + mnS i 0 (1 / 2) * (EH j + CK j x0)

theorem abs_prod0_le (i j n : ℕ) (hn : i + 3 ≤ n) {x0 x : ℝ} (hx0 : 0 < x0) (hxl : x0 ≤ x) (hxu : x ≤ 1 - x0)
    {Z : ℝ} (hZ : 0 < Z) :
    |Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z|
      ≤ P0 i j x0 * (Z ^ n * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 3 + r := ⟨n - (i + 3), by omega⟩
  have hCH := CH_nonneg j hx0
  have hCK := CK_nonneg j x0
  have hEH := EH_nonneg j
  have hmn := mnS_nonneg i 0 (1 / 2)
  have hW := W2_nonneg (i + 2)
  have hA : 0 ≤ ((i + 2).factorial : ℝ) / (2 * π) ^ (i + 2) * W2 (i + 2) := by positivity
  have hP0 : 0 ≤ P0 i j x0 := by
    unfold P0
    have h1 := mul_nonneg hA hCH
    have h2 := mul_nonneg hmn (add_nonneg hEH hCK)
    linarith
  have hZn : 0 ≤ Z ^ (i + 3 + r) := pow_nonneg hZ.le _
  have he : 0 < Real.exp (-(π * Z)) := Real.exp_pos _
  have hep : 0 ≤ Real.exp π * Real.exp (-(π * Z)) := by positivity
  have hZe : 0 ≤ Z ^ (i + 3 + r) * Real.exp (-(π * Z)) := mul_nonneg hZn he.le
  have hH := abs_Hq_le (i + 1) 0 hZ
  rw [Nat.add_sub_cancel] at hH
  rw [abs_mul, abs_mul, abs_of_nonneg hZn]
  rcases le_total Z 1 with h1 | h1
  · have hpoly := mnS_zero_le_poly i hZ
    rw [← mnS_swap] at hpoly
    have hHt := abs_Ht_le_small j hx0 hxl hxu hZ h1
    have hZr : Z ^ r ≤ 1 := pow_le_one₀ hZ.le h1
    have hE : 1 ≤ Real.exp π * Real.exp (-(π * Z)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    have hHnn : 0 ≤ |Hq (i + 1) 0 Z| := abs_nonneg _
    have hb1 : |Hq (i + 1) 0 Z| ≤ ((i + 2).factorial : ℝ) / (2 * π * Z) ^ (i + 2) * W2 (i + 2) := hH.trans hpoly
    have hb1' : 0 ≤ ((i + 2).factorial : ℝ) / (2 * π * Z) ^ (i + 2) * W2 (i + 2) := hHnn.trans hb1
    have hP : (2 * π : ℝ) ≠ 0 := by positivity
    calc Z ^ (i + 3 + r) * |Hq (i + 1) 0 Z| * |Ht (j + 1) x Z|
        ≤ Z ^ (i + 3 + r) * (((i + 2).factorial : ℝ) / (2 * π * Z) ^ (i + 2) * W2 (i + 2)) * (CH j x0 / Z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 hZn) hHt (abs_nonneg _) (mul_nonneg hZn hb1')
      _ = ((i + 2).factorial : ℝ) / (2 * π) ^ (i + 2) * W2 (i + 2) * CH j x0 * Z ^ r :=
          prod0_alg hZ.ne' hP i r
      _ ≤ ((i + 2).factorial : ℝ) / (2 * π) ^ (i + 2) * W2 (i + 2) * CH j x0 :=
          mul_le_of_le_one_right (mul_nonneg hA hCH) hZr
      _ ≤ P0 i j x0 := by
          unfold P0
          have h2 := mul_nonneg hmn (add_nonneg hEH hCK)
          linarith
      _ ≤ P0 i j x0 * (Real.exp π * Real.exp (-(π * Z))) := le_mul_of_one_le_right hP0 hE
      _ ≤ P0 i j x0 * (Z ^ (i + 3 + r) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0
  · have hl := abs_Hq_large (i + 1) 0 h1
    rw [Nat.add_sub_cancel] at hl
    have hd := abs_Ht_sub_kap_le j x h1
    have hk := abs_kap_le j hx0 hxl hxu
    have he1 : Real.exp (-(π * Z)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hHt : |Ht (j + 1) x Z| ≤ EH j + CK j x0 := by
      have h3 : |Ht (j + 1) x Z| ≤ |Ht (j + 1) x Z - kap (j + 1) x| + |kap (j + 1) x| := by
        have := abs_add_le (Ht (j + 1) x Z - kap (j + 1) x) (kap (j + 1) x)
        rwa [sub_add_cancel] at this
      have h4 : EH j * Real.exp (-(π * Z)) ≤ EH j := mul_le_of_le_one_right hEH he1
      linarith
    calc Z ^ (i + 3 + r) * |Hq (i + 1) 0 Z| * |Ht (j + 1) x Z|
        ≤ Z ^ (i + 3 + r) * (mnS i 0 (1 / 2) * Real.exp (-(π * Z))) * (EH j + CK j x0) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl hZn) hHt (abs_nonneg _)
            (mul_nonneg hZn (mul_nonneg hmn he.le))
      _ = mnS i 0 (1 / 2) * (EH j + CK j x0) * (Z ^ (i + 3 + r) * Real.exp (-(π * Z))) := by ring
      _ ≤ P0 i j x0 * (Z ^ (i + 3 + r) * Real.exp (-(π * Z))) := by
          refine mul_le_mul_of_nonneg_right ?_ hZe
          unfold P0
          have h2 := mul_nonneg hA hCH
          linarith
      _ ≤ P0 i j x0 * (Z ^ (i + 3 + r) * Real.exp (-(π * Z)) + Real.exp π * Real.exp (-(π * Z))) :=
          mul_le_mul_of_nonneg_left (by linarith) hP0

theorem integrableOn_QT0 (i j n : ℕ) (hn : i + 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun Z => Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z) (Ioi 0) := by
  obtain ⟨x0, hp, h1, h2⟩ : ∃ x0 : ℝ, 0 < x0 ∧ x0 ≤ x ∧ x0 ≤ 1 - x :=
    ⟨min x (1 - x), lt_min hx0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hHt : ContinuousOn (fun Z => 2 * Hq (j + 1) x Z + kap (j + 1) x) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_Hq (j + 1) x)).add continuousOn_const
  have hc : ContinuousOn (fun Z => Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z) (Ioi 0) :=
    ((continuous_pow n).continuousOn.mul (continuousOn_Hq (i + 1) 0)).mul hHt
  refine (integrableOn_PiB (P0 i j x0) n).mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun Z hZ => ?_))
  rw [Real.norm_eq_abs]
  exact abs_prod0_le i j n hn hp h1 (by linarith) hZ

/-- `Z^n H_K(0) H̃_L(α) = (1/2) PiF0 - κ⁰_K Z^n H_L(α)`. -/
theorem qt0_pt (K L n : ℕ) (α Z : ℝ) :
    Z ^ n * Hq K 0 Z * Ht L α Z = 1 / 2 * PiF0 K L α n Z - kap0 K * (Z ^ n * Hq L α Z) := by
  unfold PiF0 Ht0 Ht
  ring

theorem integrableOn_PiF0 (i j n : ℕ) (hn : i + 3 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (PiF0 (i + 1) (j + 1) x n) (Ioi 0) := by
  have h1 := integrableOn_QT0 i j n hn hx0 hx1
  have h2 := integrableOn_powHq j n (by omega) hx0 hx1
  have h3 := Integrable.sub (Integrable.const_mul h1 2) (Integrable.const_mul h2 (-(2 * kap0 (i + 1))))
  refine IntegrableOn.congr_fun h3 (fun Z _ => ?_) measurableSet_Ioi
  have e := qt0_pt (i + 1) (j + 1) n x Z
  show 2 * (Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) x Z) - -(2 * kap0 (i + 1)) * (Z ^ n * Hq (j + 1) x Z)
    = PiF0 (i + 1) (j + 1) x n Z
  rw [e]
  ring

/-- `∫ Z^n H_K(0) H̃_L(α) = (1/2) Π̃₀ - κ⁰_K ∫ Z^n H_L(α)`. -/
theorem integral_QT0 (i j n : ℕ) (hn : i + 3 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (i + 1) 0 Z * Ht (j + 1) α Z
      = 1 / 2 * PiT0 (i + 1) (j + 1) α n - kap0 (i + 1) * ∫ Z in Ioi (0 : ℝ), Z ^ n * Hq (j + 1) α Z := by
  have h1 := integrableOn_PiF0 i j n hn hα0 hα1
  have h2 := integrableOn_powHq j n (by omega) hα0 hα1
  have hc := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => qt0_pt (i + 1) (j + 1) n α Z)
  rw [hc, integral_sub (Integrable.const_mul h1 (1 / 2)) (Integrable.const_mul h2 (kap0 (i + 1))),
    integral_const_mul, integral_const_mul]
  rfl

/-- **The per-word integral at a level-1 second letter** (`b ≥ 2`). -/
theorem perword0_bge2 (a b : ℕ) (hb : 2 ≤ b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) 0 Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = cL (b + 1) * (1 / 2 * PiT0 (a + 1) (b + 1) α (a + b + 1)
        - kap0 (a + 1) * ∫ Z in Ioi (0 : ℝ), Z ^ (a + b + 1) * Hq (b + 1) α Z) := by
  have hc : ∀ Z : ℝ, corrT b α Z⁻¹ = 0 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    intro Z
    rfl
  have hpt : ∀ Z : ℝ, Z ^ a * Hq (a + 1) 0 Z * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z)
      = cL (b + 1) * (Z ^ (a + b + 1) * Hq (a + 1) 0 Z * Ht (b + 1) α Z) := by
    intro Z
    rw [hc Z]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Z (_ : Z ∈ Ioi (0 : ℝ)) => hpt Z), integral_const_mul,
    integral_QT0 a b (a + b + 1) (by omega) hα0 hα1]

end Tower.C6
