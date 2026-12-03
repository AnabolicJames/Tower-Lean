import Mathlib
import Tower.C6.T1Comb

/-!
# Wave C6-L72: `Z = 1/u`, Lemma 60′ inside, and the per-word Lemma R′

Step 11, part 9 of the Gram rung.  The `u`-integral of wave L71 becomes, after `Z = 1/u` and Lemma 60′,
`∫₀^∞ Z^a H_{a+1}(β, Z) (corrT_b(α, 1/Z) + c_{b+1} Z^{b+1} H̃_{b+1}(α, Z)) dZ`, and (I1), (I2), (I3) assemble to the
per-word Lemma R′ for the letters with `k + l` odd.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- `∫₀^∞ u^{-2} g(1/u) du = ∫₀^∞ g`. -/
theorem integral_inv_Ioi (g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), (u ^ 2)⁻¹ * g u⁻¹ = ∫ Z in Ioi (0 : ℝ), g Z := by
  have h := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  show (u ^ 2)⁻¹ * g u⁻¹ = (|(-1 : ℝ)| * u ^ ((-1 : ℝ) - 1)) • g (u ^ (-1 : ℝ))
  rw [Real.rpow_neg_one, smul_eq_mul, abs_neg, abs_one, one_mul,
    show ((-1 : ℝ) - 1) = -2 by norm_num, Real.rpow_neg hu0.le, Real.rpow_two]

theorem inv_pow_add_two (u : ℝ) (a : ℕ) : (u ^ (a + 2))⁻¹ = (u ^ 2)⁻¹ * u⁻¹ ^ a := by
  rw [pow_add, mul_inv, inv_pow, mul_comm]

/-- **The `u`-integral on the `Z`-side.** -/
theorem U_eq_Z (a b : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    ∫ u in Ioi (0 : ℝ), Hq (a + 1) β u⁻¹ / u ^ (a + 2) * GTw b α u
      = ∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z
          * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z) := by
  rw [← integral_inv_Ioi (fun Z => Z ^ a * Hq (a + 1) β Z
    * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z))]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : (0 : ℝ) < u := hu
  have hT := tower_eq_Hq b u hu0 α hα0 hα1
  have hG : GTw b α u = corrT b α u + cL (b + 1) * u⁻¹ ^ (b + 1) * Ht (b + 1) α u⁻¹ := by
    unfold Ht
    linear_combination hT
  show Hq (a + 1) β u⁻¹ / u ^ (a + 2) * GTw b α u
    = (u ^ 2)⁻¹ * (u⁻¹ ^ a * Hq (a + 1) β u⁻¹
      * (corrT b α u⁻¹⁻¹ + cL (b + 1) * u⁻¹ ^ (b + 1) * Ht (b + 1) α u⁻¹))
  rw [inv_inv, div_eq_mul_inv, inv_pow_add_two, hG]
  ring

/-- **Lemma R′, odd first letter, even second letter.** -/
theorem lemmaR_lO_lE (a b : ℕ) (ha : Odd a) (hb : Even b) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {cg0 : ℝ}
    (hg : IsPP (lE (b + 2) β) (Polynomial.C cg0 * Polynomial.X ^ (b + 2))
      (Polynomial.C ((bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ)))) :
    RI2 (lO (a + 2) α) (lE (b + 2) β)
      = (-1) ^ ((a + 2 - 1) / 2) / π * (∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z
          * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z))
        - (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) * Mstar (lO (a + 2) α) 2
        + (-1) ^ ((a + 2 - 1) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
          * (Mstar (lE (b + 2) β) (2 - (a + 2 : ℕ)) / (1 - ((a + 2 : ℕ) : ℝ))) := by
  have ho : Odd (a + 2) := by
    obtain ⟨j, rfl⟩ := ha
    exact ⟨j + 1, by ring⟩
  have ha1 : 1 ≤ a := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hf := isPP_lO (k := a + 2) (by omega) ho hα0 hα1
  have hA0 : (Polynomial.C cg0 * Polynomial.X ^ (b + 2)).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have hA1 : (Polynomial.C cg0 * Polynomial.X ^ (b + 2)).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have h1 := RI2_eq_T1 (by omega : 2 ≤ a + 2) hf hg hA0 hA1
  have h2 := Mstar_rp_eq hg hA0 hA1 (by omega : 2 ≤ a + 2)
  have h3 := T1_lO_lE a b ha hb hα0 hα1 β
  have h4 := U_eq_Z a b hα0 hα1 β
  have hk2 : ¬ (a + 2 = 2) := by omega
  rw [h1, h3, h4, h2, if_neg hk2, add_zero]

/-- **Lemma R′, even first letter, odd second letter.** -/
theorem lemmaR_lE_lO (a b : ℕ) (ha : Even a) (hb : Odd b) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    RI2 (lE (a + 2) α) (lO (b + 2) β)
      = (-1) ^ ((a + 2) / 2) / π * (∫ Z in Ioi (0 : ℝ), Z ^ a * Hq (a + 1) β Z
          * (corrT b α Z⁻¹ + cL (b + 1) * Z ^ (b + 1) * Ht (b + 1) α Z))
        - 0 * Mstar (lE (a + 2) α) 2
        + (-1) ^ ((a + 2) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
          * (Mstar (lO (b + 2) β) (2 - (a + 2 : ℕ)) / (1 - ((a + 2 : ℕ) : ℝ))) := by
  have he : Even (a + 2) := by
    obtain ⟨j, rfl⟩ := ha
    exact ⟨j + 1, by ring⟩
  have hob : Odd (b + 2) := by
    obtain ⟨j, rfl⟩ := hb
    exact ⟨j + 1, by ring⟩
  have hb1 : 1 ≤ b := by
    obtain ⟨j, rfl⟩ := hb
    omega
  have hf := isPP_lE (k := a + 2) (by omega) he hα0 hα1
  have hg := isPP_lO (k := b + 2) (by omega) hob hβ0 hβ1
  have hA0 : (Polynomial.C ((-1) ^ ((b + 2 - 1) / 2) * (bernoulliFun (b + 2) β / ((b + 2 : ℕ) : ℝ)))
      * Polynomial.X ^ (b + 2)).coeff 0 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have hA1 : (Polynomial.C ((-1) ^ ((b + 2 - 1) / 2) * (bernoulliFun (b + 2) β / ((b + 2 : ℕ) : ℝ)))
      * Polynomial.X ^ (b + 2)).coeff 1 = 0 := by
    rw [Polynomial.coeff_C_mul_X_pow]
    exact if_neg (by omega)
  have h1 := RI2_eq_T1 (by omega : 2 ≤ a + 2) hf hg hA0 hA1
  have h2 := Mstar_rp_eq hg hA0 hA1 (by omega : 2 ≤ a + 2)
  have h3 := T1_lE_lO a b ha hb hα0 hα1 β
  have h4 := U_eq_Z a b hα0 hα1 β
  rw [h1, h3, h4, h2, ite_self, add_zero]

end Tower.C6
