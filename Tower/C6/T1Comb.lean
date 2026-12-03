import Mathlib
import Tower.C6.LemmaI2c

/-!
# Wave C6-L71: (I3), `T1` on the `u`-side

Step 11, part 8 of the Gram rung (Lemma R′).  The Tonelli interchange of wave L66 is redone for the
combined terms `t1Phi(α) + s t1Phi(1 - α)`, so that the `y`-integral of `R_f S2` passes to the `u`-side
without integrability of the two towers separately.  For the letters,
`∫₀^∞ (L_k(α) - c_f y^{-k})(rp L_l(β) + c_g y) dy = (ε_k/π) ∫₀^∞ H_{k-1}(β, 1/u) u^{-k} GTw_{l-2}(α, u) du`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem abs_add_mul_le (A B s : ℝ) : ‖A + s * B‖ ≤ |A| + |s| * |B| := by
  rw [Real.norm_eq_abs]
  calc |A + s * B| ≤ |A| + |s * B| := abs_add_le A (s * B)
    _ = |A| + |s| * |B| := by rw [abs_mul]

theorem abs_add_mul_le' (A B s : ℝ) : ‖A + s * B‖ ≤ |A| - -|s| * |B| := by
  rw [neg_mul, sub_neg_eq_add]
  exact abs_add_mul_le A B s

/-- **The combined Tonelli identity.** -/
theorem tonelli_T1_comb (a b : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β s : ℝ) :
    ∫ y in Ioi (0 : ℝ), (hT (a + 2) α y⁻¹ / y ^ (a + 2) * SBs a b β y
        + s * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2) * SBs a b β y))
      = ∫ u in Ioi (0 : ℝ), (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 α u
        + s * (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 (1 - α) u)) := by
  have hβ0 : 0 < 1 - α := by linarith
  have hβ1 : 1 - α ≤ 1 := by linarith
  have hα1' : α ≤ 1 := hα1.le
  have iP1 := integrableOn_t1Phi a b hα0 β
  have iP2 := integrableOn_t1Phi a b hβ0 β
  have iQ1 := integrableOn_t1Psi a b hα0 β
  have iQ2 := integrableOn_t1Psi a b hβ0 β
  have hint : ∀ p, Integrable (fun y => t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y)
      (volume.restrict (Ioi 0)) := by
    intro p
    have h := Integrable.add (ε' := ℝ) (iP1 p) (Integrable.const_mul (iP2 p) s)
    exact h
  have hint' : ∀ p, Integrable (fun u => t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u)
      (volume.restrict (Ioi 0)) := by
    intro p
    have h := Integrable.add (ε' := ℝ) (iQ1 p) (Integrable.const_mul (iQ2 p) s)
    exact h
  have hS1 := summable_integral_abs_t1Phi a b hα0 hα1' β
  have hS2 := summable_integral_abs_t1Phi a b hβ0 hβ1 β
  have hle : ∀ p, ∫ y in Ioi (0 : ℝ), ‖t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y‖
      ≤ (∫ y in Ioi (0 : ℝ), |t1Phi a b α β p y|) + |s| * ∫ y in Ioi (0 : ℝ), |t1Phi a b (1 - α) β p y| := by
    intro p
    have hA1 := Integrable.abs (β := ℝ) (iP1 p)
    have hA2 := Integrable.abs (β := ℝ) (iP2 p)
    have hA2' := Integrable.const_mul hA2 (-|s|)
    have hB := Integrable.sub hA1 hA2'
    have hN := (hint p).norm
    have hmono : ∫ y in Ioi (0 : ℝ), ‖t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y‖
        ≤ ∫ y in Ioi (0 : ℝ), (|t1Phi a b α β p y| - -|s| * |t1Phi a b (1 - α) β p y|) :=
      integral_mono hN hB (fun y => abs_add_mul_le' (t1Phi a b α β p y) (t1Phi a b (1 - α) β p y) s)
    rw [integral_sub hA1 hA2', integral_const_mul] at hmono
    linarith
  have hle' : ∀ p, ∫ u in Ioi (0 : ℝ), ‖t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u‖
      ≤ (∫ u in Ioi (0 : ℝ), |t1Psi a b α β p u|) + |s| * ∫ u in Ioi (0 : ℝ), |t1Psi a b (1 - α) β p u| := by
    intro p
    have hA1 := Integrable.abs (β := ℝ) (iQ1 p)
    have hA2 := Integrable.abs (β := ℝ) (iQ2 p)
    have hA2' := Integrable.const_mul hA2 (-|s|)
    have hB := Integrable.sub hA1 hA2'
    have hN := (hint' p).norm
    have hmono : ∫ u in Ioi (0 : ℝ), ‖t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u‖
        ≤ ∫ u in Ioi (0 : ℝ), (|t1Psi a b α β p u| - -|s| * |t1Psi a b (1 - α) β p u|) :=
      integral_mono hN hB (fun u => abs_add_mul_le' (t1Psi a b α β p u) (t1Psi a b (1 - α) β p u) s)
    rw [integral_sub hA1 hA2', integral_const_mul] at hmono
    linarith
  have hSn : Summable (fun p => ∫ y in Ioi (0 : ℝ), ‖t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y‖) :=
    Summable.of_nonneg_of_le (fun p => integral_nonneg (fun y => norm_nonneg _)) hle (hS1.add (hS2.mul_left |s|))
  have hSn' : Summable (fun p => ∫ u in Ioi (0 : ℝ), ‖t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun u => norm_nonneg _)) hle' ?_
    refine (hS1.add (hS2.mul_left |s|)).congr (fun p => ?_)
    rw [integral_abs_t1Phi_eq a b hα0 β p, integral_abs_t1Phi_eq a b hβ0 β p]
  have h1 := integral_tsum_of_summable_integral_norm hint hSn
  have h2 := integral_tsum_of_summable_integral_norm hint' hSn'
  have hterm : ∀ p, ∫ y in Ioi (0 : ℝ), t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y
      = ∫ u in Ioi (0 : ℝ), t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u := by
    intro p
    rw [integral_add (iP1 p) (Integrable.const_mul (iP2 p) s), integral_add (iQ1 p) (Integrable.const_mul (iQ2 p) s),
      integral_const_mul, integral_const_mul, integral_t1Phi_eq a b hα0 β p, integral_t1Phi_eq a b hβ0 β p]
  calc ∫ y in Ioi (0 : ℝ), (hT (a + 2) α y⁻¹ / y ^ (a + 2) * SBs a b β y
        + s * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2) * SBs a b β y))
      = ∫ y in Ioi (0 : ℝ), ∑' p, (t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y) :=
        setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
          (((hasSum_t1Phi a b hα0 hα1' β hy).add ((hasSum_t1Phi a b hβ0 hβ1 β hy).mul_left s)).tsum_eq).symm)
    _ = ∑' p, ∫ y in Ioi (0 : ℝ), (t1Phi a b α β p y + s * t1Phi a b (1 - α) β p y) := h1.symm
    _ = ∑' p, ∫ u in Ioi (0 : ℝ), (t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u) := tsum_congr hterm
    _ = ∫ u in Ioi (0 : ℝ), ∑' p, (t1Psi a b α β p u + s * t1Psi a b (1 - α) β p u) := h2
    _ = ∫ u in Ioi (0 : ℝ), (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 α u
        + s * (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 (1 - α) u)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun u hu =>
          ((hasSum_t1Psi a b hα0 hα1' β hu).add ((hasSum_t1Psi a b hβ0 hβ1 β hu).mul_left s)).tsum_eq)

/-- `T1` on the `u`-side, from the σ-form of `R_f` and the series form of `S2`. -/
theorem T1_eq_u {f g : ℝ → ℝ} (a b : ℕ) {α β cf cg ε s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : ∀ y, 0 < y → f y - cf * y⁻¹ ^ (a + 2)
      = -(ε * (hT (a + 2) α y⁻¹ / y ^ (a + 2) + s * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2)))))
    (hS : ∀ y, 0 < y → rp g y + cg * y = -(1 / π) * SBs a b β y) :
    ∫ y in Ioi (0 : ℝ), (f y - cf * y⁻¹ ^ (a + 2)) * (rp g y + cg * y)
      = ε / π * ∫ u in Ioi (0 : ℝ), (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 α u
        + s * (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 (1 - α) u)) := by
  rw [← tonelli_T1_comb a b hα0 hα1 β s, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have e : (f y - cf * y⁻¹ ^ (a + 2)) * (rp g y + cg * y)
      = ε / π * (hT (a + 2) α y⁻¹ / y ^ (a + 2) * SBs a b β y
        + s * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2) * SBs a b β y)) := by
    rw [hR y hy, hS y hy]
    ring
  exact e

theorem GTw_comb (a b : ℕ) (α β u : ℝ) :
    Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 α u
        + (-1) ^ (b + 1) * (Hq (a + 1) β u⁻¹ / u ^ (a + 2) * twr b 0 (1 - α) u)
      = Hq (a + 1) β u⁻¹ / u ^ (a + 2) * GTw b α u := by
  unfold GTw
  ring

/-- **`T1` for an odd first letter and an even second letter.** -/
theorem T1_lO_lE (a b : ℕ) (ha : Odd a) (hb : Even b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    ∫ y in Ioi (0 : ℝ), (lO (a + 2) α y - (-1) ^ ((a + 2 - 1) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
        * y⁻¹ ^ (a + 2)) * (rp (lE (b + 2) β) y + (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) * y)
      = (-1) ^ ((a + 2 - 1) / 2) / π * ∫ u in Ioi (0 : ℝ), Hq (a + 1) β u⁻¹ / u ^ (a + 2) * GTw b α u := by
  have ho : Odd (a + 2) := by
    obtain ⟨j, rfl⟩ := ha
    exact ⟨j + 1, by ring⟩
  have ha1 : 1 ≤ a := by
    obtain ⟨j, rfl⟩ := ha
    omega
  have hs : ((-1 : ℝ)) ^ (b + 1) = -1 := by rw [pow_succ, hb.neg_one_pow, one_mul]
  have hR : ∀ y, 0 < y → lO (a + 2) α y - (-1) ^ ((a + 2 - 1) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
        * y⁻¹ ^ (a + 2)
      = -((-1) ^ ((a + 2 - 1) / 2) * (hT (a + 2) α y⁻¹ / y ^ (a + 2)
        + (-1) ^ (b + 1) * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2)))) := by
    intro y hy
    rw [RF_lO (by omega) ho hα0 hα1 hy, hs]
    ring
  have hS : ∀ y, 0 < y → rp (lE (b + 2) β) y + (bernoulli (b + 2) : ℝ) / ((b + 2 : ℕ) : ℝ) * y
      = -(1 / π) * SBs a b β y := by
    intro y hy
    rw [rp_lE_SBs ha β hy]
    ring
  rw [T1_eq_u a b hα0 hα1 hR hS]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => GTw_comb a b α β u)

/-- **`T1` for an even first letter and an odd second letter.** -/
theorem T1_lE_lO (a b : ℕ) (ha : Even a) (hb : Odd b) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    ∫ y in Ioi (0 : ℝ), (lE (a + 2) α y - (-1) ^ ((a + 2) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
        * y⁻¹ ^ (a + 2)) * (rp (lO (b + 2) β) y + 0 * y)
      = (-1) ^ ((a + 2) / 2) / π * ∫ u in Ioi (0 : ℝ), Hq (a + 1) β u⁻¹ / u ^ (a + 2) * GTw b α u := by
  have he : Even (a + 2) := by
    obtain ⟨j, rfl⟩ := ha
    exact ⟨j + 1, by ring⟩
  have hs : ((-1 : ℝ)) ^ (b + 1) = 1 := by rw [pow_succ, hb.neg_one_pow]; norm_num
  have hR : ∀ y, 0 < y → lE (a + 2) α y - (-1) ^ ((a + 2) / 2) * (bernoulliFun (a + 2) α / ((a + 2 : ℕ) : ℝ))
        * y⁻¹ ^ (a + 2)
      = -((-1) ^ ((a + 2) / 2) * (hT (a + 2) α y⁻¹ / y ^ (a + 2)
        + (-1) ^ (b + 1) * (hT (a + 2) (1 - α) y⁻¹ / y ^ (a + 2)))) := by
    intro y hy
    rw [RF_lE (by omega) he hα0 hα1 hy, hs]
    ring
  have hS : ∀ y, 0 < y → rp (lO (b + 2) β) y + 0 * y = -(1 / π) * SBs a b β y := by
    intro y hy
    rw [rp_lO_SBs ha β hy]
    ring
  rw [T1_eq_u a b hα0 hα1 hR hS]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun u _ => GTw_comb a b α β u)

end Tower.C6
