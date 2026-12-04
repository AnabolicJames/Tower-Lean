import Mathlib
import Tower.C6.Word2Mstar

/-!
# Wave C6-L120: word 2, part 4 — the `Z`-frame

The fL side of the anchor, word 2 (design v3, A3/A4).  At the soft point `x = 1 - ε` and `y = 1/Z`:

* **`lO3_inv`**: `lO₃(1-ε)(1/Z) = a₃Z³ - Z³(ε²S(εZ) + H₃(ε,Z))`, `H_k(ε,Z) = hTp_k(ε,Z) - hT_k(1-ε,Z)`;
* **`lO5_inv`**: `lO₅(1-ε)(1/Z) = a₅Z⁵ + Z⁵(ε⁴S(εZ) + H₅(ε,Z))`;
* **`rp_lO5_inv`**: `rp(lO₅)(1/Z) = c₅ + a₅Z⁴/4 - ∫_Z^∞ u³(ε⁴S(εu) + H₅(ε,u)) du` (`Z ≥ 1`, `∫₀^c g = ∫_{1/c}^∞ g(1/u)/u²`);
* **`IY_split`**: `∫_Z^∞ u³(ε⁴S(εu) + H₅) = F̃₃(εZ) + K_Y(ε,Z)` (the Bose tail after `v = εu`);
* **`w2_integrand`**: the `Z`-integrand of `Mstar_w2` is
  `-a₃Z²(F̃₃(εZ) + K_Y) - Z²(ε²S(εZ) + H₃)(c₅ + a₅Z⁴/4 - F̃₃(εZ) - K_Y)`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`∫₀^c g = ∫_{1/c}^∞ g(1/u) u⁻² du`**. -/
theorem integral_Ioc_inv_gen (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioc (0 : ℝ) c, g y = ∫ u in Ioi c⁻¹, g u⁻¹ * (u ^ 2)⁻¹ := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hderiv : ∀ u ∈ Ioi c⁻¹, HasDerivWithinAt (fun u : ℝ => u⁻¹) (-(u ^ 2)⁻¹) (Ioi c⁻¹) u :=
    fun u hu => (hasDerivAt_inv (ne_of_gt (lt_trans hci hu))).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => u⁻¹) (Ioi c⁻¹) := fun u _ v _ h => inv_injective h
  have hcv := integral_image_eq_integral_abs_deriv_smul (f' := fun u : ℝ => -(u ^ 2)⁻¹) measurableSet_Ioi
    hderiv hinj g
  have himg : (fun u : ℝ => u⁻¹) '' Ioi c⁻¹ = Ioo 0 c := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : c⁻¹ < u := hu
      have hu0 : 0 < u := lt_trans hci hu'
      exact ⟨inv_pos.mpr hu0, (inv_lt_comm₀ hu0 hc).mpr hu'⟩
    · intro hv
      refine ⟨v⁻¹, ?_, inv_inv v⟩
      show c⁻¹ < v⁻¹
      exact (inv_lt_inv₀ hc hv.1).mpr hv.2
  rw [himg] at hcv
  simp only [smul_eq_mul] at hcv
  rw [integral_Ioc_eq_integral_Ioo, hcv]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
  have hu0 : 0 < u := lt_trans hci hu
  show |-(u ^ 2)⁻¹| * g u⁻¹ = g u⁻¹ * (u ^ 2)⁻¹
  rw [abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hu0 2)), mul_comm]

/-- **`lO₃(1-ε)(1/Z) = a₃Z³ - Z³(ε²S(εZ) + H₃)`**. -/
theorem lO3_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    lO 3 (1 - ε) Z⁻¹ = a3w (1 - ε) * Z ^ 3 - Z ^ 3 * (ε ^ 2 * Sb (ε * Z) + (hTp 3 ε Z - hT 3 (1 - ε) Z)) := by
  have h := lO_soft (k := 3) (by norm_num) (by decide) hε0 hε1 (inv_pos.mpr hZ)
  have e1 : (1 : ℝ) / Z⁻¹ = Z := by rw [one_div, inv_inv]
  have e2 : ((-1 : ℝ) ^ ((3 - 1) / 2)) = -1 := by norm_num
  have e3 : ε ^ (3 - 1) = ε ^ 2 := by norm_num
  have e4 : (-1 : ℝ) / Z⁻¹ ^ 3 = -Z ^ 3 := by rw [inv_pow, div_inv_eq_mul, neg_one_mul]
  unfold a3w
  rw [h, e1, e2, e3, e4]
  ring

/-- **`lO₅(1-ε)(1/Z) = a₅Z⁵ + Z⁵(ε⁴S(εZ) + H₅)`**. -/
theorem lO5_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 0 < Z) :
    lO 5 (1 - ε) Z⁻¹ = a5w (1 - ε) * Z ^ 5 + Z ^ 5 * (ε ^ 4 * Sb (ε * Z) + (hTp 5 ε Z - hT 5 (1 - ε) Z)) := by
  have h := lO_soft (k := 5) (by norm_num) (by decide) hε0 hε1 (inv_pos.mpr hZ)
  have e1 : (1 : ℝ) / Z⁻¹ = Z := by rw [one_div, inv_inv]
  have e2 : ((-1 : ℝ) ^ ((5 - 1) / 2)) = 1 := by norm_num
  have e3 : ε ^ (5 - 1) = ε ^ 4 := by norm_num
  have e4 : (1 : ℝ) / Z⁻¹ ^ 5 = Z ^ 5 := by rw [inv_pow, one_div, inv_inv]
  unfold a5w
  rw [h, e1, e2, e3, e4]
  ring

/-- **The Eichler integral of the soft letter in the `Z`-frame.** -/
theorem rp_lO5_inv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {Z : ℝ} (hZ : 1 ≤ Z) :
    rp (lO 5 (1 - ε)) Z⁻¹ = cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4
      - ∫ u in Ioi Z, u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u)) := by
  have hZ0 : 0 < Z := by linarith
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  have h5 : IsPP (lO 5 (1 - ε)) (Polynomial.C (a5w (1 - ε)) * Polynomial.X ^ 5) (Polynomial.C 0) :=
    isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1
  obtain ⟨c0, c1⟩ := coeff_CX_pow_zero_one (a5w (1 - ε)) (k := 5) (by norm_num)
  have hy0 : 0 < Z⁻¹ := inv_pos.mpr hZ0
  have hy1 : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  rw [h5.rp_eq_of_le_one c0 c1 hy0 hy1, intA_CX5, intervalIntegral.integral_of_le hy0.le,
    integral_Ioc_inv_gen _ hy0, inv_inv]
  have hI : ∫ u in Ioi Z, rzero (lO 5 (1 - ε)) (Polynomial.C (a5w (1 - ε)) * Polynomial.X ^ 5) u⁻¹ * (u ^ 2)⁻¹
      = ∫ u in Ioi Z, u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := lt_of_lt_of_le hZ0 (le_of_lt hu)
    have hl := lO5_inv hε0 hε1 hu0
    have hinv : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hu0 2).ne'
    unfold rzero
    rw [inv_inv, hl]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination (u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u))) * hinv
  have hcz : czero (lO 5 (1 - ε)) (Polynomial.C (a5w (1 - ε)) * Polynomial.X ^ 5) (Polynomial.C 0) = cz5 (1 - ε) :=
    rfl
  rw [hI, hcz]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, inv_inv]

/-- The Bose part after `v = εu`: `∫_Z^∞ u³ ε⁴ S(εu) du = F̃₃(εZ)`. -/
theorem integral_Sb_scale {ε : ℝ} (hε0 : 0 < ε) (Z : ℝ) :
    ∫ u in Ioi Z, u ^ 3 * (ε ^ 4 * Sb (ε * u)) = Fbt 3 (ε * Z) := by
  have h := integral_comp_mul_left_Ioi (fun v : ℝ => v ^ 3 * Sb v) Z hε0
  have e : ∀ u : ℝ, u ^ 3 * (ε ^ 4 * Sb (ε * u)) = ε * ((ε * u) ^ 3 * Sb (ε * u)) := fun u => by ring
  simp_rw [e]
  rw [integral_const_mul, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε0.ne', one_mul]
  rfl

theorem integrableOn_Sb_scale {ε : ℝ} (hε0 : 0 < ε) {Z : ℝ} (hZ : 0 < Z) :
    IntegrableOn (fun u => u ^ 3 * (ε ^ 4 * Sb (ε * u))) (Ioi Z) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ => v ^ 3 * Sb v) Z hε0).mpr
    (integrableOn_pow_mul_Sb_Ioi 3 (mul_pos hε0 hZ))
  have h2 : IntegrableOn (fun u : ℝ => ε * ((ε * u) ^ 3 * Sb (ε * u))) (Ioi Z) := h.const_mul ε
  refine h2.congr_fun (fun u _ => ?_) measurableSet_Ioi
  show ε * ((ε * u) ^ 3 * Sb (ε * u)) = u ^ 3 * (ε ^ 4 * Sb (ε * u))
  ring

/-- `K_Y(ε, Z) = ∫_Z^∞ u³ H₅(ε,u) du`. -/
noncomputable def KY (ε Z : ℝ) : ℝ := ∫ u in Ioi Z, u ^ 3 * (hTp 5 ε u - hT 5 (1 - ε) u)

theorem abs_H_le (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {u : ℝ} (hu : 1 ≤ u) :
    |hTp k ε u - hT k (1 - ε) u|
      ≤ 2 ^ (k - 1) * (hT k 1 (1 / 2) + hT k (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * u)) := by
  have hu0 : 0 < u := by linarith
  have h1 := hTp_le k hε0.le (by linarith) hu0
  have h2 := hT_one_sub_le k hε0.le hε1 hu0
  have h1' := hT_le k one_pos le_rfl hu
  have h2' := hT_le k (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hu
  have hp0 : 0 ≤ hTp k ε u := hTp_nonneg k hε0.le u
  have hq0 : 0 ≤ hT k (1 - ε) u := hT_nonneg k (by linarith) u
  have hpi := Real.pi_pos
  have he1 : Real.exp (-(π * 1 * u)) ≤ Real.exp (-(π / 2 * u)) := Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-(π * (1 / 2) * u)) = Real.exp (-(π / 2 * u)) := by congr 1; ring
  have hA : 0 ≤ hT k 1 (1 / 2) := hT_nonneg k one_pos _
  have hB : 0 ≤ hT k (1 / 2) (1 / 2) := hT_nonneg k (by norm_num) _
  have hk : (0 : ℝ) ≤ 2 ^ (k - 1) := by positivity
  calc |hTp k ε u - hT k (1 - ε) u| ≤ hTp k ε u + hT k (1 - ε) u := by
        rw [abs_le]; constructor <;> linarith
    _ ≤ 2 ^ (k - 1) * hT k 1 u + 2 ^ (k - 1) * hT k (1 / 2) u := add_le_add h1 h2
    _ ≤ 2 ^ (k - 1) * (hT k 1 (1 / 2) * Real.exp (-(π / 2 * u)))
          + 2 ^ (k - 1) * (hT k (1 / 2) (1 / 2) * Real.exp (-(π / 2 * u))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (h1'.trans ?_) hk) (mul_le_mul_of_nonneg_left (h2'.trans ?_) hk)
        · exact mul_le_mul_of_nonneg_left he1 hA
        · rw [he2]
    _ = _ := by ring

theorem integrableOn_KY_integrand {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    IntegrableOn (fun u => u ^ 3 * (hTp 5 ε u - hT 5 (1 - ε) u)) (Ioi Z) := by
  have hZ0 : 0 < Z := by linarith
  have hpi := Real.pi_pos
  have hx0 : 0 < 1 - ε := by linarith
  have hx1 : 1 - ε < 1 := by linarith
  set C := 2 ^ (5 - 1) * (hT 5 1 (1 / 2) + hT 5 (1 / 2) (1 / 2)) with hC
  have hg : IntegrableOn (fun u : ℝ => C * (u ^ 3 * Real.exp (-(π / 2 * u)))) (Ioi Z) :=
    ((integrableOn_pow_mul_exp_neg (by positivity : (0 : ℝ) < π / 2) 3).mono_set (Ioi_subset_Ioi hZ0.le)).const_mul _
  -- measurability through the continuous representation
  have hcont : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹ * (lO 5 (1 - ε) u⁻¹ - a5w (1 - ε) * u ^ 5)
      - u ^ 3 * (ε ^ 4 * Sb (ε * u))) (Ioi Z) := by
    have hl : ContinuousOn (fun u : ℝ => lO 5 (1 - ε) u⁻¹) (Ioi Z) := by
      have h5 := (isPP_lO (k := 5) (by norm_num) (by decide) hx0 hx1).continuousOn
      refine h5.comp (continuousOn_inv₀.mono (fun u hu => ?_)) (fun u hu => ?_)
      · exact (ne_of_gt (lt_of_lt_of_le hZ0 (le_of_lt hu)) : u ≠ 0)
      · exact inv_pos.mpr (lt_of_lt_of_le hZ0 (le_of_lt hu))
    have hS : ContinuousOn (fun u : ℝ => Sb (ε * u)) (Ioi Z) :=
      continuousOn_Sb.comp (continuousOn_const.mul continuousOn_id)
        (fun u hu => mul_pos hε0 (lt_of_lt_of_le hZ0 (le_of_lt hu)))
    have hinv2 : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Ioi Z) :=
      ((continuous_pow 2).continuousOn).inv₀ (fun u hu => (pow_pos (lt_of_lt_of_le hZ0 (le_of_lt hu)) 2).ne')
    exact (hinv2.mul (hl.sub (continuousOn_const.mul (continuous_pow 5).continuousOn))).sub
      ((continuous_pow 3).continuousOn.mul (continuousOn_const.mul hS))
  have hmeas : AEStronglyMeasurable (fun u => u ^ 3 * (hTp 5 ε u - hT 5 (1 - ε) u)) (volume.restrict (Ioi Z)) := by
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := lt_of_lt_of_le hZ0 (le_of_lt hu)
    have hl := lO5_inv (lt_of_lt_of_le hε0 le_rfl) (by linarith) hu0
    have hinv : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hu0 2).ne'
    show (u ^ 2)⁻¹ * (lO 5 (1 - ε) u⁻¹ - a5w (1 - ε) * u ^ 5) - u ^ 3 * (ε ^ 4 * Sb (ε * u))
      = u ^ 3 * (hTp 5 ε u - hT 5 (1 - ε) u)
    rw [hl]
    linear_combination (u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u))) * hinv
  refine Integrable.mono' hg hmeas (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  have hu1 : 1 ≤ u := le_trans hZ (le_of_lt hu)
  have hu0 : 0 < u := by linarith
  have hb := abs_H_le 5 hε0 hε1 hu1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0.le 3), hC]
  calc u ^ 3 * |hTp 5 ε u - hT 5 (1 - ε) u|
      ≤ u ^ 3 * (2 ^ (5 - 1) * (hT 5 1 (1 / 2) + hT 5 (1 / 2) (1 / 2)) * Real.exp (-(π / 2 * u))) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg hu0.le 3)
    _ = _ := by ring

/-- **`∫_Z^∞ u³(ε⁴S(εu) + H₅) = F̃₃(εZ) + K_Y(ε,Z)`**. -/
theorem IY_split {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    ∫ u in Ioi Z, u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u)) = Fbt 3 (ε * Z) + KY ε Z := by
  have h1 := integrableOn_Sb_scale hε0 (by linarith : (0 : ℝ) < Z)
  have h2 := integrableOn_KY_integrand hε0 hε1 hZ
  have e : ∀ u : ℝ, u ^ 3 * (ε ^ 4 * Sb (ε * u) + (hTp 5 ε u - hT 5 (1 - ε) u))
      = u ^ 3 * (ε ^ 4 * Sb (ε * u)) + u ^ 3 * (hTp 5 ε u - hT 5 (1 - ε) u) := fun u => by ring
  simp_rw [e]
  rw [integral_add h1 h2, integral_Sb_scale hε0]
  rfl

/-- **The `Z`-integrand of word 2.** -/
theorem w2_integrand {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {Z : ℝ} (hZ : 1 ≤ Z) :
    (lO 3 (1 - ε) Z⁻¹ * rp (lO 5 (1 - ε)) Z⁻¹
        - a3w (1 - ε) * Z ^ 3 * (a5w (1 - ε) / 4 * Z ^ 4 + cz5 (1 - ε))) * Z⁻¹
      = -a3w (1 - ε) * Z ^ 2 * (Fbt 3 (ε * Z) + KY ε Z)
        - Z ^ 2 * (ε ^ 2 * Sb (ε * Z) + (hTp 3 ε Z - hT 3 (1 - ε) Z))
          * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z) := by
  have hZ0 : 0 < Z := by linarith
  have hε1' : ε < 1 := by linarith
  have hinv : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ0.ne'
  rw [lO3_inv hε0 hε1' hZ0, rp_lO5_inv hε0 hε1' hZ, IY_split hε0 hε1 hZ]
  linear_combination (-a3w (1 - ε) * Z ^ 2 * (Fbt 3 (ε * Z) + KY ε Z)
    - Z ^ 2 * (ε ^ 2 * Sb (ε * Z) + (hTp 3 ε Z - hT 3 (1 - ε) Z))
      * (cz5 (1 - ε) + a5w (1 - ε) / 4 * Z ^ 4 - Fbt 3 (ε * Z) - KY ε Z)) * hinv

end Tower.C6
