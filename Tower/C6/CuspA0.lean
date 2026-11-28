import Mathlib
import Tower.C6.ZhouA
import Tower.RV6.Eichler2
import Tower.RV6.Fricke6
import Tower.RV6.C4
import Tower.RV6.BMBounds
import Tower.RV6.QCalc
import Tower.RV6.MellinSeries

/-!
# `A₀` at the cusp `0`

With the Fricke form `g₄(it) = 1/(9t⁴) + ĝ(i/(6t))/(6t)⁴` of part 1 (`g4E_fricke`, `ĝ = ghatE`, the Fricke
image of `g₄` without its constant term), the substitution `t = 1/(6u)` (`t ∈ [y, ∞) ↔ u ∈ (0, U]`,
`U = 1/(6y)`) gives, for every `y > 0`,

**`A0_fricke`**: `A₀(y) = 8U³ + C₀* - Â₂(U)/6`, `C₀* = (1/6) ∫₀^∞ u² ĝ(iu) du`, `Â₂(U) = ∫_U^∞ u² ĝ(iu) du`.

`ĝ` decays like `e^{-2πu}` at `∞` (`ghatE_tail`), so `Â₂(U) = O(U² e^{-2πU})`.  That the constant is
`C₀* = 4ζ(3)/π³ = C₀` is Ramanujan's formula for `ζ(3)` in level-six form (the value at `s = 3` of the
Mellin transform of `ĝ`, where the pole-free combination meets `ζ(0) = -1/2`); it is the statement
**`RungC0`**, not proved here.
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (qa sig g4 g4E ghatE g4E_fricke g4_eq_g4E ghatE_eq_qa qa_abs_le_tail_at sig_abs_le
  sig_zero_or continuousOn_qa_Ioi continuousAt_qa_mul integral_exp_mul_pow)

/-- `u² ĝ(iu)`. -/
noncomputable def hU (u : ℝ) : ℝ := u ^ 2 * ghatE u

/-- `Â₂(U) = ∫_U^∞ u² ĝ(iu) du`. -/
noncomputable def Ahat2 (U : ℝ) : ℝ := ∫ u in Set.Ioi U, hU u

/-- `C₀* = (1/6) ∫₀^∞ u² ĝ(iu) du`, the constant of `A₀` at the cusp `0`. -/
noncomputable def C0f : ℝ := 1 / 6 * ∫ u in Set.Ioi (0 : ℝ), hU u

/-- **Ramanujan's `ζ(3)` at level six**: the constant of `A₀` at the cusp `0` is `4ζ(3)/π³`. -/
def RungC0 : Prop := C0f = C0

/-- `Σ |σ₃(n)| e^{-2πn u₀}`. -/
noncomputable def Sg (u0 : ℝ) : ℝ := ∑' n : ℕ, |sig 3 n| * Real.exp (-(2 * π * (n : ℝ) * u0))

theorem Sg_nonneg (u0 : ℝ) : 0 ≤ Sg u0 := by
  unfold Sg
  exact tsum_nonneg (fun n => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-! ## Bounds and continuity of `ĝ` -/

theorem qa3_tail {u0 u v : ℝ} (hu0 : 0 < u0) (hu : u0 ≤ u) (hv : u ≤ v) :
    |qa (sig 3) v| ≤ Real.exp (-(2 * π * 1 * (u - u0))) * Sg u0 := by
  have h := qa_abs_le_tail_at (sig_abs_le 3) 1 (sig_zero_or 3) hu0 (le_trans hu hv)
  have he : Real.exp (-(2 * π * 1 * (v - u0))) ≤ Real.exp (-(2 * π * 1 * (u - u0))) := by
    apply Real.exp_le_exp.mpr
    have hm : 2 * π * 1 * u ≤ 2 * π * 1 * v := mul_le_mul_of_nonneg_left hv (by positivity)
    linarith
  calc |qa (sig 3) v| ≤ Real.exp (-(2 * π * 1 * (v - u0))) * Sg u0 := h
    _ ≤ Real.exp (-(2 * π * 1 * (u - u0))) * Sg u0 := mul_le_mul_of_nonneg_right he (Sg_nonneg u0)

/-- `|ĝ(iu)| ≤ 48960 e^{-2π(u - u₀)} Sg(u₀)` for `u ≥ u₀ > 0`. -/
theorem ghatE_tail {u0 u : ℝ} (hu0 : 0 < u0) (hu : u0 ≤ u) :
    |ghatE u| ≤ 48960 * (Real.exp (-(2 * π * 1 * (u - u0))) * Sg u0) := by
  have hu' : 0 < u := lt_of_lt_of_le hu0 hu
  rw [ghatE_eq_qa hu']
  have q1 := abs_le.mp (qa3_tail hu0 hu (le_refl u))
  have q2 := abs_le.mp (qa3_tail hu0 hu (by linarith : u ≤ 2 * u))
  have q3 := abs_le.mp (qa3_tail hu0 hu (by linarith : u ≤ 3 * u))
  have q6 := abs_le.mp (qa3_tail hu0 hu (by linarith : u ≤ 6 * u))
  rw [abs_le]
  constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q6.1, q6.2]

theorem continuousAt_ghatE {u : ℝ} (hu : 0 < u) : ContinuousAt ghatE u := by
  have c1 : ContinuousAt (qa (sig 3)) u :=
    (continuousOn_qa_Ioi (sig_abs_le 3)).continuousAt (Ioi_mem_nhds hu)
  have c2 := continuousAt_qa_mul (sig_abs_le 3) (by norm_num : (0 : ℝ) < 2) hu
  have c3 := continuousAt_qa_mul (sig_abs_le 3) (by norm_num : (0 : ℝ) < 3) hu
  have c6 := continuousAt_qa_mul (sig_abs_le 3) (by norm_num : (0 : ℝ) < 6) hu
  have k1 : ContinuousAt (fun x : ℝ => 9 * qa (sig 3) x - 144 * qa (sig 3) (2 * x)) u :=
    (c1.const_mul 9).sub (c2.const_mul 144)
  have k2 : ContinuousAt (fun x : ℝ => 9 * qa (sig 3) x - 144 * qa (sig 3) (2 * x)
      - 81 * qa (sig 3) (3 * x)) u := k1.sub (c3.const_mul 81)
  have k3 : ContinuousAt (fun x : ℝ => 9 * qa (sig 3) x - 144 * qa (sig 3) (2 * x)
      - 81 * qa (sig 3) (3 * x) + 1296 * qa (sig 3) (6 * x)) u := k2.add (c6.const_mul 1296)
  have k : ContinuousAt (fun x : ℝ => 32 * (9 * qa (sig 3) x - 144 * qa (sig 3) (2 * x)
      - 81 * qa (sig 3) (3 * x) + 1296 * qa (sig 3) (6 * x))) u := k3.const_mul 32
  refine k.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with x hx
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  rw [ghatE_eq_qa hx0]

theorem continuousAt_hU {u : ℝ} (hu : 0 < u) : ContinuousAt hU u := by
  have h2 : ContinuousAt (fun x : ℝ => x ^ 2) u := (continuous_pow 2).continuousAt
  have hc : ContinuousAt (fun x : ℝ => x ^ 2 * ghatE x) u := h2.mul (continuousAt_ghatE hu)
  exact hc

/-- `u² ĝ(iu)` is integrable on `(U₀, ∞)` for `U₀ > 0`. -/
theorem integrableOn_hU_Ioi {U0 : ℝ} (hU0 : 0 < U0) : IntegrableOn hU (Set.Ioi U0) := by
  have hr : (0 : ℝ) < 2 * π := by positivity
  have hg : IntegrableOn (fun u : ℝ => Real.exp (-(2 * π * u)) * u ^ 2) (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_exp_mul_pow hr 2]
    have hf : (0 : ℝ) < ((2 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos 2
    exact (div_pos hf (pow_pos hr (2 + 1))).ne'
  have hg' : IntegrableOn (fun u : ℝ => Real.exp (-(2 * π * u)) * u ^ 2) (Set.Ioi U0) :=
    hg.mono_set (Set.Ioi_subset_Ioi hU0.le)
  have hc : ContinuousOn hU (Set.Ioi U0) :=
    fun u hu => (continuousAt_hU (lt_trans hU0 hu)).continuousWithinAt
  refine Integrable.mono' (Integrable.const_mul hg' (48960 * Sg U0 * Real.exp (2 * π * U0)))
    (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu => ?_))
  have hu1 : U0 < u := hu
  have hb := ghatE_tail hU0 hu1.le
  have e : Real.exp (-(2 * π * 1 * (u - U0))) = Real.exp (2 * π * U0) * Real.exp (-(2 * π * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e] at hb
  rw [Real.norm_eq_abs]
  unfold hU
  rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
  calc u ^ 2 * |ghatE u|
      ≤ u ^ 2 * (48960 * (Real.exp (2 * π * U0) * Real.exp (-(2 * π * u)) * Sg U0)) :=
        mul_le_mul_of_nonneg_left hb (sq_nonneg u)
    _ = 48960 * Sg U0 * Real.exp (2 * π * U0) * (Real.exp (-(2 * π * u)) * u ^ 2) := by ring

/-! ## The substitution `t = 1/(6u)` -/

theorem imageA0 {y : ℝ} (hy : 0 < y) :
    (fun u : ℝ => 1 / 6 * u⁻¹) '' Set.Ioc 0 (1 / (6 * y)) = Set.Ici y := by
  have h6y : (0 : ℝ) < 6 * y := by positivity
  ext t
  constructor
  · rintro ⟨u, ⟨hu0, huU⟩, rfl⟩
    show y ≤ 1 / 6 * u⁻¹
    have h6u : (0 : ℝ) < 6 * u := by positivity
    have h1 : u * (6 * y) ≤ 1 := (le_div_iff₀ h6y).mp huU
    have h1' : y * (6 * u) ≤ 1 := by
      rw [show y * (6 * u) = u * (6 * y) by ring]
      exact h1
    have h2 : y ≤ 1 / (6 * u) := (le_div_iff₀ h6u).mpr h1'
    have e : 1 / (6 * u) = 1 / 6 * u⁻¹ := by ring
    rw [← e]
    exact h2
  · intro ht
    have ht' : y ≤ t := ht
    have ht0 : 0 < t := lt_of_lt_of_le hy ht'
    refine ⟨1 / (6 * t), ⟨by positivity, ?_⟩, ?_⟩
    · exact one_div_le_one_div_of_le h6y (by linarith)
    · show 1 / 6 * (1 / (6 * t))⁻¹ = t
      simp only [one_div, inv_inv]
      ring

theorem derivA0 {U u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) U) :
    HasDerivWithinAt (fun u : ℝ => 1 / 6 * u⁻¹) (1 / 6 * -(u ^ 2)⁻¹) (Set.Ioc 0 U) u :=
  ((hasDerivAt_inv hu.1.ne').const_mul (1 / 6)).hasDerivWithinAt

theorem injA0 (U : ℝ) : Set.InjOn (fun u : ℝ => 1 / 6 * u⁻¹) (Set.Ioc 0 U) := by
  intro u _ v _ h
  have h0 : 1 / 6 * u⁻¹ = 1 / 6 * v⁻¹ := h
  have h' : u⁻¹ = v⁻¹ := mul_left_cancel₀ (by norm_num : (1 : ℝ) / 6 ≠ 0) h0
  exact inv_injective h'

theorem integrandA0 {u : ℝ} (hu0 : 0 < u) :
    |1 / 6 * -(u ^ 2)⁻¹| * (ghatE (1 / (6 * (1 / 6 * u⁻¹))) / (6 * (1 / 6 * u⁻¹)) ^ 4)
      = 1 / 6 * hU u := by
  have e1 : 6 * (1 / 6 * u⁻¹) = u⁻¹ := by ring
  have e2 : 1 / u⁻¹ = u := by rw [one_div, inv_inv]
  have e3 : ghatE u / u⁻¹ ^ 4 = ghatE u * u ^ 4 := by rw [div_eq_mul_inv, inv_pow, inv_inv]
  have hinv : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hu0 2).ne'
  rw [e1, e2, e3, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
    abs_of_pos (inv_pos.mpr (pow_pos hu0 2))]
  unfold hU
  linear_combination (1 / 6 * ghatE u * u ^ 2) * hinv

/-! ## The cusp expansion -/

theorem rpowN4 {t : ℝ} (ht : 0 < t) : t ^ (-(4 : ℝ)) = 1 / t ^ 4 := by
  rw [Real.rpow_neg ht.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

theorem rpowN3 {t : ℝ} (ht : 0 < t) : t ^ (-(3 : ℝ)) = 1 / t ^ 3 := by
  rw [Real.rpow_neg ht.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]

/-- **`A₀` at the cusp `0`**: `A₀(y) = 8U³ + C₀* - Â₂(U)/6`, `U = 1/(6y)`. -/
theorem A0_fricke {y : ℝ} (hy : 0 < y) :
    A0 y = 8 * (1 / (6 * y)) ^ 3 + C0f - Ahat2 (1 / (6 * y)) / 6 := by
  have hU0 : (0 : ℝ) < 1 / (6 * y) := by positivity
  -- the two pieces of `g₄` on `(y, ∞)`
  have ip : IntegrableOn (fun t : ℝ => t ^ (-(4 : ℝ))) (Set.Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (a := -(4 : ℝ)) (by norm_num) hy
  have ig : IntegrableOn g4 (Set.Ioi y) := integrableOn_g4 hy
  have ih : IntegrableOn (fun t : ℝ => ghatE (1 / (6 * t)) / (6 * t) ^ 4) (Set.Ioi y) := by
    refine IntegrableOn.congr_fun (Integrable.sub ig (Integrable.const_mul ip (1 / 9)))
      (fun t ht => ?_) measurableSet_Ioi
    have ht0 : (0 : ℝ) < t := lt_trans hy ht
    show g4 t - 1 / 9 * t ^ (-(4 : ℝ)) = ghatE (1 / (6 * t)) / (6 * t) ^ 4
    rw [g4_eq_g4E ht0, g4E_fricke ht0, rpowN4 ht0]
    ring
  have hsplit : A0 y = 1 / 9 * (∫ t in Set.Ioi y, t ^ (-(4 : ℝ)))
      + ∫ t in Set.Ioi y, ghatE (1 / (6 * t)) / (6 * t) ^ 4 := by
    unfold A0
    rw [← integral_const_mul, ← integral_add (Integrable.const_mul ip (1 / 9)) ih]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans hy ht
    show g4 t = 1 / 9 * t ^ (-(4 : ℝ)) + ghatE (1 / (6 * t)) / (6 * t) ^ 4
    rw [g4_eq_g4E ht0, g4E_fricke ht0, rpowN4 ht0]
    ring
  -- the power
  have hpow : ∫ t in Set.Ioi y, t ^ (-(4 : ℝ)) = 1 / 3 * (1 / y ^ 3) := by
    rw [integral_Ioi_rpow_of_lt (a := -(4 : ℝ)) (by norm_num) hy,
      show (-(4 : ℝ) + 1) = -(3 : ℝ) by norm_num, rpowN3 hy]
    ring
  -- the substitution `t = 1/(6u)`
  have hd : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / (6 * y)),
      HasDerivWithinAt (fun u : ℝ => 1 / 6 * u⁻¹) (1 / 6 * -(u ^ 2)⁻¹) (Set.Ioc 0 (1 / (6 * y))) u :=
    fun u hu => derivA0 hu
  have hcv := integral_image_eq_integral_abs_deriv_smul
    (f' := fun u : ℝ => 1 / 6 * -(u ^ 2)⁻¹) measurableSet_Ioc hd (injA0 _)
    (fun t : ℝ => ghatE (1 / (6 * t)) / (6 * t) ^ 4)
  rw [imageA0 hy] at hcv
  simp only [smul_eq_mul] at hcv
  have hcv' : ∫ t in Set.Ici y, ghatE (1 / (6 * t)) / (6 * t) ^ 4
      = ∫ u in Set.Ioc (0 : ℝ) (1 / (6 * y)),
          |1 / 6 * -(u ^ 2)⁻¹| * (ghatE (1 / (6 * (1 / 6 * u⁻¹))) / (6 * (1 / 6 * u⁻¹)) ^ 4) := hcv
  have hsub : ∫ t in Set.Ioi y, ghatE (1 / (6 * t)) / (6 * t) ^ 4
      = 1 / 6 * ∫ u in Set.Ioc (0 : ℝ) (1 / (6 * y)), hU u := by
    rw [← integral_Ici_eq_integral_Ioi, hcv', ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (fun u hu => integrandA0 hu.1)
  -- integrability of `hU` on `(0, U]`, from that of `g₄` on `(y, ∞)`
  have h1 : IntegrableOn (fun t : ℝ => ghatE (1 / (6 * t)) / (6 * t) ^ 4) (Set.Ici y) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact ih
  have h2 := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f' := fun u : ℝ => 1 / 6 * -(u ^ 2)⁻¹) measurableSet_Ioc hd (injA0 _)
    (fun t : ℝ => ghatE (1 / (6 * t)) / (6 * t) ^ 4)).mp (by rw [imageA0 hy]; exact h1)
  have h3 : IntegrableOn (fun u : ℝ => 1 / 6 * hU u) (Set.Ioc 0 (1 / (6 * y))) := by
    refine IntegrableOn.congr_fun h2 (fun u hu => ?_) measurableSet_Ioc
    show |1 / 6 * -(u ^ 2)⁻¹| • (ghatE (1 / (6 * (1 / 6 * u⁻¹))) / (6 * (1 / 6 * u⁻¹)) ^ 4)
      = 1 / 6 * hU u
    rw [smul_eq_mul]
    exact integrandA0 hu.1
  have iIcc : IntegrableOn hU (Set.Ioc 0 (1 / (6 * y))) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul h3 6) (fun u _ => ?_) measurableSet_Ioc
    show 6 * (1 / 6 * hU u) = hU u
    ring
  have iIoi := integrableOn_hU_Ioi hU0
  have hunion := setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi iIcc iIoi
  rw [Set.Ioc_union_Ioi_eq_Ioi hU0.le] at hunion
  -- assemble
  rw [hsplit, hpow, hsub]
  unfold C0f Ahat2
  rw [hunion]
  ring

end Tower.C6
