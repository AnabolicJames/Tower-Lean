import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder
import Tower.C6.TwPole
import Tower.RV5.Defs
import Tower.RV5.Tw5Max11
import Tower.RV5.Tw5Max22
import Tower.RV5.Tw5Quad
import Tower.RV5.Tw5Quad23
import Tower.RV5.Det5

/-!
# Five steps: the full quadratic relation, the sum rule, and the determinants with no hypotheses

Write `a = (IKM(1,4;1), IKM(1,4;3))`, `b = (IKM(2,3;1), IKM(2,3;3))` and
`Q(u, v) = 104 u₁v₁ - 225 (u₃v₁ + u₁v₃)`.  `quad23` (`Tw5Quad23.lean`) is `Q(a, b) = 0`.  The Casoratian route for
the two diagonal pairs (`Tw5Max11.lean`, `Tw5Max22.lean`) gives the other two entries:

* **`quad11`**: `Q(a, a) = 104 IKM(1,4;1)² - 450 IKM(1,4;1) IKM(1,4;3) = 4π⁴/5`;
* **`quad22`**: `Q(b, b) = 104 IKM(2,3;1)² - 450 IKM(2,3;1) IKM(2,3;3) = -3π²`.

The form `Q` has no `u₃v₃` term, so `(0, 1)` is isotropic, and the three relations force the ratio of the first
coordinates: `a₁² Q(b,b) + b₁² Q(a,a) - 2 a₁b₁ Q(a,b) = 0` reads `3π² a₁² = (4π⁴/5) b₁²`.  With `a₁, b₁ > 0`:

* **`sumRule5 : SumRule5`**, `IKM(1,4;1) = (2π/√15) IKM(2,3;1)`.

So the hypothesis of `Det5.lean` and `Tw5Quad23.lean` is a theorem, and with no hypotheses:

* **`r51_eq_det`**: `R₅,₁ = (√15 π/4) detN5`;
* **`mu5_eq_det`**: `μ₅ = (15√15/(2π³)) detN5` (Zhou, arXiv:1711.01829, (1.9));
* **`rv5_iff_det`**: for every real `L`, `μ₅ = 6 (√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`.  For `L = L(f, 4)` the left
  side is the conjecture of Rodriguez Villegas for five steps and the right side is (101) of Broadhurst,
  arXiv:1604.03057.  `L(f, 4)` is not defined in this repository and neither side is proved.
* **`detM5_eq`**: `IKM(1,4;1) IKM(2,3;3) - IKM(1,4;3) IKM(2,3;1) = 2π³/(75√15)`, the 2×2 determinant of the moments
  of `I₀K₀⁴`, `I₀²K₀³` (`= 2π³/√(3³5⁵)`).

Literature: `quad11`, `quad23`, `quad22` are the quadratic relation of Broadhurst and Roberts for five Bessel factors
(proved by Fresán–Sabbah–Yu, arXiv:2006.02702, and by Zhou, arXiv:2012.03523; in Zhou's Table II, `m = 3`:
`D₃ = [[13/8, 225/64], [225/64, 0]]`, `B₃ = diag(1/80, -3/64)`, and our three relations are `64π⁴`, `64π³`, `64π²`
times the entries of `P₃ D₃ P₃ᵀ = B₃`).  That the three equations determine all moments from the first is remarked
there after (4.37); the determinant formulas are Zhou's, arXiv:1711.01829.
-/

namespace Tower.RV5

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
open Tower.C6

/-! ## The two diagonal pairs -/

/-- **The Mellin transform of `I₀ K₀⁴`, taken twice, satisfies the hypotheses of `Tw5Max11.lean`.** -/
theorem t5Hyp11_bessel : T5Hyp11 t5A t5A t5Ar t5Ar (twKap : ℂ) where
  diffA := t5Adm_fA.differentiableOn
  diffB := t5Adm_fA.differentiableOn
  bddA := t5Adm_fA.bdd_strip
  bddB := t5Adm_fA.bdd_strip
  recA := fun _ hs => t5Rec_t5A hs
  recB := fun _ hs => t5Rec_t5A hs
  diffAr := t5Adm_regA.differentiableOn
  diffBr := t5Adm_regA.differentiableOn
  poleA := fun _ hs => t5A_pole hs
  poleB := fun _ hs => t5A_pole hs

/-- **The Mellin transform of `I₀² K₀³`, taken twice, satisfies the hypotheses of `Tw5Max22.lean`.** -/
theorem t5Hyp22_bessel : T5Hyp22 t5A23 t5A23 t5Ar23 t5Ar23 (twKap : ℂ) where
  diffA := t5Adm_f23.differentiableOn
  diffB := t5Adm_f23.differentiableOn
  bddA := t5Adm_f23.bdd_strip
  bddB := t5Adm_f23.bdd_strip
  recA := fun _ hs => t5Rec_t5A23 hs
  recB := fun _ hs => t5Rec_t5A23 hs
  diffAr := t5Adm_reg23.differentiableOn
  diffBr := t5Adm_reg23.differentiableOn
  poleA := fun _ hs => t5A23_pole hs
  poleB := fun _ hs => t5A23_pole hs

/-- **The quadratic relation of the pair `I₀K₀⁴`, `I₀K₀⁴`**:
`104 IKM(1,4;1)² - 450 IKM(1,4;1) IKM(1,4;3) = 4π⁴/5`. -/
theorem quad11 : 104 * ikm14_1 ^ 2 - 450 * ikm14_1 * ikm14_3 = 4 * π ^ 4 / 5 := by
  have h := t5_quad_abstract11 t5Hyp11_bessel
  rw [t5A_two, t5A_four] at h
  have h2 : ((104 * ikm14_1 ^ 2 - 450 * ikm14_1 * ikm14_3 : ℝ) : ℂ) = ((4 * π ^ 4 / 5 : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    ring
  exact Complex.ofReal_injective h2

/-- **The quadratic relation of the pair `I₀²K₀³`, `I₀²K₀³`**:
`104 IKM(2,3;1)² - 450 IKM(2,3;1) IKM(2,3;3) = -3π²`. -/
theorem quad22 : 104 * ikm23_1 ^ 2 - 450 * ikm23_1 * ikm23_3 = -(3 * π ^ 2) := by
  have h := t5_quad_abstract22 t5Hyp22_bessel
  rw [t5A23_two, t5A23_four] at h
  have h2 : ((104 * ikm23_1 ^ 2 - 450 * ikm23_1 * ikm23_3 : ℝ) : ℂ) = ((-(3 * π ^ 2) : ℝ) : ℂ) := by
    rw [← h]
    push_cast
    ring
  exact Complex.ofReal_injective h2

/-! ## `IKM(1,4;1) > 0` -/

/-- For an admissible `g`, the function `g(t) t` is integrable on `(0, ∞)`. -/
theorem integrableOn_mul_of_twAdm {g : ℝ → ℝ} (hg : TwAdm 0 g) :
    IntegrableOn (fun t : ℝ => g t * t) (Set.Ioi 0) := by
  have h2 : (0 : ℝ) < (2 : ℂ).re := by norm_num
  have h := hg.mellinConvergent h2
  have hc : IntegrableOn (fun t : ℝ => ((g t * t : ℝ) : ℂ)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    show (t : ℂ) ^ ((2 : ℂ) - 1) • ((g t : ℝ) : ℂ) = ((g t * t : ℝ) : ℂ)
    rw [e, Complex.cpow_one, smul_eq_mul]
    push_cast
    ring
  refine IntegrableOn.congr_fun hc.re (fun t _ => ?_) measurableSet_Ioi
  show (((g t * t : ℝ) : ℂ)).re = g t * t
  exact Complex.ofReal_re _

theorem ikm14_1_pos : 0 < ikm14_1 := by
  have hpos : ∀ t : ℝ, 0 < t → 0 < besselI0 t * besselK0 t ^ 4 * t := fun t ht =>
    mul_pos (mul_pos (Tower.RV6.besselI0_pos t) (pow_pos (Tower.RV6.besselK0_pos ht) 4)) ht
  have hint : IntegrableOn (fun t : ℝ => besselI0 t * besselK0 t ^ 4 * t) (Set.Ioi 0) :=
    integrableOn_mul_of_twAdm t5Adm_fA
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ => besselI0 t * besselK0 t ^ 4 * t :=
    ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => (hpos t ht).le)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support
      (fun t : ℝ => besselI0 t * besselK0 t ^ 4 * t) := by
    intro t ht
    exact Function.mem_support.mpr (hpos t ht).ne'
  unfold ikm14_1
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint,
    Set.inter_eq_self_of_subset_right hsub, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ## The sum rule -/

/-- `15 IKM(1,4;1)² = 4π² IKM(2,3;1)²`: the three quadratic relations, combined. -/
theorem fifteen_ikm14_1_sq : 15 * ikm14_1 ^ 2 = 4 * π ^ 2 * ikm23_1 ^ 2 := by
  have h11 := quad11
  have h22 := quad22
  have h12 : 104 * ikm23_1 * ikm14_1 = 225 * (ikm23_3 * ikm14_1 + ikm23_1 * ikm14_3) := quad23
  have h : 3 * π ^ 2 * ikm14_1 ^ 2 - 4 * π ^ 4 / 5 * ikm23_1 ^ 2 = 0 := by
    linear_combination ikm14_1 ^ 2 * h22 + ikm23_1 ^ 2 * h11 - 2 * ikm14_1 * ikm23_1 * h12
  have hπ2 : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h3 : π ^ 2 * (15 * ikm14_1 ^ 2 - 4 * π ^ 2 * ikm23_1 ^ 2) = 0 := by
    linear_combination 5 * h
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact absurd h0 hπ2
  · linarith

/-- `√15 IKM(1,4;1) = 2π IKM(2,3;1)`. -/
theorem sqrt15_mul_ikm14_1 : Real.sqrt 15 * ikm14_1 = 2 * π * ikm23_1 := by
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have ha := ikm14_1_pos
  have hb := ikm23_1_pos
  have hπ := Real.pi_pos
  have hprod : (Real.sqrt 15 * ikm14_1 - 2 * π * ikm23_1)
      * (Real.sqrt 15 * ikm14_1 + 2 * π * ikm23_1) = 0 := by
    linear_combination ikm14_1 ^ 2 * h15 + fifteen_ikm14_1_sq
  have hsum : 0 < Real.sqrt 15 * ikm14_1 + 2 * π * ikm23_1 := by positivity
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · linarith

/-- **The sum rule for five Bessel factors**: `IKM(1,4;1) = (2π/√15) IKM(2,3;1)`. -/
theorem sumRule5 : SumRule5 := by
  have hs : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have h := sqrt15_mul_ikm14_1
  show ikm14_1 = 2 * π / Real.sqrt 15 * ikm23_1
  have e : 2 * π / Real.sqrt 15 * ikm23_1 = 2 * π * ikm23_1 / Real.sqrt 15 := by ring
  rw [e, eq_div_iff hs.ne']
  linarith

/-! ## The determinants, with no hypotheses -/

/-- **Zhou's determinant for `R₅,₁`**: `R₅,₁ = (√15 π/4) detN5`. -/
theorem r51_eq_det : R51 = Real.sqrt 15 * π / 4 * detN5 :=
  r51_eq_det_of_sumRule sumRule5

/-- **Zhou's (1.9)**: `μ₅ = (15√15/(2π³)) detN5`, the Mahler measure of `1 + x₁ + x₂ + x₃ + x₄` as a determinant of
moments of `K₀⁵` and `I₀²K₀³`. -/
theorem mu5_eq_det : mu5 = 15 * Real.sqrt 15 / (2 * π ^ 3) * detN5 :=
  mu5_eq_det_of_sumRule sumRule5

/-- **The conjecture of Rodriguez Villegas for five steps and Broadhurst's determinant (101) are equivalent**: for
every real `L`, `μ₅ = 6 (√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`. -/
theorem rv5_iff_det (L : ℝ) :
    mu5 = 6 * (Real.sqrt 15 / (2 * π)) ^ 5 * L ↔ detN5 = 45 / (8 * π ^ 2) * L :=
  rv5_iff_det_of_sumRule sumRule5 L

/-- The 2×2 determinant of the moments of `I₀K₀⁴` and `I₀²K₀³`. -/
noncomputable def detM5 : ℝ := ikm14_1 * ikm23_3 - ikm14_3 * ikm23_1

/-- **`detM5 = 2π³/(75√15)`** (`= 2π³/√(3³5⁵)`). -/
theorem detM5_eq : detM5 = 2 * π ^ 3 / (75 * Real.sqrt 15) := by
  have hs : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have ha := ikm14_1_pos
  have hb := ikm23_1_pos
  have h11 := quad11
  have h22 := quad22
  have hk := fifteen_ikm14_1_sq
  have heq := sqrt15_mul_ikm14_1
  have hd : 450 * ikm14_1 * ikm23_1 * detM5 = 6 * π ^ 2 * ikm14_1 ^ 2 := by
    unfold detM5
    linear_combination ikm23_1 ^ 2 * h11 - ikm14_1 ^ 2 * h22 - π ^ 2 / 5 * hk
  rw [eq_div_iff (by positivity)]
  have h0 : 450 * ikm14_1 * ikm23_1 * (detM5 * (75 * Real.sqrt 15) - 2 * π ^ 3) = 0 := by
    linear_combination (75 * Real.sqrt 15) * hd + 450 * π ^ 2 * ikm14_1 * heq
  have hne : 450 * ikm14_1 * ikm23_1 ≠ 0 := by positivity
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hne
  · linarith

end Tower.RV5
