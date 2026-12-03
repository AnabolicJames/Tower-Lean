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
import Tower.RV5.RungA2R
import Tower.RV5.Tw5Max
import Tower.RV5.Tw5Ladder

/-!
# The quadratic relation for five Bessel factors

With the Bessel moments `IKM(a, b; n) = ∫₀^∞ I₀(t)^a K₀(t)^b tⁿ dt` (`ikm05_1`, `ikm05_3`, `ikm14_1`, `ikm14_3`) this
file proves

* **`r51_eq_quad : 120 R₅,₁ = 104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3))`**,
  by the Casoratian route of `Tower/C6/Tw6Det.lean`: the Mellin transforms `t5A`, `t5B` of `I₀ K₀⁴`, `K₀⁵` satisfy
  `T5Hyp` (**`t5Hyp_bessel`**: the recurrence from `Tw5Ladder.lean`, the poles from `Tower/C6/TwPole.lean`), the
  regular part of `t5A` at `0` is `R₅,₁` (`t5Ar_zero`: the Wronskian integration by parts
  `θ(I₀²K₀⁵) = 7 t I₀I₁K₀⁵ - 5 I₀K₀⁴` continued to `s = 0`), and `t5_quad_abstract` (`Tw5Max.lean`) is the relation;
* **`mu5_eq_quad`**: with `rungA : μ₅ = (30/π⁴) R₅,₁`,
  `m(1 + x₁ + x₂ + x₃ + x₄) = (1/(4π⁴)) (104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3)))`.

For six factors the relation is a determinant (`Tower.C6.r62_eq_det`); for five it is a symmetric form, and it pairs
`K₀⁵` with `I₀K₀⁴`.  The determinant of the rows `K₀⁵`, `I₀²K₀³` (Y. Zhou, arXiv:1711.01829, Theorem 1.3) is not
proved here: it follows from `r51_eq_quad` together with two statements about the row `I₀²K₀³` that this file does
not contain (see `ROADMAP.md`).

No hypotheses; nothing is cited.
-/

namespace Tower.RV5

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
open Tower.C6

/-! ## The four functions of `T5Hyp` -/

/-- `A(s) = ∫₀^∞ I₀(t) K₀(t)⁴ t^{s-1} dt`. -/
noncomputable def t5A (s : ℂ) : ℂ := twM (fun t : ℝ => besselI0 t * besselK0 t ^ 4) s

/-- `B(s) = ∫₀^∞ K₀(t)⁵ t^{s-1} dt`. -/
noncomputable def t5B (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 5) s

/-- The regular part of `t5A` at `0`: the Mellin transform of `I₀ K₀⁴ - twLg⁴`. -/
noncomputable def t5Ar (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t * besselK0 t ^ 4 - twLg t ^ 4) s

/-- The regular part of `t5B` at `0`: the Mellin transform of `K₀⁵ - twLg⁵`. -/
noncomputable def t5Br (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 5 - twLg t ^ 5) s

theorem t5fA_eq : (fun t : ℝ => besselI0 t ^ 1 * besselK0 t ^ 4)
    = fun t : ℝ => besselI0 t * besselK0 t ^ 4 := by
  funext t
  rw [pow_one]

theorem t5regA_eq : (fun t : ℝ => besselI0 t ^ 1 * besselK0 t ^ 4 - twLg t ^ 4)
    = fun t : ℝ => besselI0 t * besselK0 t ^ 4 - twLg t ^ 4 := by
  funext t
  rw [pow_one]

theorem t5fB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 5) = fun t : ℝ => besselK0 t ^ 5 := by
  funext t
  rw [pow_zero, one_mul]

theorem t5regB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 5 - twLg t ^ 5)
    = fun t : ℝ => besselK0 t ^ 5 - twLg t ^ 5 := by
  funext t
  rw [pow_zero, one_mul]

theorem t5Adm_fA : TwAdm 0 (fun t : ℝ => besselI0 t * besselK0 t ^ 4) := by
  have h := twAdm_besselIK (a := 1) (c := 4) (by norm_num)
  rwa [t5fA_eq] at h

theorem t5Adm_fB : TwAdm 0 (fun t : ℝ => besselK0 t ^ 5) := by
  have h := twAdm_besselIK (a := 0) (c := 5) (by norm_num)
  rwa [t5fB_eq] at h

theorem t5Adm_regA : TwAdm (-2) (fun t : ℝ => besselI0 t * besselK0 t ^ 4 - twLg t ^ 4) := by
  have h := twAdm_besselIK_sub_twLg (a := 1) (n := 3) (by norm_num)
  rwa [t5regA_eq] at h

theorem t5Adm_regB : TwAdm (-2) (fun t : ℝ => besselK0 t ^ 5 - twLg t ^ 5) := by
  have h := twAdm_besselIK_sub_twLg (a := 0) (n := 4) (by norm_num)
  rwa [t5regB_eq] at h

/-- `A(s) = Ar(s) + 4! e^{a₀ s}/s⁵` for `Re s > 0`. -/
theorem t5A_pole {s : ℂ} (hs : 0 < s.re) :
    t5A s = t5Ar s + 24 * Complex.exp (twKap * s) / s ^ 5 := by
  have h := twM_besselIK_pole (a := 1) (n := 3) (by norm_num) hs
  have e : ((3 + 1).factorial : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [e, t5fA_eq, t5regA_eq] at h
  exact h

/-- `B(s) = Br(s) + 5! e^{a₀ s}/s⁶` for `Re s > 0`. -/
theorem t5B_pole {s : ℂ} (hs : 0 < s.re) :
    t5B s = t5Br s + 120 * Complex.exp (twKap * s) / s ^ 6 := by
  have h := twM_besselIK_pole (a := 0) (n := 4) (by norm_num) hs
  have e : ((4 + 1).factorial : ℂ) = 120 := by norm_num [Nat.factorial]
  rw [e, t5fB_eq, t5regB_eq] at h
  exact h

theorem t5EA0_eq : t5EA0 = fun t : ℝ => besselI0 t * besselK0 t ^ 4 := by
  funext t
  unfold t5EA0 twMono
  ring

theorem t5EB0_eq : t5EB0 = fun t : ℝ => besselK0 t ^ 5 := by
  funext t
  unfold t5EB0 twMono
  ring

/-- The Mellin recurrence of `t5A`. -/
theorem t5Rec_t5A {s : ℂ} (hs : 0 < s.re) :
    t5Rec s (t5A s) (t5A (s + 2)) (t5A (s + 4)) (t5A (s + 6)) = 0 := by
  have h := t5Rec_t5EA0 hs
  rw [t5EA0_eq] at h
  exact h

/-- The Mellin recurrence of `t5B`. -/
theorem t5Rec_t5B {s : ℂ} (hs : 0 < s.re) :
    t5Rec s (t5B s) (t5B (s + 2)) (t5B (s + 4)) (t5B (s + 6)) = 0 := by
  have h := t5Rec_t5EB0 hs
  rw [t5EB0_eq] at h
  exact h

/-- **The Mellin transforms of `I₀ K₀⁴` and `K₀⁵` satisfy the hypotheses of `Tw5Max.lean`.** -/
theorem t5Hyp_bessel : T5Hyp t5A t5B t5Ar t5Br (twKap : ℂ) where
  diffA := t5Adm_fA.differentiableOn
  diffB := t5Adm_fB.differentiableOn
  bddA := t5Adm_fA.bdd_strip
  bddB := t5Adm_fB.bdd_strip
  recA := fun _ hs => t5Rec_t5A hs
  recB := fun _ hs => t5Rec_t5B hs
  diffAr := t5Adm_regA.differentiableOn
  diffBr := t5Adm_regB.differentiableOn
  poleA := fun _ hs => t5A_pole hs
  poleB := fun _ hs => t5B_pole hs

/-! ## The regularised moment: `Ar(0) = R₅,₁` -/

/-- `θ (I₀² K₀⁵) = 7 t I₀ I₁ K₀⁵ - 5 I₀ K₀⁴`: the monomial rule and the Wronskian. -/
theorem hasDerivAt_twMono_2050 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twMono 2 0 5 0)
      (((7 : ℝ) * twMono 1 1 5 0 t + (-5 : ℝ) * twMono 1 0 4 0 t) / t) t := by
  have m : HasDerivAt (twMono 2 0 5 0)
      ((((2 : ℕ) : ℝ) * twMono 1 1 5 0 t + ((0 : ℕ) : ℝ) * t ^ 2 * twMono 3 0 5 0 t
        - ((5 : ℕ) : ℝ) * twMono 2 0 4 1 t - ((0 : ℕ) : ℝ) * t ^ 2 * twMono 2 0 6 0 t) / t) t :=
    hasDerivAt_twMono 2 0 5 0 ht
  refine m.congr_deriv ?_
  have hw := Tower.RV6.wronskian ht
  have hw' : t * (besselI0 t * besselK1 t) = 1 - t * (besselI1 t * besselK0 t) := by
    have h1 : t * (besselI0 t * besselK1 t + besselI1 t * besselK0 t) = 1 := by
      rw [hw, mul_one_div, div_self ht.ne']
    linarith
  have e : twMono 2 0 4 1 t = twMono 1 0 4 0 t - twMono 1 1 5 0 t := by
    unfold twMono
    linear_combination (besselI0 t * besselK0 t ^ 4) * hw'
  rw [e]
  ring

/-- `t I₀ I₁ K₀⁵` is admissible of order `-1`. -/
theorem twAdm_twMono_1150 : TwAdm (-1) (twMono 1 1 5 0) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (1 + 1)) (C' := 8 ^ 1 * 2 ^ 5 * 16 ^ 0) (k := 1) (m := 5)
    (continuousOn_twMono 1 1 5 0) (by rw [Nat.cast_one]) (fun t ht ht1 => ?_) (fun t ht => ?_)
  · rw [abs_of_nonneg (twMono_nonneg 1 1 5 0 ht)]
    have h1 := twMono_le_small 1 1 5 0 ht ht1
    rw [mul_assoc] at h1
    exact h1
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMono_nonneg 1 1 5 0 ht0)]
    exact twMono_le_exp (by norm_num) ht

/-- The regular part of the Mellin transform of `I₀² K₀⁵`. -/
noncomputable def t5Mr (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 5 - twLg t ^ 5) s

/-- For `Re s > 0`: `5 Ar(s) = 7 Q(s) + s Mr(s)`, `Q` the Mellin transform of `t I₀ I₁ K₀⁵`. -/
theorem five_t5Ar_eq {s : ℂ} (hs : 0 < s.re) :
    5 * t5Ar s = 7 * twM (twMono 1 1 5 0) s + s * t5Mr s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have a1 : TwAdm 0 (fun t : ℝ => (7 : ℝ) * twMono 1 1 5 0 t) :=
    (twAdm_twMono (a := 1) (b := 1) (c := 5) (d := 0) (by norm_num)).const_mul 7
  have a2 : TwAdm 0 (fun t : ℝ => (-5 : ℝ) * twMono 1 0 4 0 t) :=
    (twAdm_twMono (a := 1) (b := 0) (c := 4) (d := 0) (by norm_num)).const_mul (-5)
  have hi := twM_ibp (g1 := fun t => (7 : ℝ) * twMono 1 1 5 0 t + (-5 : ℝ) * twMono 1 0 4 0 t)
    (twAdm_twMono (a := 2) (b := 0) (c := 5) (d := 0) (by norm_num))
    (fun t ht => hasDerivAt_twMono_2050 ht) hs ((a1.add a2).mellinConvergent hs)
  rw [twM_add a1 a2 hs, twM_const_mul, twM_const_mul, twMono_zero_eq, twMono_zero_eq, t5fA_eq] at hi
  have hA := t5A_pole hs
  have hM := twM_besselIK_pole (a := 2) (n := 4) (by norm_num) hs
  have e5 : ((4 + 1).factorial : ℂ) = 120 := by norm_num [Nat.factorial]
  rw [e5] at hM
  have hE : s * (120 * Complex.exp (twKap * s) / s ^ (4 + 2))
      = 5 * (24 * Complex.exp (twKap * s) / s ^ 5) := by
    field_simp
    ring
  push_cast at hi
  have hA' : twM (fun t : ℝ => besselI0 t * besselK0 t ^ 4) s
      = t5Ar s + 24 * Complex.exp (twKap * s) / s ^ 5 := hA
  have hM' : twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 5) s
      = t5Mr s + 120 * Complex.exp (twKap * s) / s ^ (4 + 2) := hM
  linear_combination (-1 : ℂ) * hi - 5 * hA' + s * hM' + hE

/-- **`Ar(0) = R₅,₁`.** -/
theorem t5Ar_zero : t5Ar 0 = ((R51 : ℝ) : ℂ) := by
  have hQ := twAdm_twMono_1150
  have hMr : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 5 - twLg t ^ 5) :=
    twAdm_besselIK_sub_twLg (a := 2) (n := 4) (by norm_num)
  have z2 : (-2 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have z1 : (-1 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have c1 : ContinuousAt t5Ar 0 := (t5Adm_regA.differentiableAt z2).continuousAt
  have c2 : ContinuousAt (twM (twMono 1 1 5 0)) 0 := (hQ.differentiableAt z1).continuousAt
  have c3 : ContinuousAt t5Mr 0 := (hMr.differentiableAt z2).continuousAt
  have hΦ : ContinuousAt
      (fun z : ℂ => 5 * t5Ar z - 7 * twM (twMono 1 1 5 0) z - z * t5Mr z) 0 :=
    ((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).sub (continuousAt_id.mul c3)
  have ht1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Complex.ofReal_zero] at h
  have ht2 := hΦ.tendsto.comp ht1
  have ht3 : Tendsto ((fun z : ℂ => 5 * t5Ar z - 7 * twM (twMono 1 1 5 0) z - z * t5Mr z)
      ∘ fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < ((x : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hx
    have h := five_t5Ar_eq hx0
    show (0 : ℂ) = 5 * t5Ar (x : ℂ) - 7 * twM (twMono 1 1 5 0) (x : ℂ) - (x : ℂ) * t5Mr (x : ℂ)
    linear_combination -h
  have h0 := tendsto_nhds_unique ht2 ht3
  have hint : (∫ t in Set.Ioi (0 : ℝ), twMono 1 1 5 0 t / t)
      = ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselI1 t * besselK0 t ^ 5 := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    show twMono 1 1 5 0 t / t = besselI0 t * besselI1 t * besselK0 t ^ 5
    rw [div_eq_iff ht0.ne']
    unfold twMono
    ring
  have hQ0 := twM_zero (twMono 1 1 5 0)
  rw [hint] at hQ0
  simp only [zero_mul, sub_zero] at h0
  rw [hQ0] at h0
  unfold R51
  push_cast
  linear_combination (1 / 5 : ℂ) * h0

/-! ## The quadratic relation -/

/-- `IKM(0,5;1) = ∫₀^∞ K₀⁵ t dt`. -/
noncomputable def ikm05_1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 5 * t

/-- `IKM(0,5;3) = ∫₀^∞ K₀⁵ t³ dt`. -/
noncomputable def ikm05_3 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 5 * t ^ 3

/-- `IKM(1,4;1) = ∫₀^∞ I₀ K₀⁴ t dt`. -/
noncomputable def ikm14_1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselK0 t ^ 4 * t

/-- `IKM(1,4;3) = ∫₀^∞ I₀ K₀⁴ t³ dt`. -/
noncomputable def ikm14_3 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t * besselK0 t ^ 4 * t ^ 3

/-- `twM g 4 = ∫₀^∞ g(t) t³ dt`. -/
theorem t5twM_four (g : ℝ → ℝ) : twM g 4 = ((∫ t in Set.Ioi (0 : ℝ), g t * t ^ 3 : ℝ) : ℂ) := by
  have h := twM_nat g 3
  have e : ((3 : ℕ) : ℂ) + 1 = 4 := by norm_num
  rw [e] at h
  exact h

theorem t5A_two : t5A 2 = ((ikm14_1 : ℝ) : ℂ) := twM_two _

theorem t5A_four : t5A 4 = ((ikm14_3 : ℝ) : ℂ) := t5twM_four _

theorem t5B_two : t5B 2 = ((ikm05_1 : ℝ) : ℂ) := twM_two _

theorem t5B_four : t5B 4 = ((ikm05_3 : ℝ) : ℂ) := t5twM_four _

/-- **The quadratic relation for five Bessel factors**:
`120 R₅,₁ = 104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3))`. -/
theorem r51_eq_quad :
    120 * R51 = 104 * ikm14_1 * ikm05_1 - 225 * (ikm14_3 * ikm05_1 + ikm14_1 * ikm05_3) := by
  have h := t5_quad_abstract t5Hyp_bessel
  rw [t5Ar_zero, t5A_two, t5A_four, t5B_two, t5B_four] at h
  have h2 : ((120 * R51 : ℝ) : ℂ)
      = ((104 * ikm14_1 * ikm05_1 - 225 * (ikm14_3 * ikm05_1 + ikm14_1 * ikm05_3) : ℝ) : ℂ) := by
    push_cast
    exact h
  exact Complex.ofReal_injective h2

/-- **`m(1 + x₁ + x₂ + x₃ + x₄)` as a quadratic form in four moments of five Bessel functions**:
`μ₅ = (1/(4π⁴)) (104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3)))`. -/
theorem mu5_eq_quad :
    mu5 = 1 / (4 * π ^ 4)
      * (104 * ikm14_1 * ikm05_1 - 225 * (ikm14_3 * ikm05_1 + ikm14_1 * ikm05_3)) := by
  have h1 : mu5 = 30 / π ^ 4 * R51 := rungA
  have hR : R51
      = (104 * ikm14_1 * ikm05_1 - 225 * (ikm14_3 * ikm05_1 + ikm14_1 * ikm05_3)) / 120 := by
    have h2 := r51_eq_quad
    linarith
  rw [h1, hR]
  ring

end Tower.RV5
