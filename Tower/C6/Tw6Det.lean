import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.RV6.BPAsm
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder
import Tower.C6.TwPole
import Tower.C6.Tw6Max
import Tower.C6.Tw6Ladder

/-!
# The six-Bessel determinant formula of Broadhurst and Mellit

With the Bessel moments `IKM(a, b; n) = ∫₀^∞ I₀(t)^a K₀(t)^b tⁿ dt` (`ikm06_1`, `ikm06_3`, `ikm24_1`, `ikm24_3`) and

`detN6 = IKM(0,6;1) · IKM(2,4;3) - IKM(0,6;3) · IKM(2,4;1)`,

this file proves

* **`r62_eq_det : R₆,₂ = (16/5) detN6`**, the quadratic relation for six Bessel factors, by the Casoratian route:
  the Mellin transforms `t6A`, `t6B` of `I₀² K₀⁴`, `K₀⁶` satisfy `T6Hyp` (**`t6Hyp_bessel`**: the recurrence from
  `Tw6Ladder.lean`, the poles from `TwPole.lean`), the regular part of `t6A` at `0` is `R₆,₂` (`t6Ar_zero`: the
  Wronskian integration by parts `θ(I₀³K₀⁵) = 8 t I₀²I₁K₀⁵ - 5 I₀²K₀⁴` continued to `s = 0`), and `t6_det_abstract`
  (`Tw6Max.lean`) is the relation;
* **`bm6_det : detN6 = 27/(4π²) · L(f, 5)`**, from `r62_eq_det`, `rungA : μ₆ = (30/π⁴) R₆,₂` and
  `rv6 : μ₆ = (648/π⁶) L(f, 5)` of part 1.  This is the determinant formula conjectured by Broadhurst and Mellit for
  six Bessel functions (D. Broadhurst, arXiv:1604.03057, (114); listed as open in Y. Zhou, arXiv:1801.05555v3, §6.2),
  with `f = (η(τ)η(2τ)η(3τ)η(6τ))²` the cusp form of weight `4` and level `6`.

No hypotheses; nothing is cited.
-/

namespace Tower.C6

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1 R62 mu6 Lf5)

/-! ## The four functions of `T6Hyp` -/

/-- `A(s) = ∫₀^∞ I₀(t)² K₀(t)⁴ t^{s-1} dt`. -/
noncomputable def t6A (s : ℂ) : ℂ := twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4) s

/-- `B(s) = ∫₀^∞ K₀(t)⁶ t^{s-1} dt`. -/
noncomputable def t6B (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 6) s

/-- The regular part of `t6A` at `0`: the Mellin transform of `I₀² K₀⁴ - twLg⁴`. -/
noncomputable def t6Ar (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 - twLg t ^ 4) s

/-- The regular part of `t6B` at `0`: the Mellin transform of `K₀⁶ - twLg⁶`. -/
noncomputable def t6Br (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 6 - twLg t ^ 6) s

theorem t6Adm_fA : TwAdm 0 (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4) :=
  twAdm_besselIK (by norm_num)

theorem t6fB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 6) = fun t : ℝ => besselK0 t ^ 6 := by
  funext t
  rw [pow_zero, one_mul]

theorem t6Adm_fB : TwAdm 0 (fun t : ℝ => besselK0 t ^ 6) := by
  have h := twAdm_besselIK (a := 0) (c := 6) (by norm_num)
  rwa [t6fB_eq] at h

theorem t6Adm_regA : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 - twLg t ^ 4) :=
  twAdm_besselIK_sub_twLg (a := 2) (n := 3) (by norm_num)

theorem t6regB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 6 - twLg t ^ 6)
    = fun t : ℝ => besselK0 t ^ 6 - twLg t ^ 6 := by
  funext t
  rw [pow_zero, one_mul]

theorem t6Adm_regB : TwAdm (-2) (fun t : ℝ => besselK0 t ^ 6 - twLg t ^ 6) := by
  have h := twAdm_besselIK_sub_twLg (a := 0) (n := 5) (by norm_num)
  rwa [t6regB_eq] at h

/-- `A(s) = Ar(s) + 4! e^{a₀ s}/s⁵` for `Re s > 0`. -/
theorem t6A_pole {s : ℂ} (hs : 0 < s.re) :
    t6A s = t6Ar s + 24 * Complex.exp (twKap * s) / s ^ 5 := by
  have h := twM_besselIK_pole (a := 2) (n := 3) (by norm_num) hs
  have e : ((3 + 1).factorial : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [e] at h
  exact h

/-- `B(s) = Br(s) + 6! e^{a₀ s}/s⁷` for `Re s > 0`. -/
theorem t6B_pole {s : ℂ} (hs : 0 < s.re) :
    t6B s = t6Br s + 720 * Complex.exp (twKap * s) / s ^ 7 := by
  have h := twM_besselIK_pole (a := 0) (n := 5) (by norm_num) hs
  have e : ((5 + 1).factorial : ℂ) = 720 := by norm_num [Nat.factorial]
  rw [e, t6fB_eq, t6regB_eq] at h
  exact h

theorem t6EA0_eq : t6EA0 = fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4 := by
  funext t
  unfold t6EA0 twMono
  ring

theorem t6EB0_eq : t6EB0 = fun t : ℝ => besselK0 t ^ 6 := by
  funext t
  unfold t6EB0 twMono
  ring

/-- The Mellin recurrence of `t6A`. -/
theorem t6Rec_t6A {s : ℂ} (hs : 0 < s.re) :
    t6Rec s (t6A s) (t6A (s + 2)) (t6A (s + 4)) (t6A (s + 6)) = 0 := by
  have h := t6Rec_t6EA0 hs
  rw [t6EA0_eq] at h
  exact h

/-- The Mellin recurrence of `t6B`. -/
theorem t6Rec_t6B {s : ℂ} (hs : 0 < s.re) :
    t6Rec s (t6B s) (t6B (s + 2)) (t6B (s + 4)) (t6B (s + 6)) = 0 := by
  have h := t6Rec_t6EB0 hs
  rw [t6EB0_eq] at h
  exact h

/-- **The Mellin transforms of `I₀² K₀⁴` and `K₀⁶` satisfy the hypotheses of `Tw6Max.lean`.** -/
theorem t6Hyp_bessel : T6Hyp t6A t6B t6Ar t6Br (twKap : ℂ) where
  diffA := t6Adm_fA.differentiableOn
  diffB := t6Adm_fB.differentiableOn
  bddA := t6Adm_fA.bdd_strip
  bddB := t6Adm_fB.bdd_strip
  recA := fun _ hs => t6Rec_t6A hs
  recB := fun _ hs => t6Rec_t6B hs
  diffAr := t6Adm_regA.differentiableOn
  diffBr := t6Adm_regB.differentiableOn
  poleA := fun _ hs => t6A_pole hs
  poleB := fun _ hs => t6B_pole hs

/-! ## The regularised moment: `Ar(0) = R₆,₂` -/

/-- `θ (I₀³ K₀⁵) = 8 t I₀² I₁ K₀⁵ - 5 I₀² K₀⁴`: the monomial rule and the Wronskian. -/
theorem hasDerivAt_twMono_3050 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twMono 3 0 5 0)
      (((8 : ℝ) * twMono 2 1 5 0 t + (-5 : ℝ) * twMono 2 0 4 0 t) / t) t := by
  have m : HasDerivAt (twMono 3 0 5 0)
      ((((3 : ℕ) : ℝ) * twMono 2 1 5 0 t + ((0 : ℕ) : ℝ) * t ^ 2 * twMono 4 0 5 0 t
        - ((5 : ℕ) : ℝ) * twMono 3 0 4 1 t - ((0 : ℕ) : ℝ) * t ^ 2 * twMono 3 0 6 0 t) / t) t :=
    hasDerivAt_twMono 3 0 5 0 ht
  refine m.congr_deriv ?_
  have hw := Tower.RV6.wronskian ht
  have hw' : t * (besselI0 t * besselK1 t) = 1 - t * (besselI1 t * besselK0 t) := by
    have h1 : t * (besselI0 t * besselK1 t + besselI1 t * besselK0 t) = 1 := by
      rw [hw, mul_one_div, div_self ht.ne']
    linarith
  have e : twMono 3 0 4 1 t = twMono 2 0 4 0 t - twMono 2 1 5 0 t := by
    unfold twMono
    linear_combination (besselI0 t ^ 2 * besselK0 t ^ 4) * hw'
  rw [e]
  ring

/-- `t I₀² I₁ K₀⁵` is admissible of order `-1`. -/
theorem twAdm_twMono_2150 : TwAdm (-1) (twMono 2 1 5 0) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (2 + 1)) (C' := 8 ^ 1 * 2 ^ 5 * 16 ^ 0) (k := 1) (m := 5)
    (continuousOn_twMono 2 1 5 0) (by rw [Nat.cast_one]) (fun t ht ht1 => ?_) (fun t ht => ?_)
  · rw [abs_of_nonneg (twMono_nonneg 2 1 5 0 ht)]
    have h1 := twMono_le_small 2 1 5 0 ht ht1
    rw [mul_assoc] at h1
    exact h1
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMono_nonneg 2 1 5 0 ht0)]
    exact twMono_le_exp (by norm_num) ht

/-- The regular part of the Mellin transform of `I₀³ K₀⁵`. -/
noncomputable def t6Mr (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 5 - twLg t ^ 5) s

/-- For `Re s > 0`: `5 Ar(s) = 8 Q(s) + s Mr(s)`, `Q` the Mellin transform of `t I₀² I₁ K₀⁵`. -/
theorem five_t6Ar_eq {s : ℂ} (hs : 0 < s.re) :
    5 * t6Ar s = 8 * twM (twMono 2 1 5 0) s + s * t6Mr s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have a1 : TwAdm 0 (fun t : ℝ => (8 : ℝ) * twMono 2 1 5 0 t) :=
    (twAdm_twMono (a := 2) (b := 1) (c := 5) (d := 0) (by norm_num)).const_mul 8
  have a2 : TwAdm 0 (fun t : ℝ => (-5 : ℝ) * twMono 2 0 4 0 t) :=
    (twAdm_twMono (a := 2) (b := 0) (c := 4) (d := 0) (by norm_num)).const_mul (-5)
  have hi := twM_ibp (g1 := fun t => (8 : ℝ) * twMono 2 1 5 0 t + (-5 : ℝ) * twMono 2 0 4 0 t)
    (twAdm_twMono (a := 3) (b := 0) (c := 5) (d := 0) (by norm_num))
    (fun t ht => hasDerivAt_twMono_3050 ht) hs ((a1.add a2).mellinConvergent hs)
  rw [twM_add a1 a2 hs, twM_const_mul, twM_const_mul, twMono_zero_eq, twMono_zero_eq] at hi
  have hA := t6A_pole hs
  have hM := twM_besselIK_pole (a := 3) (n := 4) (by norm_num) hs
  have e5 : ((4 + 1).factorial : ℂ) = 120 := by norm_num [Nat.factorial]
  rw [e5] at hM
  have hE : s * (120 * Complex.exp (twKap * s) / s ^ (4 + 2))
      = 5 * (24 * Complex.exp (twKap * s) / s ^ 5) := by
    field_simp
    ring
  push_cast at hi
  have hA' : twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 4) s
      = t6Ar s + 24 * Complex.exp (twKap * s) / s ^ 5 := hA
  have hM' : twM (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 5) s
      = t6Mr s + 120 * Complex.exp (twKap * s) / s ^ (4 + 2) := hM
  linear_combination (-1 : ℂ) * hi - 5 * hA' + s * hM' + hE

/-- **`Ar(0) = R₆,₂`.** -/
theorem t6Ar_zero : t6Ar 0 = ((R62 : ℝ) : ℂ) := by
  have hQ := twAdm_twMono_2150
  have hMr : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 5 - twLg t ^ 5) :=
    twAdm_besselIK_sub_twLg (a := 3) (n := 4) (by norm_num)
  have z2 : (-2 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have z1 : (-1 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have c1 : ContinuousAt t6Ar 0 := (t6Adm_regA.differentiableAt z2).continuousAt
  have c2 : ContinuousAt (twM (twMono 2 1 5 0)) 0 := (hQ.differentiableAt z1).continuousAt
  have c3 : ContinuousAt t6Mr 0 := (hMr.differentiableAt z2).continuousAt
  have hΦ : ContinuousAt
      (fun z : ℂ => 5 * t6Ar z - 8 * twM (twMono 2 1 5 0) z - z * t6Mr z) 0 :=
    ((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).sub (continuousAt_id.mul c3)
  have ht1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Complex.ofReal_zero] at h
  have ht2 := hΦ.tendsto.comp ht1
  have ht3 : Tendsto ((fun z : ℂ => 5 * t6Ar z - 8 * twM (twMono 2 1 5 0) z - z * t6Mr z)
      ∘ fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < ((x : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hx
    have h := five_t6Ar_eq hx0
    show (0 : ℂ) = 5 * t6Ar (x : ℂ) - 8 * twM (twMono 2 1 5 0) (x : ℂ) - (x : ℂ) * t6Mr (x : ℂ)
    linear_combination -h
  have h0 := tendsto_nhds_unique ht2 ht3
  have hint : (∫ t in Set.Ioi (0 : ℝ), twMono 2 1 5 0 t / t)
      = ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 5 := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    show twMono 2 1 5 0 t / t = besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 5
    rw [div_eq_iff ht0.ne']
    unfold twMono
    ring
  have hQ0 := twM_zero (twMono 2 1 5 0)
  rw [hint] at hQ0
  simp only [zero_mul, sub_zero] at h0
  rw [hQ0] at h0
  unfold R62
  push_cast
  linear_combination (1 / 5 : ℂ) * h0

/-! ## The determinant -/

/-- `IKM(0,6;1) = ∫₀^∞ K₀⁶ t dt`. -/
noncomputable def ikm06_1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 6 * t

/-- `IKM(0,6;3) = ∫₀^∞ K₀⁶ t³ dt`. -/
noncomputable def ikm06_3 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 6 * t ^ 3

/-- `IKM(2,4;1) = ∫₀^∞ I₀² K₀⁴ t dt`. -/
noncomputable def ikm24_1 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 4 * t

/-- `IKM(2,4;3) = ∫₀^∞ I₀² K₀⁴ t³ dt`. -/
noncomputable def ikm24_3 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 4 * t ^ 3

/-- The determinant of Broadhurst and Mellit for six Bessel functions:
`IKM(0,6;1) IKM(2,4;3) - IKM(0,6;3) IKM(2,4;1)`. -/
noncomputable def detN6 : ℝ := ikm06_1 * ikm24_3 - ikm06_3 * ikm24_1

/-- `twM g 4 = ∫₀^∞ g(t) t³ dt`. -/
theorem twM_four (g : ℝ → ℝ) : twM g 4 = ((∫ t in Set.Ioi (0 : ℝ), g t * t ^ 3 : ℝ) : ℂ) := by
  have h := twM_nat g 3
  have e : ((3 : ℕ) : ℂ) + 1 = 4 := by norm_num
  rw [e] at h
  exact h

theorem t6A_two : t6A 2 = ((ikm24_1 : ℝ) : ℂ) := twM_two _

theorem t6A_four : t6A 4 = ((ikm24_3 : ℝ) : ℂ) := twM_four _

theorem t6B_two : t6B 2 = ((ikm06_1 : ℝ) : ℂ) := twM_two _

theorem t6B_four : t6B 4 = ((ikm06_3 : ℝ) : ℂ) := twM_four _

/-- **The quadratic relation for six Bessel factors: `R₆,₂ = (16/5) detN6`.** -/
theorem r62_eq_det : R62 = 16 / 5 * detN6 := by
  have h := t6_det_abstract t6Hyp_bessel
  rw [t6Ar_zero, t6A_two, t6A_four, t6B_two, t6B_four] at h
  have h2 : ((R62 : ℝ) : ℂ) = ((16 / 5 * (ikm06_1 * ikm24_3 - ikm06_3 * ikm24_1) : ℝ) : ℂ) := by
    push_cast
    exact h
  unfold detN6
  exact Complex.ofReal_injective h2

/-- Arithmetic: from `m = (30/π⁴) R`, `m = (648/π⁶) L` and `R = (16/5) d` follows `d = 27/(4π²) L`. -/
theorem det_of_three {m R L d : ℝ} (h1 : m = 30 / π ^ 4 * R) (h2 : m = 648 / π ^ 6 * L)
    (h3 : R = 16 / 5 * d) : d = 27 / (4 * π ^ 2) * L := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have h : 30 / π ^ 4 * (16 / 5 * d) = 648 / π ^ 6 * L := by
    rw [← h3, ← h1, h2]
  have e1 : 30 / π ^ 4 * (16 / 5 * d) = 96 * d / π ^ 4 := by ring
  have e2 : 648 / π ^ 6 * L = (648 * L / π ^ 2) / π ^ 4 := by
    rw [div_div, ← pow_add]
    ring
  rw [e1, e2, div_left_inj₀ (pow_ne_zero 4 hp)] at h
  rw [eq_div_iff (pow_ne_zero 2 hp)] at h
  have e3 : 27 / (4 * π ^ 2) * L = (27 * L / 4) / π ^ 2 := by
    rw [div_div]
    ring
  rw [e3, eq_div_iff (pow_ne_zero 2 hp)]
  linarith

/-- **The six-Bessel determinant formula of Broadhurst and Mellit**:
`IKM(0,6;1) IKM(2,4;3) - IKM(0,6;3) IKM(2,4;1) = 27/(4π²) · L(f, 5)`. -/
theorem bm6_det : detN6 = 27 / (4 * π ^ 2) * Lf5 := by
  have h1 : mu6 = 30 / π ^ 4 * R62 := Tower.RV6.rungA
  exact det_of_three h1 Tower.RV6.rv6 r62_eq_det

end Tower.C6
