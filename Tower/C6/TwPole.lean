import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.Defs
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder

/-!
# The Casoratian route to `RungR2`: the poles at `s = 0` and the regularised moment

For `9a + 8 ≤ 7(n+1)` the function `I₀^a K₀^{n+1}` is admissible (`twAdm_besselIK`), and so is its *regular part*

`I₀(t)^a K₀(t)^{n+1} - twLg(t)^{n+1}`,  of order `-2`  (`twAdm_besselIK_sub_twLg`),

by `abs_besselIK_sub_twLg_le` (`TwBessel.lean`).  Hence (`twM_besselIK_pole`), for `Re s > 0`,

`∫₀^∞ I₀^a K₀^{n+1} t^{s-1} dt = Reg(s) + (n+1)! e^{a₀ s}/s^{n+2}`,

with `Reg` the Mellin transform of the regular part, complex differentiable on `Re s > -2`.

**The regularised moment.**  `twAr`, `twBr` are the regular parts for `I₀² K₀⁶` and `K₀⁸`.  The value
`twAr 0 = R₈,₂` (`twAr_zero`) is the Wronskian integration by parts continued to `s = 0`:
`θ(I₀³ K₀⁷) = 10 t I₀² I₁ K₀⁷ - 7 I₀² K₀⁶` (`hasDerivAt_twMono_3070`) gives, for `Re s > 0`,
`10 Q(s) - 7 A(s) = -s M(s)` with `Q`, `M` the transforms of `t I₀² I₁ K₀⁷`, `I₀³ K₀⁷`; the poles `7·720/s⁷` and
`s·5040/s⁸` cancel, so `7 Ar(s) = 10 Q(s) + s Mr(s)` (`seven_twAr_eq`), and all three functions are continuous
at `0`, where `Q(0) = ∫₀^∞ I₀² I₁ K₀⁷ dt = (7/10) R₈,₂`.
-/

namespace Tower.C6

open Real MeasureTheory Filter Topology
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)

/-! ## Regular parts and poles -/

theorem twMono_zero_eq (a c : ℕ) :
    twMono a 0 c 0 = fun t : ℝ => besselI0 t ^ a * besselK0 t ^ c := by
  funext t
  unfold twMono
  rw [pow_zero, pow_zero, mul_one, mul_one]

/-- `I₀^a K₀^c` is admissible when `9a + 8 ≤ 7c`. -/
theorem twAdm_besselIK {a c : ℕ} (h : 9 * a + 8 ≤ 7 * c) :
    TwAdm 0 (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ c) := by
  rw [← twMono_zero_eq]
  exact twAdm_twMono (by omega)

/-- The regular part `I₀^a K₀^{n+1} - twLg^{n+1}` is admissible of order `-2`. -/
theorem twAdm_besselIK_sub_twLg {a n : ℕ} (h : 9 * a + 8 ≤ 7 * (n + 1)) :
    TwAdm (-2) (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) := by
  have h1 := twAdm_besselIK h
  have h2 := twAdm_twLg_pow n
  refine ⟨h1.cont.sub h2.cont, h1.top.sub h2.top, fun b hb => ?_⟩
  exact isBigO_nhdsGT_of_bound (C := (a : ℝ) * Real.exp 1 ^ a + ((n + 1 : ℕ) : ℝ)) (k := 2)
    (m := n + 1 + 1) (fun t ht ht1 => abs_besselIK_sub_twLg_le a (n + 1) ht ht1)
    (by rw [Nat.cast_ofNat]; exact hb)

/-- **The pole at `s = 0`.**  For `Re s > 0`:
`∫ I₀^a K₀^{n+1} t^{s-1} dt = (regular part)(s) + (n+1)! e^{a₀ s}/s^{n+2}`. -/
theorem twM_besselIK_pole {a n : ℕ} (h : 9 * a + 8 ≤ 7 * (n + 1)) {s : ℂ} (hs : 0 < s.re) :
    twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1)) s
      = twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) s
        + ((n + 1).factorial : ℂ) * Complex.exp (twKap * s) / s ^ (n + 2) := by
  have h1 : TwAdm 0 (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) :=
    (twAdm_besselIK_sub_twLg h).mono (by norm_num)
  have h2 := twAdm_twLg_pow n
  have e : (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1))
      = fun t : ℝ => (besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1))
          + twLg t ^ (n + 1) := by
    funext t
    ring
  calc twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1)) s
      = twM (fun t : ℝ => (besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1))
          + twLg t ^ (n + 1)) s := by rw [← e]
    _ = twM (fun t : ℝ => besselI0 t ^ a * besselK0 t ^ (n + 1) - twLg t ^ (n + 1)) s
          + twM (fun t : ℝ => twLg t ^ (n + 1)) s := twM_add h1 h2 hs
    _ = _ := by rw [twM_twLg_pow n hs]

/-! ## The four functions of `TwHyp` -/

/-- `A(s) = ∫₀^∞ I₀(t)² K₀(t)⁶ t^{s-1} dt`. -/
noncomputable def twA (s : ℂ) : ℂ := twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6) s

/-- `B(s) = ∫₀^∞ K₀(t)⁸ t^{s-1} dt`. -/
noncomputable def twB (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 8) s

/-- The regular part of `A` at `0`: the Mellin transform of `I₀² K₀⁶ - twLg⁶`. -/
noncomputable def twAr (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 - twLg t ^ 6) s

/-- The regular part of `B` at `0`: the Mellin transform of `K₀⁸ - twLg⁸`. -/
noncomputable def twBr (s : ℂ) : ℂ := twM (fun t : ℝ => besselK0 t ^ 8 - twLg t ^ 8) s

theorem twAdm_fA : TwAdm 0 (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6) :=
  twAdm_besselIK (by norm_num)

theorem fB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 8) = fun t : ℝ => besselK0 t ^ 8 := by
  funext t
  rw [pow_zero, one_mul]

theorem twAdm_fB : TwAdm 0 (fun t : ℝ => besselK0 t ^ 8) := by
  have h := twAdm_besselIK (a := 0) (c := 8) (by norm_num)
  rwa [fB_eq] at h

theorem twAdm_regA : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 - twLg t ^ 6) :=
  twAdm_besselIK_sub_twLg (a := 2) (n := 5) (by norm_num)

theorem regB_eq : (fun t : ℝ => besselI0 t ^ 0 * besselK0 t ^ 8 - twLg t ^ 8)
    = fun t : ℝ => besselK0 t ^ 8 - twLg t ^ 8 := by
  funext t
  rw [pow_zero, one_mul]

theorem twAdm_regB : TwAdm (-2) (fun t : ℝ => besselK0 t ^ 8 - twLg t ^ 8) := by
  have h := twAdm_besselIK_sub_twLg (a := 0) (n := 7) (by norm_num)
  rwa [regB_eq] at h

/-- `A(s) = Ar(s) + 6! e^{a₀ s}/s⁷` for `Re s > 0`. -/
theorem twA_pole {s : ℂ} (hs : 0 < s.re) :
    twA s = twAr s + 720 * Complex.exp (twKap * s) / s ^ 7 := by
  have h := twM_besselIK_pole (a := 2) (n := 5) (by norm_num) hs
  have e : ((5 + 1).factorial : ℂ) = 720 := by norm_num [Nat.factorial]
  rw [e] at h
  exact h

/-- `B(s) = Br(s) + 8! e^{a₀ s}/s⁹` for `Re s > 0`. -/
theorem twB_pole {s : ℂ} (hs : 0 < s.re) :
    twB s = twBr s + 40320 * Complex.exp (twKap * s) / s ^ 9 := by
  have h := twM_besselIK_pole (a := 0) (n := 7) (by norm_num) hs
  have e : ((7 + 1).factorial : ℂ) = 40320 := by norm_num [Nat.factorial]
  rw [e, fB_eq, regB_eq] at h
  exact h

theorem twEA0_eq : twEA0 = fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6 := by
  funext t
  unfold twEA0 twMono
  ring

theorem twEB0_eq : twEB0 = fun t : ℝ => besselK0 t ^ 8 := by
  funext t
  unfold twEB0 twMono
  ring

/-- The Mellin recurrence of `A`. -/
theorem twRec_twA {s : ℂ} (hs : 0 < s.re) :
    twRec s (twA s) (twA (s + 2)) (twA (s + 4)) (twA (s + 6)) (twA (s + 8)) = 0 := by
  have h := twRec_twEA0 hs
  rw [twEA0_eq] at h
  exact h

/-- The Mellin recurrence of `B`. -/
theorem twRec_twB {s : ℂ} (hs : 0 < s.re) :
    twRec s (twB s) (twB (s + 2)) (twB (s + 4)) (twB (s + 6)) (twB (s + 8)) = 0 := by
  have h := twRec_twEB0 hs
  rw [twEB0_eq] at h
  exact h

/-! ## The moments `m₁₁, …, m₂₂` as values of the Mellin transforms -/

/-- `twM g 2 = ∫₀^∞ g(t) t dt`. -/
theorem twM_two (g : ℝ → ℝ) : twM g 2 = ((∫ t in Set.Ioi (0 : ℝ), g t * t : ℝ) : ℂ) := by
  have h := twM_nat g 1
  have e : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
  rw [e] at h
  rw [h]
  simp only [pow_one]

/-- `twM g 4 - 2 · twM g 6 = ∫₀^∞ g(t) t³ (1 - 2t²) dt`. -/
theorem twM_four_sub_six {g : ℝ → ℝ} (hg : TwAdm 0 g) :
    twM g 4 - 2 * twM g 6
      = ((∫ t in Set.Ioi (0 : ℝ), g t * (t ^ 3 * (1 - 2 * t ^ 2)) : ℝ) : ℂ) := by
  have c4 : MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) 4 :=
    hg.mellinConvergent (by norm_num)
  have c6 : MellinConvergent (fun t : ℝ => ((g t : ℝ) : ℂ)) 6 :=
    hg.mellinConvergent (by norm_num)
  have i4 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((4 : ℂ) - 1) * ((g t : ℝ) : ℂ)) (Set.Ioi 0) := c4
  have i6 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((6 : ℂ) - 1) * ((g t : ℝ) : ℂ)) (Set.Ioi 0) := c6
  have e : twM g 4 - 2 * twM g 6
      = ∫ t in Set.Ioi (0 : ℝ), ((t : ℂ) ^ ((4 : ℂ) - 1) * ((g t : ℝ) : ℂ)
          - 2 * ((t : ℂ) ^ ((6 : ℂ) - 1) * ((g t : ℝ) : ℂ))) := by
    rw [integral_sub i4 (i6.const_mul 2), integral_const_mul]
    rfl
  rw [e, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  have e4 : (4 : ℂ) - 1 = ((3 : ℕ) : ℂ) := by norm_num
  have e6 : (6 : ℂ) - 1 = ((5 : ℕ) : ℂ) := by norm_num
  show (t : ℂ) ^ ((4 : ℂ) - 1) * ((g t : ℝ) : ℂ) - 2 * ((t : ℂ) ^ ((6 : ℂ) - 1) * ((g t : ℝ) : ℂ))
    = ((g t * (t ^ 3 * (1 - 2 * t ^ 2)) : ℝ) : ℂ)
  rw [e4, e6, Complex.cpow_natCast, Complex.cpow_natCast]
  push_cast
  ring

/-! ## The regularised moment: `Ar(0) = R₈,₂` -/

/-- `θ (I₀³ K₀⁷) = 10 t I₀² I₁ K₀⁷ - 7 I₀² K₀⁶`: the monomial rule and the Wronskian
`I₀ K₁ + I₁ K₀ = 1/t`. -/
theorem hasDerivAt_twMono_3070 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twMono 3 0 7 0)
      (((10 : ℝ) * twMono 2 1 7 0 t + (-7 : ℝ) * twMono 2 0 6 0 t) / t) t := by
  have m : HasDerivAt (twMono 3 0 7 0)
      ((((3 : ℕ) : ℝ) * twMono 2 1 7 0 t + ((0 : ℕ) : ℝ) * t ^ 2 * twMono 4 0 7 0 t
        - ((7 : ℕ) : ℝ) * twMono 3 0 6 1 t - ((0 : ℕ) : ℝ) * t ^ 2 * twMono 3 0 8 0 t) / t) t :=
    hasDerivAt_twMono 3 0 7 0 ht
  refine m.congr_deriv ?_
  have hw := Tower.RV6.wronskian ht
  have hw' : t * (besselI0 t * besselK1 t) = 1 - t * (besselI1 t * besselK0 t) := by
    have h1 : t * (besselI0 t * besselK1 t + besselI1 t * besselK0 t) = 1 := by
      rw [hw, mul_one_div, div_self ht.ne']
    linarith
  have e : twMono 3 0 6 1 t = twMono 2 0 6 0 t - twMono 2 1 7 0 t := by
    unfold twMono
    linear_combination (besselI0 t ^ 2 * besselK0 t ^ 6) * hw'
  rw [e]
  ring

/-- `t I₀² I₁ K₀⁷` is admissible of order `-1`. -/
theorem twAdm_twMono_2170 : TwAdm (-1) (twMono 2 1 7 0) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (2 + 1)) (C' := 8 ^ 1 * 2 ^ 7 * 16 ^ 0) (k := 1) (m := 7)
    (continuousOn_twMono 2 1 7 0) (by rw [Nat.cast_one]) (fun t ht ht1 => ?_) (fun t ht => ?_)
  · rw [abs_of_nonneg (twMono_nonneg 2 1 7 0 ht)]
    have h1 := twMono_le_small 2 1 7 0 ht ht1
    rw [mul_assoc] at h1
    exact h1
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMono_nonneg 2 1 7 0 ht0)]
    exact twMono_le_exp (by norm_num) ht

/-- The regular part of the Mellin transform of `I₀³ K₀⁷`. -/
noncomputable def twMr (s : ℂ) : ℂ :=
  twM (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 7 - twLg t ^ 7) s

/-- For `Re s > 0`: `7 Ar(s) = 10 Q(s) + s Mr(s)`, `Q` the Mellin transform of `t I₀² I₁ K₀⁷`. -/
theorem seven_twAr_eq {s : ℂ} (hs : 0 < s.re) :
    7 * twAr s = 10 * twM (twMono 2 1 7 0) s + s * twMr s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have a1 : TwAdm 0 (fun t : ℝ => (10 : ℝ) * twMono 2 1 7 0 t) :=
    (twAdm_twMono (a := 2) (b := 1) (c := 7) (d := 0) (by norm_num)).const_mul 10
  have a2 : TwAdm 0 (fun t : ℝ => (-7 : ℝ) * twMono 2 0 6 0 t) :=
    (twAdm_twMono (a := 2) (b := 0) (c := 6) (d := 0) (by norm_num)).const_mul (-7)
  have hi := twM_ibp (g1 := fun t => (10 : ℝ) * twMono 2 1 7 0 t + (-7 : ℝ) * twMono 2 0 6 0 t)
    (twAdm_twMono (a := 3) (b := 0) (c := 7) (d := 0) (by norm_num))
    (fun t ht => hasDerivAt_twMono_3070 ht) hs ((a1.add a2).mellinConvergent hs)
  rw [twM_add a1 a2 hs, twM_const_mul, twM_const_mul, twMono_zero_eq, twMono_zero_eq] at hi
  have hA := twA_pole hs
  have hM := twM_besselIK_pole (a := 3) (n := 6) (by norm_num) hs
  have e7 : ((6 + 1).factorial : ℂ) = 5040 := by norm_num [Nat.factorial]
  rw [e7] at hM
  have hE : s * (5040 * Complex.exp (twKap * s) / s ^ (6 + 2))
      = 7 * (720 * Complex.exp (twKap * s) / s ^ 7) := by
    field_simp
    ring
  push_cast at hi
  have hA' : twM (fun t : ℝ => besselI0 t ^ 2 * besselK0 t ^ 6) s
      = twAr s + 720 * Complex.exp (twKap * s) / s ^ 7 := hA
  have hM' : twM (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 7) s
      = twMr s + 5040 * Complex.exp (twKap * s) / s ^ (6 + 2) := hM
  linear_combination (-1 : ℂ) * hi - 7 * hA' + s * hM' + hE

/-- **`Ar(0) = R₈,₂`**: the regularised moment is the value at `0` of the regular part of `A`. -/
theorem twAr_zero : twAr 0 = ((R82 : ℝ) : ℂ) := by
  have hQ := twAdm_twMono_2170
  have hMr : TwAdm (-2) (fun t : ℝ => besselI0 t ^ 3 * besselK0 t ^ 7 - twLg t ^ 7) :=
    twAdm_besselIK_sub_twLg (a := 3) (n := 6) (by norm_num)
  have z2 : (-2 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have z1 : (-1 : ℝ) < (0 : ℂ).re := by
    rw [Complex.zero_re]
    norm_num
  have c1 : ContinuousAt twAr 0 := (twAdm_regA.differentiableAt z2).continuousAt
  have c2 : ContinuousAt (twM (twMono 2 1 7 0)) 0 := (hQ.differentiableAt z1).continuousAt
  have c3 : ContinuousAt twMr 0 := (hMr.differentiableAt z2).continuousAt
  have hΦ : ContinuousAt
      (fun z : ℂ => 7 * twAr z - 10 * twM (twMono 2 1 7 0) z - z * twMr z) 0 :=
    ((continuousAt_const.mul c1).sub (continuousAt_const.mul c2)).sub (continuousAt_id.mul c3)
  have ht1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Complex.ofReal_zero] at h
  have ht2 := hΦ.tendsto.comp ht1
  have ht3 : Tendsto ((fun z : ℂ => 7 * twAr z - 10 * twM (twMono 2 1 7 0) z - z * twMr z)
      ∘ fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (0 : ℝ) < ((x : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      exact hx
    have h := seven_twAr_eq hx0
    show (0 : ℂ) = 7 * twAr (x : ℂ) - 10 * twM (twMono 2 1 7 0) (x : ℂ) - (x : ℂ) * twMr (x : ℂ)
    linear_combination -h
  have h0 := tendsto_nhds_unique ht2 ht3
  have hint : (∫ t in Set.Ioi (0 : ℝ), twMono 2 1 7 0 t / t)
      = ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7 := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    show twMono 2 1 7 0 t / t = besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7
    rw [div_eq_iff ht0.ne']
    unfold twMono
    ring
  have hQ0 := twM_zero (twMono 2 1 7 0)
  rw [hint] at hQ0
  simp only [zero_mul, sub_zero] at h0
  rw [hQ0] at h0
  unfold R82
  push_cast
  linear_combination (1 / 7 : ℂ) * h0

end Tower.C6
