import Mathlib
import Tower.RV6.Defs
import Tower.RV6.LadderA2
import Tower.RV6.MellinU
import Tower.RV6.RungA2P
import Tower.RV6.PoleM
import Tower.RV6.RungA2M
import Tower.RV5.Defs
import Tower.RV5.LadderA2
import Tower.RV5.MellinU
import Tower.RV5.RungA2P

/-!
# Five steps: the declarations of `Tower/RV6/RungA2M.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (a0 abs_besselK0_exp_sub_le besselI0 besselIK_le_inv_pow
  besselIK_mul_exp_le_of_nonpos besselK0 besselK0_nonneg core_sub_pow_le exp_le_one_of_nonpos
  exp_mul_exp_of_add_eq integrableOn_pow_mul_exp_neg integrable_besselIK_exp
  integral_pow_mul_exp_neg mellM mellM_sub_pole_bounded poleD poleDneg shifted_pow_le)

/-- For `y ≥ 0`: `|K₀(e^{a₀-y})^{b'+2} - y^{b'+2}| ≤ D e^{-y/2}`, `D = poleD 0 b'`: the case of no factor
`I₀`, from the algebraic core `core_sub_pow_le` with `I = 1`. -/
theorem abs_besselK_sub_pow_le (b' : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1)
        - y ^ (b' + 1 + 1)| ≤ poleD 0 b' * Real.exp (-(1 / 2) * y) := by
  have ht : 0 < Real.exp (a0 - y) := Real.exp_pos _
  have hc : 0 < Real.exp a0 := Real.exp_pos _
  have htle : Real.exp (a0 - y) ≤ Real.exp a0 := Real.exp_le_exp.mpr (by linarith)
  have hM1 : (1 : ℝ) ≤ Real.exp (Real.exp a0) := Real.one_le_exp hc.le
  have hI' : (1 : ℝ) - 1 ≤ Real.exp (a0 - y) * Real.exp (Real.exp a0) := by
    rw [sub_self]
    exact mul_nonneg ht.le (Real.exp_pos _).le
  have hK0 : 0 ≤ besselK0 (Real.exp (a0 - y)) := besselK0_nonneg _
  have hKy := abs_besselK0_exp_sub_le y
  have hKP : besselK0 (Real.exp (a0 - y)) ≤ y + Real.exp a0 / 2 := by
    have h := (abs_le.mp hKy).2
    linarith
  have hyP : y ≤ y + Real.exp a0 / 2 := by linarith
  have hcore := core_sub_pow_le (I := (1 : ℝ))
    (K := besselK0 (Real.exp (a0 - y))) (y := y) (t := Real.exp (a0 - y))
    (P := y + Real.exp a0 / 2) (M := Real.exp (Real.exp a0))
    (G1 := ((b' + 1).factorial : ℝ) * (1 / (1 / 2 : ℝ)) ^ (b' + 1) * Real.exp (Real.exp a0 / 4))
    (G2 := ((b' + 1 + 1).factorial : ℝ) * (1 / (1 / 2 : ℝ)) ^ (b' + 1 + 1)
      * Real.exp (Real.exp a0 / 4))
    (E := Real.exp (1 / 2 * y)) 0 b' le_rfl hM1 hI' hK0 hKP hy hyP hKy ht.le
    (shifted_pow_le (b' + 1) hy) (shifted_pow_le (b' + 1 + 1) hy)
  have hTE : Real.exp (a0 - y) * Real.exp (1 / 2 * y)
      = Real.exp a0 * Real.exp (-(1 / 2) * y) := by
    have h1 : Real.exp (a0 - y) * Real.exp (1 / 2 * y) = Real.exp (a0 - 1 / 2 * y) :=
      exp_mul_exp_of_add_eq (by ring)
    have h2 : Real.exp a0 * Real.exp (-(1 / 2) * y) = Real.exp (a0 - 1 / 2 * y) :=
      exp_mul_exp_of_add_eq (by ring)
    rw [h1, h2]
  rw [hTE, one_pow, one_mul] at hcore
  rw [pow_zero, one_mul]
  refine le_trans hcore (le_of_eq ?_)
  unfold poleD
  push_cast
  ring

/-- The case of no factor `I₀` (`a = 0`, `b = b' + 2`) of `Tower.RV6.mellM_sub_pole_bounded`: the same proof,
with `abs_besselK_sub_pow_le` for the bound on `y ≥ 0`. -/
theorem mellK_sub_pole_bounded (b' : ℕ)
    (hab : ∀ t : ℝ, 0 < t →
      besselI0 t ^ 0 * besselK0 t ^ (b' + 1 + 1) ≤ (1 / t) ^ (b' + 1 + 1))
    (hint : ∀ s : ℝ, 0 < s → s ≤ 1 → Integrable (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ (b' + 1 + 1) * Real.exp (s * u))) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |Real.exp (-a0 * s) * mellM 0 (b' + 1 + 1) s
        - ((b' + 1 + 1).factorial : ℝ) / s ^ (b' + 1 + 1 + 1)| ≤ C := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hD1int : Integrable (fun y : ℝ => poleD 0 b' * Real.exp (-(1 / 2) * y))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hhalf) (poleD 0 b')
  have hD2int : Integrable (fun y : ℝ => poleDneg b' * Real.exp y)
      (volume.restrict (Set.Iic (0 : ℝ))) :=
    Integrable.const_mul (integrableOn_exp_Iic 0) (poleDneg b')
  refine ⟨(∫ y in Set.Ioi (0 : ℝ), poleD 0 b' * Real.exp (-(1 / 2) * y))
      + ∫ y in Set.Iic (0 : ℝ), poleDneg b' * Real.exp y, ?_⟩
  intro s hs0 hs1
  have hi0 := hint s hs0 hs1
  -- the reflection `u = a₀ - y`
  have hrefl : mellM 0 (b' + 1 + 1) s
      = ∫ y : ℝ, besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y)) :=
    (integral_sub_left_eq_self (fun u : ℝ =>
      besselI0 (Real.exp u) ^ 0 * besselK0 (Real.exp u) ^ (b' + 1 + 1) * Real.exp (s * u)) volume a0).symm
  have hfun : (fun y : ℝ => Real.exp (-a0 * s)
        * (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y))))
      = fun y : ℝ => besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)) := by
    funext y
    show Real.exp (-a0 * s)
        * (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y)))
      = besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
    have he : Real.exp (-a0 * s) * Real.exp (s * (a0 - y)) = Real.exp (-(s * y)) :=
      exp_mul_exp_of_add_eq (by ring)
    rw [← he]
    ring
  have hcm : ∫ y : ℝ, Real.exp (-a0 * s)
        * (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y)))
      = Real.exp (-a0 * s)
        * ∫ y : ℝ, besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y)) :=
    integral_const_mul (Real.exp (-a0 * s)) _
  have hmul : Real.exp (-a0 * s) * mellM 0 (b' + 1 + 1) s
      = ∫ y : ℝ, besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)) := by
    rw [hrefl, ← hcm, hfun]
  -- integrability
  have hi1 : Integrable (fun y : ℝ =>
      besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y))) :=
    hi0.comp_sub_left a0
  have hi2 : Integrable (fun y : ℝ => Real.exp (-a0 * s)
      * (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (s * (a0 - y)))) :=
    hi1.const_mul (Real.exp (-a0 * s))
  have hF : Integrable (fun y : ℝ =>
      besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))) := by
    rw [← hfun]
    exact hi2
  -- the two half-lines
  have hsplit : (∫ y in Set.Ioi (0 : ℝ),
        besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)))
      + ∫ y in (Set.Ioi (0 : ℝ))ᶜ,
        besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
      = ∫ y : ℝ, besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)) :=
    integral_add_compl measurableSet_Ioi hF
  rw [Set.compl_Ioi] at hsplit
  have hpow := integral_pow_mul_exp_neg (b' + 1 + 1) hs0
  have hipow := integrableOn_pow_mul_exp_neg (b' + 1 + 1) hs0
  have hFI : IntegrableOn (fun y : ℝ =>
      besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))) (Set.Ioi (0 : ℝ)) :=
    hF.integrableOn
  have hsub : ∫ y in Set.Ioi (0 : ℝ),
        (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y)))
      = (∫ y in Set.Ioi (0 : ℝ),
          besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)))
        - ∫ y in Set.Ioi (0 : ℝ), y ^ (b' + 1 + 1) * Real.exp (-(s * y)) :=
    integral_sub hFI hipow
  -- the bound on `(0, ∞)`
  have hb1 : ‖∫ y in Set.Ioi (0 : ℝ),
        (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y)))‖
      ≤ ∫ y in Set.Ioi (0 : ℝ), poleD 0 b' * Real.exp (-(1 / 2) * y) := by
    refine norm_integral_le_of_norm_le hD1int ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
    show ‖besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y))‖
      ≤ poleD 0 b' * Real.exp (-(1 / 2) * y)
    have hy0 : 0 < y := hy
    have h1 := abs_besselK_sub_pow_le b' hy0.le
    have hE : 0 < Real.exp (-(s * y)) := Real.exp_pos _
    have hE1 : Real.exp (-(s * y)) ≤ 1 :=
      exp_le_one_of_nonpos (neg_nonpos.mpr (mul_nonneg hs0.le hy0.le))
    have e : besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y))
        = (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1)
            - y ^ (b' + 1 + 1)) * Real.exp (-(s * y)) := by ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hE]
    have h2 := mul_le_mul h1 hE1 hE.le (le_trans (abs_nonneg _) h1)
    rw [mul_one (poleD 0 b' * Real.exp (-(1 / 2) * y))] at h2
    exact h2
  -- the bound on `(-∞, 0]`
  have hb2 : ‖∫ y in Set.Iic (0 : ℝ),
        besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))‖
      ≤ ∫ y in Set.Iic (0 : ℝ), poleDneg b' * Real.exp y := by
    refine norm_integral_le_of_norm_le hD2int ?_
    refine ae_restrict_of_forall_mem measurableSet_Iic (fun y hy => ?_)
    show ‖besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))‖
      ≤ poleDneg b' * Real.exp y
    have hy0 : y ≤ 0 := hy
    have h1 := besselIK_mul_exp_le_of_nonpos b' hab hy0
    have hE : 0 < Real.exp (-(s * y)) := Real.exp_pos _
    have hle : -(s * y) ≤ -y := by
      have h := mul_nonneg (sub_nonneg.mpr hs1) (neg_nonneg.mpr hy0)
      linarith
    have hEle : Real.exp (-(s * y)) ≤ Real.exp (-y) := Real.exp_le_exp.mpr hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE]
    exact le_trans (mul_le_mul_of_nonneg_left hEle (abs_nonneg _)) h1
  -- assembly
  have hval : Real.exp (-a0 * s) * mellM 0 (b' + 1 + 1) s
        - ((b' + 1 + 1).factorial : ℝ) / s ^ (b' + 1 + 1 + 1)
      = (∫ y in Set.Ioi (0 : ℝ),
          (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y))))
        + ∫ y in Set.Iic (0 : ℝ),
          besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)) := by
    rw [hmul, ← hsplit, hsub, hpow]
    ring
  rw [hval]
  have h3 := abs_add_le
    (∫ y in Set.Ioi (0 : ℝ),
      (besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y))
          - y ^ (b' + 1 + 1) * Real.exp (-(s * y))))
    (∫ y in Set.Iic (0 : ℝ),
      besselI0 (Real.exp (a0 - y)) ^ 0 * besselK0 (Real.exp (a0 - y)) ^ (b' + 1 + 1) * Real.exp (-(s * y)))
  rw [Real.norm_eq_abs] at hb1 hb2
  linarith

/-- **Sub-rung A2M for five steps**: the poles of `M₀,₅`, `M₂,₃`, `M₂,₅` at `s = 0`. -/
theorem rungA2M : RungA2M := by
  have h13 : (1 : ℝ) < 3 := by norm_num
  unfold RungA2M
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := mellK_sub_pole_bounded 3 (fun t ht => besselIK_le_inv_pow 0 5 ht)
      (fun s hs0 hs1 => integrable_besselIK_exp 0 3 hs0 (lt_of_le_of_lt hs1 h13))
    refine ⟨C, fun s hs0 hs1 => ?_⟩
    have h := hC s hs0 hs1
    have e0 : (3 + 1 + 1).factorial = 120 := by decide
    have e : (((3 + 1 + 1).factorial : ℕ) : ℝ) = 120 := by
      rw [e0]
      norm_num
    rw [e] at h
    exact h
  · obtain ⟨C, hC⟩ := mellM_sub_pole_bounded 1 1 (fun t ht => besselIK_le_inv_pow 2 1 ht)
      (fun s hs0 hs1 => integrable_besselIK23_exp hs0 (lt_of_le_of_lt hs1 h13))
    refine ⟨C, fun s hs0 hs1 => ?_⟩
    have h := hC s hs0 hs1
    have e0 : (1 + 1 + 1).factorial = 6 := by decide
    have e : (((1 + 1 + 1).factorial : ℕ) : ℝ) = 6 := by
      rw [e0]
      norm_num
    rw [e] at h
    exact h
  · obtain ⟨C, hC⟩ := mellM_sub_pole_bounded 1 3 (fun t ht => besselIK_le_inv_pow 2 3 ht)
      (fun s hs0 hs1 => integrable_besselIK_exp 2 1 hs0 (lt_of_le_of_lt hs1 h13))
    refine ⟨C, fun s hs0 hs1 => ?_⟩
    have h := hC s hs0 hs1
    have e0 : (3 + 1 + 1).factorial = 120 := by decide
    have e : (((3 + 1 + 1).factorial : ℕ) : ℝ) = 120 := by
      rw [e0]
      norm_num
    rw [e] at h
    exact h

end Tower.RV5
