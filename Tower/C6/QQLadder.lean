import Mathlib
import Tower.C6.SplitB8
import Tower.RV6.AJ
import Tower.RV6.XMod

/-!
# Lemma QQ: the Bessel side and the modular side

`A(x) = AJ[I₀K₀³](x) = x ∫₀^∞ J₁(xt) I₀(t)K₀(t)³ dt = ∫₀^x HJ[I₀K₀³](ξ) ξ dξ` (`ajF`), and the
regularised square `X(s) = ∫₀^∞ A(x)² x^{-s} dx/x` (`XF`).  At `∞`, `A(x) = (log x)³ + ζ(3)/2 + O(x⁻² log³ x)`,
so `X` has the polar part `poleQ s = 720/s⁷ + 6ζ(3)/s⁴ + ζ(3)²/(4s)` at `s = 0`, and Lemma QQ is the
statement that two computations of the finite part agree:

* **`RungQQa`** (the Bessel side, Theorem A of the proof for the pair `(F, F)`, `F = I₀K₀³`):
  `X(s) - poleQ(s) → R₈,₂ - 9ζ(7)/112`;
* **`RungQQb`** (the modular side): `X(s) - poleQ(s) → (π⁶/64) Q₀₀`.

`RungQQb` follows from Zhou's parametrisation of `A`, **`ZhouA`**: `A(x(y)) = (π³/8) A₀(y)`, and one limit
on the modular side, **`LimQQ`**, exactly as rung BM of part 1 follows from `ZhouF`, `ZhouG` and
`LimBM` (`BMReduce.lean`): with `x = xm(y)`, `|xm'| = (π/4) P xm`,
`X(s) = (π⁷/256) ∫₀^∞ P(iy) A₀(y)² xm(y)^{-s} dy` for every `s` (`XF_eq_YS`).
-/

namespace Tower.C6

open Real MeasureTheory Filter
open Tower.RV6 (AJ fB xm Pax xm_pos hasDerivAt_xm strictAntiOn_xm image_xm Pax_pos)

/-- `A(x) = AJ[I₀K₀³](x) = x ∫₀^∞ J₁(xt) I₀(t) K₀(t)³ dt`. -/
noncomputable def ajF (x : ℝ) : ℝ := AJ fB x

/-- `X(s) = ∫₀^∞ A(x)² x^{-s} dx/x`. -/
noncomputable def XF (s : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), ajF x ^ 2 * x ^ (-s - 1)

/-- The polar part of `X(s)` at `s = 0`: `∫₁^∞ (L⁶ + ζ(3) L³ + ζ(3)²/4) x^{-s-1} dx`, `L = log x`. -/
noncomputable def poleQ (s : ℝ) : ℝ := 720 / s ^ 7 + 6 * zeta3 / s ^ 4 + zeta3 ^ 2 / (4 * s)

/-- `Y(s) = ∫₀^∞ P(iy) A₀(y)² xm(y)^{-s} dy`. -/
noncomputable def YS (s : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), Pax y * A0 y ^ 2 * xm y ^ (-s)

/-- **Lemma QQ, the Bessel side** (Theorem A for `(I₀K₀³, I₀K₀³)`). -/
def RungQQa : Prop :=
  Tendsto (fun s : ℝ => XF s - poleQ s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (nhds (R82 - 9 * zeta7 / 112))

/-- **Lemma QQ, the modular side.** -/
def RungQQb : Prop :=
  Tendsto (fun s : ℝ => XF s - poleQ s) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (π ^ 6 / 64 * Q00))

/-- Zhou's parametrisation of the cumulative Hankel transform of `I₀K₀³`. -/
def ZhouA : Prop := ∀ y : ℝ, 0 < y → ajF (xm y) = π ^ 3 / 8 * A0 y

/-- The limit on the modular side. -/
def LimQQ : Prop :=
  Tendsto (fun s : ℝ => YS s - 256 / π ^ 7 * poleQ s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (nhds (∫ y in Set.Ioi (0 : ℝ), (Pax y * A0 y ^ 2 - ctQ y)))

/-- **`X` as a modular integral** (exact, for every `s`). -/
theorem XF_eq_YS (hZ : ZhouA) (s : ℝ) : XF s = π ^ 7 / 256 * YS s := by
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt xm (-(π / 4) * Pax y * xm y) (Set.Ioi 0) y :=
    fun y hy => (hasDerivAt_xm (Set.mem_Ioi.mp hy)).hasDerivWithinAt
  have hcv := integral_image_eq_integral_abs_deriv_smul
    (f' := fun y : ℝ => -(π / 4) * Pax y * xm y) measurableSet_Ioi hderiv strictAntiOn_xm.injOn
    (fun x : ℝ => ajF x ^ 2 * x ^ (-s - 1))
  rw [image_xm] at hcv
  simp only [smul_eq_mul] at hcv
  have hcv' : ∫ x in Set.Ioi (0 : ℝ), ajF x ^ 2 * x ^ (-s - 1)
      = ∫ y in Set.Ioi (0 : ℝ),
          |-(π / 4) * Pax y * xm y| * (ajF (xm y) ^ 2 * xm y ^ (-s - 1)) := hcv
  unfold XF YS
  rw [hcv', ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : 0 < y := Set.mem_Ioi.mp hy
  show |-(π / 4) * Pax y * xm y| * (ajF (xm y) ^ 2 * xm y ^ (-s - 1))
    = π ^ 7 / 256 * (Pax y * A0 y ^ 2 * xm y ^ (-s))
  have hneg : -(π / 4) * Pax y * xm y < 0 := by
    have hp := mul_pos (mul_pos Real.pi_pos (Pax_pos hy0)) (xm_pos y)
    nlinarith
  have hr : xm y ^ (-s - 1) * xm y = xm y ^ (-s) := by
    rw [← Real.rpow_add_one (xm_pos y).ne']
    congr 1
    ring
  rw [abs_of_neg hneg, hZ y hy0]
  linear_combination (π ^ 7 / 256 * Pax y * A0 y ^ 2) * hr

/-- **The modular side from `ZhouA` and `LimQQ`.** -/
theorem rungQQb_of (hZ : ZhouA) (hL : LimQQ) : RungQQb := by
  unfold RungQQb
  unfold LimQQ at hL
  have h2 := hL.const_mul (π ^ 7 / 256)
  have hQ : π ^ 7 / 256 * ∫ y in Set.Ioi (0 : ℝ), (Pax y * A0 y ^ 2 - ctQ y)
      = π ^ 6 / 64 * Q00 := by
    unfold Q00
    ring
  rw [hQ] at h2
  refine h2.congr' ?_
  filter_upwards with s
  show π ^ 7 / 256 * (YS s - 256 / π ^ 7 * poleQ s) = XF s - poleQ s
  rw [XF_eq_YS hZ s]
  have hp : π ^ 7 * (π ^ 7)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 7 Real.pi_ne_zero)
  linear_combination (-(poleQ s)) * hp

/-- **Lemma QQ from its two sides.** -/
theorem rungQQ_of (ha : RungQQa) (hb : RungQQb) : RungQQ := by
  unfold RungQQa at ha
  unfold RungQQb at hb
  have h := tendsto_nhds_unique ha hb
  unfold RungQQ
  linarith

/-- Lemma QQ from the Bessel side, `ZhouA` and `LimQQ`. -/
theorem rungQQ_of_zhou (ha : RungQQa) (hZ : ZhouA) (hL : LimQQ) : RungQQ :=
  rungQQ_of ha (rungQQb_of hZ hL)

/-- Conjecture 6 from `RungR2`, the Bessel side of Lemma QQ, `ZhouA`, `LimQQ` and the Gram rung. -/
theorem c6_of_R2_QQa_ZhouA_LimQQ_Gram (h2 : RungR2) (ha : RungQQa) (hZ : ZhouA) (hL : LimQQ)
    (hG : RungGram) : Lf7 = 128 * π ^ 2 / 6075 * detM2 :=
  c6_of_R2_QQ_Gram h2 (rungQQ_of_zhou ha hZ hL) hG

end Tower.C6
