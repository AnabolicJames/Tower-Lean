import Mathlib
import Tower.RV6.Defs
import Tower.RV6.Ladder
import Tower.RV6.KZero
import Tower.RV6.RungA1
import Tower.RV6.LadderA2
import Tower.RV5.Defs
import Tower.RV5.Ladder
import Tower.RV5.RungA1

/-!
# Five steps: the declarations of `Tower/RV6/LadderA2.lean` that depend on the number of steps

Written by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.
-/

namespace Tower.RV5

open Real MeasureTheory

open Tower.RV6 (RungA2T a0 besselI0 besselI1 besselJ0 besselK0 eulerW mellM mellU
  tendsto_cos_half_pi tendsto_exp_neg_mul_slope tendsto_exp_neg_mul_zero tendsto_id_nhdsGT_zero
  tendsto_mul_bounded_zero tendsto_sin_half_pi)

/-- `N(s) = ∫₀^∞ J₀(t)⁵ t^{s-1} dt`. -/
noncomputable def mellN (s : ℝ) : ℝ := mellU (fun t => besselJ0 t ^ 5) s

/-- `P(s) = ∫₀^∞ I₀(t) I₁(t) K₀(t)⁵ t^s dt`. -/
noncomputable def mellP (s : ℝ) : ℝ :=
  mellU (fun t => besselI0 t * besselI1 t * besselK0 t ^ 5) (s + 1)

/-- **Sub-rung A2R** (rotation of the contour to the imaginary axis). -/
def RungA2R : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 →
    mellN s = 12 / π ^ 5 * Real.sin (π * s / 2) * mellM 0 5 s
      - 30 / π ^ 4 * Real.cos (π * s / 2) * mellM 1 4 s
      - 20 / π ^ 3 * Real.sin (π * s / 2) * mellM 2 3 s

/-- **Sub-rung A2N** (the walk side near `s = 0`). -/
def RungA2N : Prop :=
  Filter.Tendsto (fun s : ℝ => mellN s - 1 / s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (nhds (eulerW - (walkSide - Real.log 2)))

/-- **Sub-rung A2M** (the poles of the Bessel moments at `s = 0`). -/
def RungA2M : Prop :=
  (∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6| ≤ C) ∧
  (∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4| ≤ C) ∧
  (∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6| ≤ C)

/-- **Sub-rung A2P** (integration by parts with the Wronskian `I₀ K₁ + I₁ K₀ = 1/t`). -/
def RungA2P : Prop :=
  (∀ s : ℝ, 0 < s → s ≤ 1 → mellM 1 4 s = 7 / 5 * mellP s + s / 5 * mellM 2 5 s) ∧
  Filter.Tendsto (fun s : ℝ => 7 / 5 * mellP s) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds R51)

/-- For `0 < s < 1`: the rotation formula multiplied by `e^{-a₀ s}`, less `1/s`, regrouped as the
trigonometric expression of `RungA2T` plus terms each of which has a limit at `0+`. -/
theorem subrung_identity (hR : RungA2R) (hP : RungA2P) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.exp (-a0 * s) * (mellN s - 1 / s) + (Real.exp (-a0 * s) - 1) / s
      = (1440 / π ^ 5 * Real.sin (π * s / 2) / s ^ 6
          - 720 / π ^ 4 * Real.cos (π * s / 2) / s ^ 5
          - 120 / π ^ 3 * Real.sin (π * s / 2) / s ^ 4 - 1 / s)
        + 12 / π ^ 5 * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6))
        - 30 / π ^ 4 * (Real.cos (π * s / 2) * (Real.exp (-a0 * s) * (7 / 5 * mellP s)))
        - 6 / π ^ 4
            * (Real.cos (π * s / 2) * (s * (Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6)))
        - 20 / π ^ 3 * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4)) := by
  unfold RungA2R at hR
  unfold RungA2P at hP
  have h1 := hR s hs0 hs1
  have h2 := hP.1 s hs0 hs1.le
  have hs : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs0)
  linear_combination Real.exp (-a0 * s) * h1
    - 30 * π⁻¹ ^ 4 * Real.cos (π * s / 2) * Real.exp (-a0 * s) * h2
    - 720 * π⁻¹ ^ 4 * Real.cos (π * s / 2) * s⁻¹ ^ 5 * hs

/-- **Rung A2 from its five sub-rungs.** -/
theorem rungA2_of_subrungs (hR : RungA2R) (hN : RungA2N) (hM : RungA2M) (hP : RungA2P)
    (hT : RungA2T) : RungA2 := by
  have hPl : Filter.Tendsto (fun s : ℝ => 7 / 5 * mellP s) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds R51) := by
    unfold RungA2P at hP
    exact hP.2
  unfold RungA2N at hN
  unfold RungA2T at hT
  unfold RungA2M at hM
  obtain ⟨⟨C15, h15⟩, ⟨C33, h33⟩, ⟨C35, h35⟩⟩ := hM
  have hE := tendsto_exp_neg_mul_zero a0
  -- the left side
  have hL1 : Filter.Tendsto (fun s : ℝ => Real.exp (-a0 * s) * (mellN s - 1 / s))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 * (eulerW - (walkSide - Real.log 2)))) :=
    hE.mul hN
  have hL : Filter.Tendsto
      (fun s : ℝ => Real.exp (-a0 * s) * (mellN s - 1 / s) + (Real.exp (-a0 * s) - 1) / s)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (1 * (eulerW - (walkSide - Real.log 2)) + -a0)) :=
    hL1.add (tendsto_exp_neg_mul_slope a0)
  -- the terms of the right side
  have hR1 : Filter.Tendsto
      (fun s : ℝ => Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    tendsto_mul_bounded_zero (f := fun s : ℝ => Real.sin (π * s / 2))
      (g := fun s : ℝ => Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6) tendsto_sin_half_pi h15
  have hR2 : Filter.Tendsto
      (fun s : ℝ => Real.cos (π * s / 2) * (Real.exp (-a0 * s) * (7 / 5 * mellP s)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 * (1 * R51))) :=
    tendsto_cos_half_pi.mul (hE.mul hPl)
  have hR3 : Filter.Tendsto
      (fun s : ℝ => s * (Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    tendsto_mul_bounded_zero (f := fun s : ℝ => s)
      (g := fun s : ℝ => Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6) tendsto_id_nhdsGT_zero h35
  have hR3' : Filter.Tendsto
      (fun s : ℝ =>
        Real.cos (π * s / 2) * (s * (Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 * 0)) :=
    tendsto_cos_half_pi.mul hR3
  have hR4 : Filter.Tendsto
      (fun s : ℝ => Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
    tendsto_mul_bounded_zero (f := fun s : ℝ => Real.sin (π * s / 2))
      (g := fun s : ℝ => Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4) tendsto_sin_half_pi h33
  -- the right side
  have hRt : Filter.Tendsto
      (fun s : ℝ =>
        (1440 / π ^ 5 * Real.sin (π * s / 2) / s ^ 6
          - 720 / π ^ 4 * Real.cos (π * s / 2) / s ^ 5
          - 120 / π ^ 3 * Real.sin (π * s / 2) / s ^ 4 - 1 / s)
        + 12 / π ^ 5 * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6))
        - 30 / π ^ 4 * (Real.cos (π * s / 2) * (Real.exp (-a0 * s) * (7 / 5 * mellP s)))
        - 6 / π ^ 4
            * (Real.cos (π * s / 2) * (s * (Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6)))
        - 20 / π ^ 3 * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (0 + 12 / π ^ 5 * 0 - 30 / π ^ 4 * (1 * (1 * R51)) - 6 / π ^ 4 * (1 * 0)
        - 20 / π ^ 3 * 0)) :=
    (((hT.add (hR1.const_mul (12 / π ^ 5))).sub (hR2.const_mul (30 / π ^ 4))).sub
      (hR3'.const_mul (6 / π ^ 4))).sub (hR4.const_mul (20 / π ^ 3))
  -- the two sides agree on `(0, 1)`
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun s : ℝ => Real.exp (-a0 * s) * (mellN s - 1 / s) + (Real.exp (-a0 * s) - 1) / s)
      (fun s : ℝ =>
        (1440 / π ^ 5 * Real.sin (π * s / 2) / s ^ 6
          - 720 / π ^ 4 * Real.cos (π * s / 2) / s ^ 5
          - 120 / π ^ 3 * Real.sin (π * s / 2) / s ^ 4 - 1 / s)
        + 12 / π ^ 5 * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 0 5 s - 120 / s ^ 6))
        - 30 / π ^ 4 * (Real.cos (π * s / 2) * (Real.exp (-a0 * s) * (7 / 5 * mellP s)))
        - 6 / π ^ 4
            * (Real.cos (π * s / 2) * (s * (Real.exp (-a0 * s) * mellM 2 5 s - 120 / s ^ 6)))
        - 20 / π ^ 3
            * (Real.sin (π * s / 2) * (Real.exp (-a0 * s) * mellM 2 3 s - 6 / s ^ 4))) := by
    filter_upwards [hmem] with s hs
    exact subrung_identity hR hP hs.1 hs.2
  have hEq : 1 * (eulerW - (walkSide - Real.log 2)) + -a0
      = 0 + 12 / π ^ 5 * 0 - 30 / π ^ 4 * (1 * (1 * R51)) - 6 / π ^ 4 * (1 * 0)
        - 20 / π ^ 3 * 0 :=
    tendsto_nhds_unique (Filter.Tendsto.congr' hev hL) hRt
  unfold a0 at hEq
  unfold RungA2
  linear_combination (-1 : ℝ) * hEq

end Tower.RV5
