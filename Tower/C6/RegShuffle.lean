import Mathlib
import Tower.C6.RegIBP

/-!
# Wave C6-L109: shuffle relations for regularised words

The fL side of the anchor, step 1.  Near `0` letters and their regularised primitives are polynomials in `1/y` up to
exponentially small terms, so the constant term at `0` is multiplicative on them (`CTzero_mul_of_hasPP`), and the shuffle of
iterated integrals passes to the regularised words:
`rp f · rp h = rp (f · rp h) + rp (h · rp f)` (`rp_shuffle`), `RI₁ f · RI₁ h = RI₂(f, h) + RI₂(h, f)` (`RI2_shuffle`),
`RI₁ f · RI₂(g, h) = RI₃(f, g, h) + RI₃(g, f, h) + RI₃(g, h, f)` (`RI3_shuffle`), and the diagonal cases
`rp (h · rp h) = (rp h)²/2`, `RI₂(h, h) = RI₁(h)²/2`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- The constant term at `0` is multiplicative on functions with pure-power expansions. -/
theorem CTzero_mul_of_hasPP {F G : ℝ → ℝ} (hF : HasPP F) (hG : HasPP G) :
    CTzero (fun y => F y * G y) = CTzero F * CTzero G := by
  obtain ⟨A, B, hF⟩ := hF
  obtain ⟨A', B', hG⟩ := hG
  rw [CTzero_eq (hF.mul hG).hasCTzero, CTzero_eq hF.hasCTzero, CTzero_eq hG.hasCTzero,
    Polynomial.mul_coeff_zero]

/-- The shuffle of two regularised primitives. -/
theorem rp_shuffle {f h : ℝ → ℝ} (hf : IsLetter f) (hh : IsLetter h) {y : ℝ} (hy : 0 < y) :
    rp f y * rp h y = rp (fun z => f z * rp h z) y + rp (fun z => h z * rp f z) y := by
  have hf' := hf
  obtain ⟨A, B, hfp, hA0, hA1⟩ := hf'
  have hu := hfp.isPP_rp hA0 hA1
  have hd : ∀ z, 0 < z → HasDerivAt (rp f) (-f z) z := fun z hz => hasDerivAt_rp hfp.continuousOn hz
  have hdc : ContinuousOn (fun z => -f z) (Ioi 0) := hfp.continuousOn.neg
  have h1 : rp (fun z => -f z * rp h z) y = rp (fun z => rp f z * h z) y - rp f y * rp h y :=
    rp_ibp hu hd hdc hh hy
  have hfh : HasPP (fun z => f z * rp h z) := (hf.mul hh.hasPP_rp).hasPP
  have e1 : rp (fun z => -f z * rp h z) y = -rp (fun z => f z * rp h z) y := by
    have k := hfh.rp_const_mul (-1) hy
    have k2 : rp (fun z => -f z * rp h z) y = rp (fun t => -1 * (f t * rp h t)) y :=
      rp_congr (fun t _ => by ring) hy
    rw [k2, k]
    ring
  have e2 : rp (fun z => rp f z * h z) y = rp (fun z => h z * rp f z) y :=
    rp_congr (fun t _ => by ring) hy
  rw [e1, e2] at h1
  linarith

/-- The diagonal shuffle `rp (h · rp h) = (rp h)²/2`. -/
theorem rp_sq_half {h : ℝ → ℝ} (hh : IsLetter h) {y : ℝ} (hy : 0 < y) :
    rp (fun z => h z * rp h z) y = rp h y ^ 2 / 2 := by
  have k := rp_shuffle hh hh hy
  rw [sq]
  linarith

/-- `RI₁ f · RI₁ h = RI₂(f, h) + RI₂(h, f)`. -/
theorem RI2_shuffle {f h : ℝ → ℝ} (hf : IsLetter f) (hh : IsLetter h) :
    RI1 f * RI1 h = RI2 f h + RI2 h f := by
  obtain ⟨c1, e1⟩ := (hf.mul hh.hasPP_rp).hasPP_rp.hasCTzero
  obtain ⟨c2, e2⟩ := (hh.mul hf.hasPP_rp).hasPP_rp.hasCTzero
  have hpt : ∀ y, 0 < y → rp f y * rp h y
      = rp (fun z => f z * rp h z) y + rp (fun z => h z * rp f z) y := fun y hy => rp_shuffle hf hh hy
  unfold RI1 RI2
  rw [← CTzero_mul_of_hasPP hf.hasPP_rp hh.hasPP_rp, CTzero_congr hpt, CTzero_eq (e1.add e2), CTzero_eq e1,
    CTzero_eq e2]

/-- `RI₂(h, h) = RI₁(h)²/2`. -/
theorem RI2_self {h : ℝ → ℝ} (hh : IsLetter h) : RI2 h h = RI1 h ^ 2 / 2 := by
  have k := RI2_shuffle hh hh
  rw [sq]
  linarith

/-- `RI₁ f · RI₂(g, h) = RI₃(f, g, h) + RI₃(g, f, h) + RI₃(g, h, f)`. -/
theorem RI3_shuffle {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) :
    RI1 f * RI2 g h = RI3 f g h + RI3 g f h + RI3 g h f := by
  have hG := hg.mul hh.hasPP_rp
  have k1 := hf.mul hG.hasPP_rp
  have hfh := hf.mul hh.hasPP_rp
  have hhf := hh.mul hf.hasPP_rp
  have k2 := hg.mul hfh.hasPP_rp
  have k3 := hg.mul hhf.hasPP_rp
  obtain ⟨c1, e1⟩ := k1.hasPP_rp.hasCTzero
  obtain ⟨c2, e2⟩ := k2.hasPP_rp.hasCTzero
  obtain ⟨c3, e3⟩ := k3.hasPP_rp.hasCTzero
  have hpt : ∀ y, 0 < y → rp f y * rp (fun z => g z * rp h z) y
      = rp (fun z => f z * rp (fun w => g w * rp h w) z) y
        + rp (fun z => g z * rp (fun w => f w * rp h w) z) y
        + rp (fun z => g z * rp (fun w => h w * rp f w) z) y := by
    intro y hy
    rw [rp_shuffle hf hG hy, add_assoc]
    congr 1
    rw [← k2.hasPP.rp_add k3.hasPP hy]
    refine rp_congr (fun t ht => ?_) hy
    rw [mul_assoc, rp_shuffle hh hf ht]
    ring
  unfold RI1 RI2 RI3
  rw [← CTzero_mul_of_hasPP hf.hasPP_rp hG.hasPP_rp, CTzero_congr hpt, CTzero_eq ((e1.add e2).add e3),
    CTzero_eq e1, CTzero_eq e2, CTzero_eq e3]

/-- `RI₁ f · RI₁ g · RI₁ h` is the sum of the six words. -/
theorem RI3_shuffle3 {f g h : ℝ → ℝ} (hf : IsLetter f) (hg : IsLetter g) (hh : IsLetter h) :
    RI1 f * RI1 g * RI1 h
      = RI3 f g h + RI3 g f h + RI3 g h f + RI3 f h g + RI3 h f g + RI3 h g f := by
  rw [mul_assoc, RI2_shuffle hg hh, mul_add, RI3_shuffle hf hg hh, RI3_shuffle hf hh hg]
  ring

end Tower.C6
