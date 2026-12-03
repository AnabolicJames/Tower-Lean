import Mathlib
import Tower.C6.FayCF

/-!
# The Gram rung, step 9 (part 5): the limit form of Fay's identity in coefficient data

**`fay_real`**: a pointwise identity between the coefficients `cF k q`, of the shape of `fayPt_i_j` (families of terms
`α · cF k (·) · cF l (·)` of the three types and three single terms of weight `w`), gives the identity between the limits
`LamC k q x`, provided `e(x₁) ≠ 1`, `e(x₂) ≠ 1`, and either `e(x₁ + x₂) ≠ 1` or no weight one occurs at the argument
`x₁ + x₂` (the regular case).  It is `fay_limit` with the tameness (`tame_cF`) and the radial limits (`radLim_cF`) of the
coefficients.
-/

namespace Tower.C6

open Real

theorem fay_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {NA NB NC : ℕ}
    (αA : Fin NA → ℝ) (kA lA : Fin NA → ℕ) (αB : Fin NB → ℝ) (kB lB : Fin NB → ℕ)
    (αC : Fin NC → ℝ) (kC lC : Fin NC → ℕ) (g0 g1 g2 : ℝ) (w : ℕ)
    (hpt : ∀ m n : ℤ, ∑ i, αA i * (cF (kA i) q m * cF (lA i) q (m + n))
        = g0 * (if n = 0 then cF w q m else 0) + g1 * (if m = 0 then cF w q n else 0)
          + g2 * (if m + n = 0 then cF w q m else 0)
          + ∑ i, αB i * (cF (kB i) q m * cF (lB i) q n)
          + ∑ i, αC i * (cF (kC i) q (m + n) * cF (lC i) q (-n)))
    {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)
    (hx12 : eC (x1 + x2) ≠ 1 ∨ ((∀ i, kB i ≠ 1) ∧ (∀ i, kC i ≠ 1) ∧ w ≠ 1)) :
    ∑ i, (αA i : ℂ) * (LamC (kA i) q x1 * LamC (lA i) q x2)
      = (g0 : ℂ) * LamC w q (x1 + x2) + (g1 : ℂ) * LamC w q x2 + (g2 : ℂ) * LamC w q x1
        + ∑ i, (αB i : ℂ) * (LamC (kB i) q (x1 + x2) * LamC (lB i) q x2)
        + ∑ i, (αC i : ℂ) * (LamC (kC i) q (x1 + x2) * LamC (lC i) q x1) := by
  have hB12 : ∀ i, kB i ≠ 1 ∨ eC (x1 + x2) ≠ 1 := fun i => by
    rcases hx12 with h | h
    · exact Or.inr h
    · exact Or.inl (h.1 i)
  have hC12 : ∀ i, kC i ≠ 1 ∨ eC (x1 + x2) ≠ 1 := fun i => by
    rcases hx12 with h | h
    · exact Or.inr h
    · exact Or.inl (h.2.1 i)
  have hw12 : w ≠ 1 ∨ eC (x1 + x2) ≠ 1 := by
    rcases hx12 with h | h
    · exact Or.inr h
    · exact Or.inl h.2.2
  have hpt' : ∀ m n : ℤ, ∑ i, (αA i * cF (kA i) q m) * cF (lA i) q (m + n)
      = (if n = 0 then g0 * cF w q m else 0) + (if m = 0 then g1 * cF w q n else 0)
        + (if m + n = 0 then g2 * cF w q m else 0)
        + ∑ i, (αB i * cF (kB i) q m) * cF (lB i) q n
        + ∑ i, (αC i * cF (kC i) q (m + n)) * cF (lC i) q (-n) := by
    intro m n
    have H := hpt m n
    simp only [mul_ite, mul_zero] at H
    simpa only [mul_assoc] using H
  have key := fay_limit hq0 hq1
    (A := fun i m => αA i * cF (kA i) q m) (B := fun i => cF (lA i) q)
    (F := fun i m => αB i * cF (kB i) q m) (G := fun i => cF (lB i) q)
    (F' := fun i m => αC i * cF (kC i) q m) (G' := fun i => cF (lC i) q)
    (h0 := fun m => g0 * cF w q m) (h1 := fun m => g1 * cF w q m) (h2 := fun m => g2 * cF w q m)
    (fun i => (tame_cF hq0 hq1 (kA i)).const_mul (αA i)) (fun i => tame_cF hq0 hq1 (lA i))
    (fun i => (tame_cF hq0 hq1 (kB i)).const_mul (αB i)) (fun i => tame_cF hq0 hq1 (lB i))
    (fun i => (tame_cF hq0 hq1 (kC i)).const_mul (αC i)) (fun i => tame_cF hq0 hq1 (lC i))
    ((tame_cF hq0 hq1 w).const_mul g0) ((tame_cF hq0 hq1 w).const_mul g1) ((tame_cF hq0 hq1 w).const_mul g2)
    hpt'
    (x1 := x1) (x2 := x2)
    (fun i => (radLim_cF hq0 hq1 (k := kA i) (Or.inr hx1)).const_mul (αA i))
    (fun i => radLim_cF hq0 hq1 (k := lA i) (Or.inr hx2))
    ((radLim_cF hq0 hq1 hw12).const_mul g0)
    ((radLim_cF hq0 hq1 (k := w) (Or.inr hx2)).const_mul g1)
    ((radLim_cF hq0 hq1 (k := w) (Or.inr hx1)).const_mul g2)
    (fun i => (radLim_cF hq0 hq1 (hB12 i)).const_mul (αB i))
    (fun i => radLim_cF hq0 hq1 (k := lB i) (Or.inr hx2))
    (fun i => (radLim_cF hq0 hq1 (hC12 i)).const_mul (αC i))
    (fun i => radLim_cF hq0 hq1 (k := lC i) (Or.inr hx1))
  simpa only [mul_assoc] using key

end Tower.C6
