import Mathlib
import Tower.RV6.Defs

/-!
# Broadhurst's Conjecture 6: objects

Everything needed to state Conjecture 6 of D. Broadhurst, *Feynman integrals, L-series and
Kloosterman moments* (arXiv:1604.03057, (160)–(161)):

`L(f, 7) = (128 π² / 6075) · det M₂`,

`M₂ = ∫₀^∞ K₀(t)⁶ [[K₀(t)², t²(1 - 2t²) K₀(t)²], [I₀(t)², t²(1 - 2t²) I₀(t)²]] t dt`,

where `f` is the weight-six newform of level six (Broadhurst's (135))

`f = (η(2τ)³ η(3τ)³ / (η(τ) η(6τ)))³ + (η(τ)³ η(6τ)³ / (η(2τ) η(3τ)))³`,

and to cut its proof at quantities that are convergent integrals or series.  The Bessel functions
are those of `Tower/RV6/Defs.lean`.

All integrals are Bochner integrals: an integral of a non-integrable function is `0` in Lean.
A statement that equates one of the integrals below with a non-zero number therefore carries
the integrability of its integrand with it.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0)

/-! ## The eight-Bessel determinant -/

/-- `m₁₁ = ∫₀^∞ K₀(t)⁸ t dt`. -/
noncomputable def m11 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 8 * t

/-- `m₁₂ = ∫₀^∞ K₀(t)⁸ t³ (1 - 2t²) dt`. -/
noncomputable def m12 : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), besselK0 t ^ 8 * (t ^ 3 * (1 - 2 * t ^ 2))

/-- `m₂₁ = ∫₀^∞ I₀(t)² K₀(t)⁶ t dt`. -/
noncomputable def m21 : ℝ := ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 6 * t

/-- `m₂₂ = ∫₀^∞ I₀(t)² K₀(t)⁶ t³ (1 - 2t²) dt`. -/
noncomputable def m22 : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselK0 t ^ 6 * (t ^ 3 * (1 - 2 * t ^ 2))

/-- `det M₂ = m₁₁ m₂₂ - m₁₂ m₂₁` (Broadhurst's (160)). -/
noncomputable def detM2 : ℝ := m11 * m22 - m12 * m21

/-- The regularised Bessel moment `R₈,₂ = lim_{ε → 0} [∫_ε^∞ I₀² K₀⁶ dt/t + (γ + log(ε/2))⁷/7]`,
in its convergent form `(10/7) ∫₀^∞ I₀² I₁ K₀⁷ dt`.  (The Wronskian `I₀K₁ + I₁K₀ = 1/t` gives
`(I₀³ K₀⁷)' = 10 I₀² I₁ K₀⁷ - 7 I₀² K₀⁶ / t`, and `I₀(ε)³ K₀(ε)⁷ + (γ + log(ε/2))⁷ → 0`.) -/
noncomputable def R82 : ℝ :=
  10 / 7 * ∫ t in Set.Ioi (0 : ℝ), besselI0 t ^ 2 * besselI1 t * besselK0 t ^ 7

/-! ## The cusp form and its `L`-value -/

/-- `Σ_{j=0}^{n} X^{m j}`: modulo `X^{n+1}` the inverse of `1 - X^m` (for `m ≥ 1`). -/
noncomputable def geomTrunc (n m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℤ) ^ (m * j)

/-- `a(n)`: the coefficient of `qⁿ` in Broadhurst's (135),
`q ∏_k (1 - q^{2k})⁹ (1 - q^{3k})⁹ / ((1 - q^k)³ (1 - q^{6k})³)
 + q² ∏_k (1 - q^k)⁹ (1 - q^{6k})⁹ / ((1 - q^{2k})³ (1 - q^{3k})³)`.
Factors with `k > n` do not change it, so the products are cut at `k = n`, and the inverse factors
are replaced by truncated geometric series. -/
noncomputable def a66 (n : ℕ) : ℤ :=
  ((Polynomial.X : Polynomial ℤ) * ∏ k ∈ Finset.Icc 1 n,
      ((1 - Polynomial.X ^ (2 * k)) ^ 9 * (1 - Polynomial.X ^ (3 * k)) ^ 9 *
        geomTrunc n k ^ 3 * geomTrunc n (6 * k) ^ 3)
    + (Polynomial.X : Polynomial ℤ) ^ 2 * ∏ k ∈ Finset.Icc 1 n,
      ((1 - Polynomial.X ^ k) ^ 9 * (1 - Polynomial.X ^ (6 * k)) ^ 9 *
        geomTrunc n (2 * k) ^ 3 * geomTrunc n (3 * k) ^ 3)).coeff n

/-- `L(f, 7) = Σ a(n) / n⁷`. -/
noncomputable def Lf7 : ℝ := ∑' n : ℕ, (a66 n : ℝ) / (n : ℝ) ^ 7

/-- `f(iy)` for Broadhurst's (135), with Mathlib's Dedekind eta function.  On the imaginary axis
every eta value is a positive real number, so each one is replaced by its norm. -/
noncomputable def f66 (y : ℝ) : ℝ :=
  ‖ModularForm.eta (2 * y * Complex.I)‖ ^ 9 * ‖ModularForm.eta (3 * y * Complex.I)‖ ^ 9 /
      (‖ModularForm.eta (y * Complex.I)‖ ^ 3 * ‖ModularForm.eta (6 * y * Complex.I)‖ ^ 3)
    + ‖ModularForm.eta (y * Complex.I)‖ ^ 9 * ‖ModularForm.eta (6 * y * Complex.I)‖ ^ 9 /
      (‖ModularForm.eta (2 * y * Complex.I)‖ ^ 3 * ‖ModularForm.eta (3 * y * Complex.I)‖ ^ 3)

/-- The completed value `Λ(f, 7) = ∫₀^∞ f(iy) y⁶ dy`. -/
noncomputable def Lambda7 : ℝ := ∫ y in Set.Ioi (0 : ℝ), f66 y * y ^ 6

/-- `ζ(7)`, from Mathlib's Riemann zeta function. -/
noncomputable def zeta7 : ℝ := (riemannZeta 7).re

end Tower.C6
