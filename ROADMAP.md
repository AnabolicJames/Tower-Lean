# Roadmap: a complete Lean proof of the six-step theorem

Target: `Tower.RV6.rv6 : mu6 = 648 / π ^ 6 * Lf5` with no hypotheses.

**Done (wave 65).**  `Tower.RV6.rv6 : mu6 = 648 / π ^ 6 * Lf5` is proved with no hypotheses
(`BPAsm.lean`); its axiom audit is `[propext, Classical.choice, Quot.sound]`.  Waves 48 to 65 proved
`RungBP` (`rungBP`), the last hypothesis of `rv6_of_rungBP`; the table below and the section
*BP, the Bessel side* record how.  What follows in this paragraph is the state before wave 48.

Before wave 48: the modular side is proved, including the identification with the eta product, and so is
the whole Bessel side of the Mahler measure: the random-walk representation of `μ₆` (`rungA1`,
wave 13) and the rotation of the contour (`rungA2`, waves 14 to 22), which together are
**`Tower.RV6.mu6_eq_bessel : μ₆ = (48/π⁴) ∫₀^∞ I₀(t)² I₁(t) K₀(t)⁵ dt`** with no hypotheses.
One rung is left, `RungB` (the Bessel-side evaluation of the double Eisenstein integral).  Since
wave 23 it is cut into two statements about one function of a real variable, `RungBP` and
`RungBM`; **`Tower.RV6.rv6_of_PM` takes these two hypotheses and no other** and gives
`μ₆ = (648/π⁶) L(f, 5)`.  Since wave 27 `RungBM` is itself derived (`rungBM_of_zhou`) from Zhou's
two parametrisations `ZhouF`, `ZhouG` and one limit `LimBM`, after waves 24 to 26 built the whole
modular calculus it needs; **`Tower.RV6.rv6_of_zhou`** takes `RungBP`, `ZhouF`, `ZhouG`, `LimBM`.
Wave 28 proved `LimBM` (`limBM`), so **`Tower.RV6.rv6_of_zhou2`** takes `RungBP`, `ZhouF`, `ZhouG`.
Wave 29 proved the first step on the Bessel side of `ZhouF` and `ZhouG`: the fifth-order equation of
`f = I₀K₀³` and `g = I₀²K₀²` (`l5_fB`, `l5_gB`).  Waves 30 and 31 carried it through the Hankel
transform at fixed `x`: `hk_relation_F`, a linear relation with coefficients in `x²` among
`hk(θᵏ f)(x)`, `k ≤ 5`, which is `-(ϑ - 2)² L₃′ hjF = 0` once `ϑ` acts.
**Waves 32 to 38 proved `ZhouF`** (`zhouF`, `CuspModF.lean`), with the Bessel moment
`∫₀^∞ t I₀K₀³ dt = π²/16` (`integral_t_I0_K0_cube`) as a by-product, so **`Tower.RV6.rv6_of_zhou3`**
takes `RungBP` and `ZhouG` only.
Waves 39 to 43 carried `g = I₀²K₀²` through the `J₁` transform: a Laplace representation of `I₀K₀`
bounds all its θ-derivatives at infinity at once, the two transport rules of `AJ` are proved, and
**`uG_eq`** is the dual equation of `ajG` up to one constant; wave 44 proved the constant is `0` (**`uG_zero`**).
**Waves 45 to 47 proved `ZhouG`** (`zhouG`, `ZhouG.lean`): the pull-back to `y`, the cusp `x → 0`
(`c = 0`) and the cusp `x → ∞` (`a = 0`, `b = π/4`), then one integration in `y`.  So
**`Tower.RV6.rv6_of_rungBP` takes `RungBP` and no other hypothesis.**
This file is the plan for removing them and is updated with every wave.
"Proved" means: in this repository, kernel-checked, no hypotheses.

## Architecture

The modular side is done with a weight-four form given by divisor sums, not with the eta product,
and every integral is taken at the cusp where it converges absolutely.  Nothing is regularised
and nothing is continued analytically.

`𝔈 = Σ σ₁(n) qⁿ`,  `𝔉 = 𝔈(τ) - 2𝔈(2τ) - 27𝔈(3τ) + 54𝔈(6τ) = Σ F_n qⁿ`,

`psiW(n) = -(11/54) σ₃(n) - (22/27) σ₃(n/2) + (63/2) σ₃(n/3) + 126 σ₃(n/6) + (65/54) F_n - (5/9) Σ_{i+j=n} F_i F_j`

(`σ_k(n/m) = 0` unless `m ∣ n`).  The identity `psiW(n) = a(n)`, the coefficients of
`(η(τ) η(2τ) η(3τ) η(6τ))²`, is one statement about sequences, rung `E″`, proved in `ℝ⟦X⟧`.

| rung | statement | status |
|---|---|---|
| A1 | `μ₆ = log 2 + ∫ (e^{-t} - J₀⁶) dt/t` | **proved** (`rungA1`, wave 13) |
| A2 | that side `= (30/π⁴) R₆,₂` | **proved** (`rungA2`, wave 22), through five sub-rungs (`rungA2_of_subrungs`, wave 15), table below |
| B  | `D₀₁ = (8/π⁵) R₆,₂ + (12/(5π⁵)) ζ(5)` | **open**: cut into two sub-rungs (`rungB_of_PM`, wave 23), table below |
| C1 | `D₀₁ = -(104/(27π³)) ζ(5) + (64/9)(J₁/(2π) + J₂/(4π²))` | **proved** (`rungC1`, wave 5) |
| C2″ | `(64/9)(J₁/(2π) + J₂/(4π²)) = (104/(27π³) + 12/(5π⁵)) ζ(5) + (1152/(5π²)) Λ(Ψ^W, 5)` | **proved** (`rungC2W`, wave 6) |
| D″ | `Λ(Ψ^W, 5) = (3/(4π⁵)) Σ psiW(n)/n⁵` | **proved** (`lambdaPsiW5_eq`, wave 6) |
| E″ | `a(n) = psiW(n)` for all `n` | **proved** (`rungEW`, wave 7) |

The sub-rungs of A2 (`LadderA2.lean`).  `mellU h s = ∫ h(e^u) e^{su} du` is the Mellin transform
`∫₀^∞ h(t) t^{s-1} dt` in the variable `u = log t`; `N = mellU J₀⁶`, `M_{a,b} = mellU (I₀^a K₀^b)`,
`P(s) = mellU (I₀² I₁ K₀⁵) (s + 1)`, `a₀ = log 2 + eulerW`, where `eulerW` is the constant of
`K₀(t) = -log(t/2) + eulerW + O(t)` (`KZero.lean`).

| sub-rung | statement | status |
|---|---|---|
| A2R | for `0 < s < 1`: `N(s) = (12/π⁵) sin(πs/2) M₁,₅(s) - (30/π⁴) cos(πs/2) M₂,₄(s) - (20/π³) sin(πs/2) M₃,₃(s)` | **proved** (`rungA2R`, waves 21 and 22) |
| A2N | `N(s) - 1/s → eulerW - (walkSide - log 2)` as `s → 0+` | **proved** (`rungA2N`, wave 20) |
| A2M | `e^{-a₀ s} M_{a,b}(s) - b!/s^{b+1}` bounded on `0 < s ≤ 1` for `(a,b) = (1,5), (3,3), (3,5)` | **proved** (`rungA2M`, wave 19) |
| A2P | for `0 < s ≤ 1`: `M₂,₄(s) = (8/5) P(s) + (s/5) M₃,₅(s)`; `(8/5) P(s) → R₆,₂` as `s → 0+` | **proved** (`rungA2P`, wave 18) |
| A2T | `(1440/π⁵) sin(πs/2)/s⁶ - (720/π⁴) cos(πs/2)/s⁵ - (120/π³) sin(πs/2)/s⁴ - 1/s → 0` as `s → 0+` | **proved** (`rungA2T`, wave 16) |

The sub-rungs of B (`LadderB.lean`).  `f = I₀K₀³`, `g = I₀²K₀²`,
`hjF x = ∫₀^∞ J₀(xt) f(t) t dt`, `ajG x = x ∫₀^∞ J₁(xt) g(t) dt`,
`pairS s = ∫₀^∞ hjF(x) ajG(x) x^{1-s} dx`.

| sub-rung | statement | status |
|---|---|---|
| BP | `pairS s - 72/s⁵ → R₆,₂/2 + (3/20) ζ(5)` as `s → 0+` | **open** (the logarithmic Hankel pairing) |
| BM | `pairS s - 72/s⁵ → (π⁵/16) D₀₁` as `s → 0+` | **reduced** (wave 27) to `ZhouF`, `ZhouG`, `LimBM`: `rungBM_of_zhou` |
| ZhouF | `hjF (xm y) = (π²/16) Zax y` for `y > 0` | **proved** (waves 29 to 38): `zhouF`. `L₅ f = 0`; the Hankel dual and `L₃′ hjF = 0` (`uF_zero`); the pull-back `hjF(xm y) = (a + by + cy²) Zax y`; the cusp `y → ∞` (`a = a₀ = ∫ t I₀K₀³`, `b = c = 0`); the cusp `x → ∞` on both sides (`x² hk(θ²f) → 6` and `→ 96a₀/π²`), so `a₀ = π²/16` (`a0_pi_sq`) |
| ZhouG | `ajG (xm y) = (π²/2) 𝒜₁(y)` for `y > 0` | **proved** (waves 29, 39 to 47): `zhouG`; so **`rv6_of_rungBP : RungBP → μ₆ = (648/π⁶) L(f, 5)`** |
| LimBM | `∫ g₄ 𝒜₁ xm^{-s} - ∫ e^{-πs/(6y)}/(162y⁶) → D₀₁` as `s → 0+` | **proved** (wave 28): `limBM`; so `rungBM_of_zhou2 : ZhouF → ZhouG → RungBM` |

C1 and C2″ together are `D01_eq_modular`:
`D₀₁ = (12/(5π⁵)) ζ(5) + (1152/(5π²)) ∫₀^∞ Ψ^W(iy) y⁴ dy`, with no hypotheses.

## Proved so far

| wave | files | content |
|---|---|---|
| 1 | `MellinSeries`, `Psi` | termwise Mellin transform of a `q`-series; `σ₁(n) ≤ 4 n^{5/4}`; rung D′ |
| 2 | `EisAxis` | `E₄(i/y) = y⁴ E₄(iy)`, `E₂(i/y) = -y² E₂(iy) + 6y/π` from Mathlib's Eisenstein series |
| 3 | `QSeries`, `Regroup`, `Arith`, `Dirichlet`, `Fricke6` | `q`-series calculus on the imaginary axis; regrouping a double series by the product of its indices; `Σ_{mn=N} σ₃(m)σ₃(n) n = Σ_{mn=N} σ₁(m)σ₁(n) n³`; `Σ σ₃(n)/n⁵ = (π²/6) ζ(5)`, `Σ σ₁(n)/n⁵ = (π⁴/90) ζ(5)`; the Fricke relations of `g₄` and `𝔊` |
| 4 | `PhiKernel`, `Interchange` | the interchange of Lemma 5.1 of the paper (Tonelli, regrouping, the arithmetic identity) |
| 5 | `Eichler`, `Eichler2`, `Bilin`, `RungC1`, `C4` | the partial Eichler integral `T(a) = ∫_a^∞ t S₃(t) dt` and its inversion formula; the two forms of `𝒜₁`; `∫ x² T = ζ(5)/(24π³)`; the Fricke split; `c₄(n)` as divisor sums; **rung C1** |
| 6 | `QCalc`, `DEInv`, `PsiW`, `RungC2`, `Ladder3` | termwise differentiation of a `q`-series, integrability of `qa C y · y^k`, the Cauchy product; the inversion formula of `D E₂`; the Fricke substitution in an integral; the moments of `𝔉` (`∫ 𝔉 y² = 0`, `∫ 𝔉 y⁴ = ζ(5)/(144π)`, `∫ 𝔉 D𝔉 y⁵ = (5/(4π)) ∫ 𝔉² y⁴`); **rungs C2″ and D″**; the ladder from the Bessel side |
| 7 | `Ser`, `Ramanujan`, `Level6`, `EtaRec` | `θ = X d/dX` on `ℝ⟦X⟧`; uniqueness of the coefficients of a `q`-series; `(2πi)⁻¹ d/dz` on the imaginary axis; Ramanujan's identities for `E₂, E₄, E₆` in `ℝ⟦X⟧` from Mathlib's; the nine relations at level 6 by a closed linear system under `θ`; the logarithmic derivative of the truncated eta product; **rung E″**; `rv6_of_bessel` |
| 8 | `BesselI`, `BesselK`, `BesselW`, `BesselR` | `I₀' = I₁`, `(t I₁)' = t I₀`; `K₁`, `K₀' = -K₁`, `(t K₁)' = -t K₀`; `e^{-t} ≤ t K₁ ≤ 1`; the Wronskian `I₀K₁ + I₁K₀ = 1/t`; `I₀ ≤ cosh`, `I₁ ≤ sinh`, `K₀ > 0`; `I₀ ≤ e^t` and `I₁K₀ ≤ 1/t` (from the Wronskian); `K₀(t) ≤ e^{-t}√(π/(2t))`, `K₀(t) ≤ log(1 + 2/t)`; **`I₀² I₁ K₀⁵` is integrable on `(0, ∞)` and `R₆,₂ > 0`** |
| 9 | `BesselJ` | `J₀' = -J₁`, `(t J₁)' = t J₀`, `J₁' = J₀ - J₁/t`; `J₀² + J₁² ≤ 1` on `t ≥ 0`; the energy `E = tJ₀² + tJ₁² - J₀J₁ + J₀²/(2t)` with `E' = -J₀²/(2t²)` and `J₀(t)² ≤ E(1)/t` for `t ≥ 1`; **the integrand of the walk side is integrable on `(0, ∞)`** |
| 10 | `Laplace`, `LogInt` | `lapl φ δ = ∫₀^∞ e^{-δt} φ(t) dt`: integrability, differentiation in `δ`, integration by parts; **`∫₀^∞ e^{-δt} J₀(at) dt = 1/√(a² + δ²)`** (from the two derivative formulas: `(a² + δ²) L' = -δ L`, so `(a² + δ²) L²` is constant); **`∫₀^∞ (e^{-t} - e^{-δt} J₀(at)) dt/t = log(δ + √(a² + δ²)) - log 2`** for `a ≥ 0`, `δ > 0` |
| 11 | `BesselInt` | **Bessel's integral** `J₀(x) = ∫₀¹ cos(x cos 2πθ) dθ`, `J₁(x) = ∫₀¹ sin(x cos 2πθ) cos 2πθ dθ` (`x ≥ 0`): both pairs solve `A' = -B`, `(xB)' = xA`, and a solution with zero data at `0` vanishes on `[0, ∞)` |
| 12 | `CharFun` | invariance of a period integral under shifts; `J₀(t‖z‖) = ∫₀¹ cos(t (Re z cos 2πθ - Im z sin 2πθ)) dθ`; Lebesgue measure on `[0,1]⁵` as a product measure; **the characteristic function of the walk**, `∫_{[0,1]⁵} J₀(t ‖1 + Σ e(τ_j)‖) dτ = J₀(t)⁶` |
| 13 | `CubeLog`, `RungA1` | the exchange `∫_{[0,1]⁵} log(δ + √(‖X‖² + δ²)) = log 2 + ∫₀^∞ (e^{-t} - e^{-δt} J₀⁶) dt/t` (Fubini on `cube × (0, ∞)`); the damping removed on the walk side (dominated convergence); `X ≠ 0` almost everywhere on the cube; a limit of an antitone sequence of integrable functions with integrals bounded below is integrable; **rung A1**; `rv6_of_A2_B` |

| 14 | `KZero` | `E(x) = ∫₀^∞ exp(-x e^u) du` with `E' = -e^{-x}/x`; `0 ≤ E(t/2) - K₀(t) ≤ t/2`; the constant `eulerW = E(1) - ∫₀¹ (1 - e^{-w}) dw/w`; **`|K₀(t) + log(t/2) - eulerW| ≤ t/2`** for `t > 0` |
| 15 | `LadderA2` | the five sub-rungs of A2 stated (each checked numerically from the definitions first); **`rungA2_of_subrungs`**: they imply `RungA2` (multiply the rotation formula by `e^{-a₀ s}`, subtract `1/s`, let `s → 0+`; limits along the right neighbourhoods of `0` and their uniqueness); `rv6_of_A2sub_B` |
| 16 | `TrigA2` | **sub-rung A2T**: with `x = πs/2` the expression is `(π/2) N(x)/x⁶`, `N = 45 sin x - 45 x cos x - 15 x² sin x - x⁵`; `-x⁷/14 ≤ N(x) ≤ 0` on `x ≥ 0` from `N' = 5x N₁`, `N₁' = 3x (sin x - x)` and `x - x³/6 ≤ sin x ≤ x`; so the expression is `O(s)` |
| 17 | `MellinU` | `integrable_mul_exp_of_bounds`: `g(u) e^{σu}` is integrable on `ℝ` if `|g| ≤ A (2 - u)^b` on `u ≤ 0` and `|g| ≤ B e^{-αu}` on `u > 0`, `0 < σ < α`; the bounds for `I₀^a K₀^b`, `I₀² I₁ K₀⁵`, `J₀⁶` at `e^u`; hence every Mellin integrand of the ladder is integrable for `0 < σ < 3` |
| 18 | `RungA2P` | **sub-rung A2P**: `φ(u) = I₀(e^u)³ K₀(e^u)⁵ e^{su}` has `φ' = 8 P-integrand - 5 M₂,₄-integrand + s M₃,₅-integrand` (the Wronskian) and `φ → 0` at `±∞`, so `∫ φ' = 0`; `(8/5) P(s) → R₆,₂` by dominated convergence |
| 19 | `PoleM`, `RungA2M` | **sub-rung A2M**: reflection `u = a₀ - y`; `∫₀^∞ y^b e^{-sy} dy = b!/s^{b+1}` (Mathlib's Gamma integral); `|I₀^a K₀^b (e^{a₀-y}) - y^b| ≤ D e^{-y/2}` for `y ≥ 0` from `|K₀(t) - (a₀ - log t)| ≤ t/2`; `I₀^a K₀^b ≤ t^{-b}` on the other half-line |
| 20 | `RungA2N` | **sub-rung A2N**: `N(s) - 1/s = ∫_{u ≤ 0} (j - 1) e^{su} + ∫_{u > 0} j e^{su}` (`j(u) = J₀(e^u)⁶`), dominated convergence on each half-line, and `∫_{u ≤ 0} (j - 1) + ∫_{u > 0} j = eulerW - (walkSide - log 2)` by the substitutions `t = e^u` on `ℝ` and `w = e^u` on `u ≤ 0` (Mathlib's change of variables); `rv6_of_A2R_B` |

| 21 | `CKernel`, `CJSeries`, `CKZero`, `HAgree` | `J₀` on `ℂ`: `cJ0 z = (2/π) ∫₀^{π/2} cos(z sin t) dt`, entire, with its power series by termwise integration, so `cJ0 x = J₀(x)` and `cJ0 (iy) = I₀(y)`; `K₀` on the right half-plane (`cK0`); the two forms `hE` (for `Re z > 0`) and `hK` (for `Im z > 0`) of `H₀⁽¹⁾`, with `Re hE(x) = J₀(x)`, `hK(iy) = -(2i/π) K₀(y)`, `‖hK z‖ ≤ (2/π) K₀(Im z)`; **`hE_eq_hK`** on the open quadrant (Cauchy on `[-R, 0] × [0, π/2]` for `e^{z sinh w}`) |
| 22 | `GPoly`, `RotRect`, `RotSides`, `RungA2R` | `G(J, H) = (3/8) J H⁵ - (15/8) J² H⁴ + (5/2) J³ H³` with `Re G(J, H) = J⁶` for real `J = Re H` and its value on the imaginary axis (two certificates modulo `i² + 1`); `‖J₀(z)‖ ≤ I₀(Im z)`; Cauchy's theorem for `G(J₀, H₀⁽¹⁾)(e^w) e^{sw}` on `[-R, R] × [0, π/4]` and `[-R, R] × [π/4, π/2]`; the vertical sides are `≤ K e^{(s-δ)U}` (`sin y ≥ 2y/π`, the majorant `y^{-δ}`); real parts at finite `R`, then `R → ∞`; **sub-rung A2R**, **`rungA2`**, **`rungA`**, **`mu6_eq_bessel`**, **`rv6_of_B`** |
| 24 | `AxisEv`, `ModAxis` | power series evaluated at `q = e^{-2πy}` (`evA`: additive, multiplicative, `X ↦ X^d`); the five relations of `Level6.lean` among `E₂`, `E₄` on the axis; `Zax`, `Uax`, `Pax`, `Eax` from `E₂(idy)` with **`Pax_sq`** (`P² = 16Z² + 320ZU + 1024U²`), the differential system **`Z' = -2πZE`, `U' = -2πU(E + P/4)`, `E' = -2π(E²/2 - 4ZU - 32U²)`**, and **`g4_eq_UP`** (`g₄ = 8UP`) |
| 25 | `QTail`, `EtaForm` | a tail bound for `q`-series and limits at the cusp; **`Zax_eq_exp`, `Uax_eq_exp`**: `Zax`, `Uax` are exponentials of explicit `q`-series in `qb = Σ (σ₁(n)/n) qⁿ` (the eta quotients, without eta), hence **`Zax_pos`, `Uax_pos`** |
| 26 | `FrickeAx`, `XMod` | the Fricke relations `Zax(1/(6w)) = 48w² Uax(w)`, `Pax(1/(6w)) = 6w² Pax(w)`; **`Pax_pos`**; the Hauptmodul **`xm = 8 exp((lgU - lgZ)/2)`** with `xm² = 64U/Z`, `log xm = log 8 - πy + 3(qb(y) - qb(2y) + qb(3y) - qb(6y))`, **`xm' = -(π/4) Pax xm`**, **`xm(y) xm(1/(6y)) = 8`**, both cusps, and **`image_xm`** (a decreasing bijection of `(0, ∞)`) |
| 27 | `BMReduce` | **`pairS_eq_JS`**: under Zhou's parametrisations, `pairS s = (π⁵/16) ∫₀^∞ g₄ 𝒜₁ xm^{-s} dy` for every `s` (Mathlib's change of variables; no integrability needed); the Gamma integral `∫₀^∞ e^{-a/y} y⁻⁶ dy = 24/a⁵` and `72/s⁵ = (π⁵/16) ∫ e^{-πs/(6y)}/(162y⁶)`; **`rungBM_of_zhou`**, **`rv6_of_zhou`** |
| 28 | `BMBounds`, `LimBM` | explicit bounds with explicit constants: the tail bound at any base point, `log xm(y) = π/(6y) - 3 Wq(1/(6y))`, `1/xm ≤ e^{πy + 12 qb 1}`, `|g₄| ≤ 640 S₃ e^{-2π(y-1)}`, `|𝒜₁| ≤ 80 T(1)` (`y ≥ 1`), the pole part `|xm^{-s} - e^{-πs/(6y)}|/(162y⁶) ≤ K` on `(0, 1]`; continuity; integrability of the integrand of `D₀₁`; dominated convergence on `(0, 1]` and on `(1, ∞)`: **`limBM`**, **`rungBM_of_zhou2`**, **`rv6_of_zhou2`** |
| 29 | `BesselL5` | the ladder of a product of four Bessel factors, `θeₖ = (k+1)eₖ₊₁ + (5-k)t²eₖ₋₁` (`θ = t d/dt`, from `I₀' = I₁`, `(tI₁)' = tI₀`, `K₀' = -K₁`, `(tK₁)' = -tK₀`; no Wronskian); the θ-chains of `f` and `g` as `HasDerivAt` statements on `t > 0`; **`l5_fB`**, **`l5_gB`**: `θ⁵ - 4t²(5θ³ + 15θ² + 18θ + 8) + 64t⁴(θ + 2)` annihilates `f = I₀K₀³` and `g = I₀²K₀²` (it is `5! e₅ = 0`) |
| 30 | `HankelDom`, `HankelDomF` | `K₁(t) ≤ e^{1-t} K₁(1)`; `√t (1 + log(2/t))³ ≤ 343 √2`; the class `HDom` (`√t |φ| ≤ C` on `(0, 1]`, `|φ| ≤ C tᴺ e^{-t}` on `[1, ∞)`), closed under sums, constant multiples and `tⁿ`, containing every product of one of `I₀, tI₁` and three of `K₀, tK₁`; for `φ ∈ HDom`: `tʲ φ g` integrable on `(0, ∞)` (`j ≥ 1`, `g` bounded), `t² φ g → 0` at both ends; `∫₀^∞ F' = 0` when `F` vanishes at both ends; **`hdom_thF0 … hdom_thF5`** |
| 31 | `HankelIBP`, `HankelRelF` | the Hankel transform `hk ψ x = ∫₀^∞ J₀(xt) ψ(t) t dt` (`hjF = hk fB`); two integrations by parts (against `J₀(xt)` and against `(xt) J₁(xt)`); **`hk_theta2`**: `hk((θ + 2)² φ) = -x² hk(t² φ)` for a chain in `HDom`; **`hk_relation_F`**: `(x⁴ + 20x² + 64) A₅ + (140x² + 896) A₄ + (392x² + 4864) A₃ + (560x² + 12800) A₂ + (416x² + 16384) A₁ + (128x² + 8192) A₀ = 0`, `A_k = hk(θᵏ f)(x)`, `x ≥ 0` |
| 32 | `HankelDeriv` | **`hasDerivAt_hk`**: `(hk ψ)'(x) = -(2 hk ψ x + hk (θψ) x)/x` for a chain in `HDom` and `x > 0` (differentiation under the integral sign with the majorant `t² |ψ|`, then the first integration by parts), i.e. `ϑ hk(ψ) = -hk((θ + 2)ψ)`; `hasDerivAt_hk_thF0 … 4`: `A_{k+1} = -(ϑ + 2) A_k` |
| 33 | `HankelODEF` | **`uF_eq`**: `L₃′ hjF = x² (c₁ + c₂ log x)` on `(0, ∞)`: with `A_k = hk(θᵏ f)`, `uF = L₃′ hjF` and `wF = (ϑ - 2) uF` satisfy `x uF′ - 2uF = wF`, `x wF′ - 2wF = 0` (the second is `hk_relation_F`); `ode_theta_two`, `ode_theta_two_log` solve the two first-order equations (generated by `tools/gen_hankelodef.py`) |
| 34 | `HankelTaylor`, `HankelZeroF` | **`uF_zero`**: `L₃′ hjF = 0` on `(0, ∞)`. `hk_taylor`: `hk ψ x = hk ψ 0 - (x²/4) hk(t²ψ) 0 + O(x³)` (from `|J₀(z) - 1 + z²/4| ≤ z³`); the moments `a_k = ∫ t θᵏf`, `b_k = ∫ t³ θᵏf` satisfy `a_{k+1} = -2a_k`, `b_{k+1} = -4b_k` (the first integration by parts at `x = 0`) and the `s = 0` relation of `L₅` (`∫ θ⁵f/t = 0`, as `θ⁴f = t²ψ₄ → 0` at both ends), which kill the `x⁰`, `x²` terms of `uF`; so `|uF x| ≤ Kx³` and `c₁ = c₂ = 0` (`HankelZeroF` generated by `tools/gen_hankelzerof.py`) |
| 35 | `PullbackF` | **`hjF_xm_quad`**: `hjF(xm y) = (a + by + cy²) Zax y` for `y > 0`. `P′ = -2π(EP + 40ZU + 256U²)` (`hasDerivAt_Pax`, from `P² = 16Z² + 320ZU + 1024U²`); `d/dy A_k(x(y)) = (π/4) P (2A_k + A_{k+1})`; with `h₀ = A₀/Z`, `D³h₀ = -(π³/256) P Z uF(x) = 0` (certificates modulo `ZW = 1`, `P² = Q`, `x² = 64UW`, generated by `tools/gen_pullbackf.py`) |
| 36 | `ZhouFa0` | **`zhouF_a0`**: `hjF(xm y) = a₀ Zax y` for `y > 0`, `a₀ = hk thF0 0 = ∫ t I₀K₀³` (`hk_thF0_zero`): as `y → ∞`, `hjF(xm y) → a₀` (`hk_taylor`, `xm → 0`) and `Zax → 1`, and a quadratic with a limit is constant (`quad_tendsto`). `zhouF_of_const : a₀ = π²/16 → ZhouF`; `rv6_of_a0 : RungBP → a₀ = π²/16 → ZhouG → μ₆ = (648/π⁶) L(f, 5)` |
| 37 | `CuspBesselF` | **`tendsto_x2_hk_thF2`**: `x² hk(θ²f)(x) → 6` as `x → ∞`. One integration by parts with `F = θ²f · xtJ₁(xt) + θ³f · (J₀(xt) - 1)` (the `J₁` terms cancel) gives `x² hk(θ²f)(x) = ∫ (θ⁴f/t)(1 - J₀(xt)) dt`; `J₀ → 0`, dominated convergence, and `∫ θ⁴f/t = -θ³f(0+) = 6` (`e^{-t} ≤ tK₁ ≤ 1`) |
| 38 | `CuspModF` | **`zhouF`**, **`a0_pi_sq`**: along `X(w) = xm(1/(6w)) = 8/xm(w)`, `X² hjF(X) = 48a₀w²Z(w)`; uniqueness of derivatives gives `X² hk(θ²f)(X) = m2F(w)`, explicit in `Z, E, U, P, 1/P`, and `m2F → 96a₀/π²` (`w²E, w²U → 0` from the `q`-series tail); with wave 37, `a₀ = π²/16` (`integral_t_I0_K0_cube`); **`rv6_of_zhou3 : RungBP → ZhouG → μ₆ = (648/π⁶) L(f, 5)`** (generated by `tools/gen_cuspmodf.py`) |
| 39 | `LaplaceIK` | `laplace_I0`, `laplace_K0`: `I₀(t)e^{-t} = ∫₀² e^{-ts} ρ_I(s) ds`, `K₀(t)e^{t} = ∫₀^∞ e^{-tr} ρ_K(r) dr`, `ρ_I = 1/(π√(s(2-s)))`, `ρ_K = 1/√(r(r+2))` (from `besselI0_eq_poisson` and two substitutions) |
| 40 | `LaplaceP` | **`laplace_P`**: `I₀(t)K₀(t) = ∫₀^∞ e^{-tw} ν(w) dw` with `ν = ρ_I ∗ ρ_K`; `|ν(w) - 1/2| ≤ w²` on `(0, 1]` (`abs_nuP_sub_half_le`) |
| 41 | `LaplaceDecay` | the moments: `t^{m+1} M_m(t) ≤ m! 2^{m+1}`; the chain `pB₀ = I₀K₀`, `pB_{j+1} = θ pB_j`: for all `t > 0`, `|t pB_j| ≤ 2, 4, 20, 148` and `|t³(pB_j + pB_{j+1})| ≤ 124, 1014, 11286` (the cancellation `ν(0) = 1/2` drops out of the sums) |
| 42 | `AJ` | the `J₁` transform `AJ ψ x = x ∫₀^∞ J₁(xt) ψ(t) dt` (`ajG = AJ g`) on `PDom` (`√t|ψ|` bounded on `(0, 1]`, `t²|ψ|` on `[1, ∞)`); **`hasDerivAt_AJ`** (R1: `(AJ ψ)' = -AJ(θψ)/x`), **`AJ_theta2`** (R2: `AJ(θ²φ) + 2 AJ(θφ) = -x² AJ(t²φ)` when `t⁴|φ|` is bounded) |
| 43 | `DomG`, `AJODEG` | `θᵏ g` (`k ≤ 5`) and the chains `(θ+2)²g`, `(θ+2)³g`, `-θ⁵g/(4t²)` with their `θ`, `θ²` in `PDom` (generated by `tools/gen_domg.py`); with `A_k = AJ(θᵏ g)`, **`AJ_rel`**: `64 θ(θ+2)³(θ+4) A + 4x² θ(θ+2)P₃(θ) A + x⁴ A₅ = 0`, and **`uG_eq`**: `uG = x²A₄ + 4(5A₄ + 15A₃ + 18A₂ + 8A₁) + 64x⁻²(A₄ + 6A₃ + 12A₂ + 8A₁) = c x²` (generated by `tools/gen_ajodeg.py`) |
| 44 | `ZeroG` | **`uG_zero`**: `uG = 0` on `(0, ∞)`. Near `0`, `|θ⁴g| ≤ 384t²u⁴`, `|θ⁵g| ≤ 2336t²u⁴` with `u = (e + I₁(2))(1 + log(2/t))` and `tu⁴` bounded; one integration by parts gives `AJ(θ⁴g)(x) = ∫₀^∞ J₀(xt) θ⁵g(t)/t dt → 0` (`AJ_thG4_eq`, `tendsto_AJ_thG4`), and `|AJ ψ x| ≤ x‖ψ‖₁` gives `c = lim(c - A₄) = 0` (`uG_c_zero`) |
| 45 | `PullbackG` | **`vG0_xm_quad`**: `v₀(xm y) = (a + by + cy²) Zax y` for `y > 0`, `v₀ = -AJ(θg)/x² = ajG′/x`. With `v_k = -AJ(θ^{k+1}g)/x²`, `uG = 0` is the operator of `uF = 0` on the `v_k` and R1 is the derivative relation of `hk(θᵏf)`, so the pull-back of wave 35 is copied with `A_k → v_k` (generated by `tools/gen_pullbackg.py`). Numerically `a = c = 0`, `b = π/4` to 15 digits |
| 46 | `SmallG` | **`vG0_c_zero`**: `v₀(xm y) = (a + by) Zax y`. `|J₁(u)| ≤ u/2`; for `0 < x ≤ 1/2` the integrand of `AJ(θg)(x) = ∫ J₁(s) θg(s/x) ds` is below `K x²/((s+x)(s+1))`, whose integral is `K x²(-log x)/(1 - x)`, so `|v₀(x)| ≤ 2K(-log x)`; along `xm`, `-log xm(y) ≤ πy + 1` for large `y`, so `v₀(xm y)/y² → 0` |
| 47 | `CuspG`, `ZhouG` | **`cusp_ab`**: `a = 0`, `b = π/4`. `θ²g → 2` at `0+`, so `AJ(θ²g)(x) = 2 + ∫ J₀(xt) θ³g/t → 2` as `x → ∞`; along `X = xm(1/(6w))`, `-AJ(θg)(X) = (48aw² + 8bw) Zax w`, and differentiating both sides gives `(96aw + 8b) → 2π`. **`zhouG`**: `d/dy ajG(xm y) = -(π²/2) y g₄(y)` (R1, `xm² Zax = 64 Uax`, `g₄ = 8 Uax Pax`), `t g₄` integrable, `ajG(xm y) → 0`. **`rv6_of_rungBP`** |
| 48 | `BPIbp`, `BPProd` | `x² hjF x = ∫ F₂(t)(1 - J₀(xt)) dt`, `ajG x = ∫ G(t)(1 - J₀(xt)) dt`; the product formula `J₀(a)J₀(b) = ∫₀¹ J₀(\|a + b e(θ)\|) dθ` |
| 49, 50 | `BPKernel`, `BPHs` | `j(s)`, its scaling, `k_s = j(s)(τ^s + t^s - M_s)`; `h_s(w) = Σ b_k² w^k`, `0 ≤ h_s(w) ≤ (s²/2) w` on `[0, 1)` |
| 51 to 54 | `BPGauss`, `BPRclosed`, `BPEuler`, `BPGammaRatio`, `BPQexp` | `s j(s) = 2^{-s} Γ(1 - s/2)/Γ(1 + s/2)` (polar coordinates, Fubini); `Q(s) = e^{a₀ s} s j(s) = exp ℓ(s)`, `\|Q - 1 - ζ(3)s³/12 - ζ(5)s⁵/80\| ≤ s⁶` |
| 55 to 58 | `BPPhi`, `BPLam`, `BPMellin`, `BPLamPhi` | `ℓ′ = Φ`; `Λ(v)`, `T₁`, `E(s)`, `E/s⁴ → ζ(5)/32`; `j(u)j(s-u) = j(s)[s/(u(s-u)) - Λ(-u) - Λ(u-s)]`; **`Λ(0) + Λ(-s) = Φ(s)`**, `2Λ(0) = Φ - sT₁ - E` |
| 59, 60 | `BPModel`, `BPFubini` | the model of `θ²f`, `θg` near `0`; **`pairS_eq_fubini`**: `pairS(s) = j(s) ∫_τ F₂ ∫_t G (min^s - k_H)` |
| 61, 62 | `BPMin`, `BPH` | `∫ F₂ ∫ G min^s = s B(s)`, `B = (4/5) P + (3/5) s M₃₅` (Wronskian); `k_H ≤ (s²/2)(min/max)² max^s` and the inner bound; **`pairS_eq_sB_sub_H`** |
| 63, 64 | `BPHm`, `BPD` | **`hM_eq`**: `H_m(s) = 24[Λ(0)(a₀²/s + 2a₀/s² + 2/s³) + T₁(a₀/s + 1/s²)]`; **`hH_sub_hM_le`**: `\|H - H_m\| ≤ K s²` |
| 65 | `BPAsm` | **`pairS_decomp`**, **`rungBP`**, **`rv6`**: `μ₆ = (648/π⁶) L(f, 5)` with no hypotheses |
| 23 | `LadderB` | Rung B cut into two evaluations of one pairing: `hjF`, `ajG`, `pairS`; the sub-rungs `RungBP`, `RungBM`, stated after every step of the plan for both had been checked numerically from the definitions (24 criteria; the pairing at `s = 0` from the Bessel integrals alone to ten digits, Zhou's parametrisations to twenty); **`rungB_of_PM`** (a function has one limit), **`rv6_of_PM`** |

## Plan by rung

**E″.**  Done (wave 7), by power series and without the valence formula at level six:
Ramanujan's three identities at level one (Mathlib) restricted to the imaginary axis and read as
identities of coefficients; `X ↦ X^d`; nine relations among `E₂, E₄, E₆` at `X, X², X³, X⁶`, whose
differences satisfy `θR = M R` with `M(0)` having eigenvalues `0, 2, 3, 6` only; the first-order
equation `12 θG = (Σ_{d ∣ 6} d E₂(X^d)) G` for `G = Σ psiW(n) Xⁿ`; the same equation for the eta
product from its logarithmic derivative.

**Bessel calculus.**  Done (wave 8): the derivative formulas and the Wronskian for the functions
of `Defs.lean`; the bounds `I₀ ≤ e^t`, `I₁K₀ ≤ 1/t`, `K₀(t) ≤ e^{1-t} K₀(1)` (`t ≥ 1`),
`K₀(t) ≤ log(1 + 2/t)`; the integrability of `I₀² I₁ K₀⁵` on `(0, ∞)`.  `R₆,₂` of `Defs.lean` is a
convergent positive integral (a Bochner integral of a non-integrable function would be `0`).

**A1.**  Done (waves 9 to 13).  The calculus and decay of `J₀`; the Laplace transform of `J₀` and
the logarithm formula with the damping factor `e^{-δt}`; Bessel's integral; the characteristic
function of the walk on the cube; then, for every `δ > 0`, the identity
`∫_{[0,1]⁵} log(δ + √(‖X‖² + δ²)) = log 2 + ∫₀^∞ (e^{-t} - e^{-δt} J₀⁶) dt/t` between bounded
continuous integrands.  The right side stays bounded as `δ → 0`; the integrand on the left is
`≤ log 8` and equals `log 2δ` where `X = 0`; so `{X = 0}` is a null set, `log ‖X‖` is integrable
on the cube (monotone convergence), and the two limits agree.  No change of variables on the cube
and no circle average was needed.

**A2.**  Done (waves 14 to 22).  `walkSide = (30/π⁴) R₆,₂`.  The proof keeps `s` real and small
and never continues a Mellin transform analytically: the constant `eulerW` and
`K₀(t) = a₀ - log t + O(t)` at `0` (wave 14; the constant is never identified with Euler's, it
cancels); the reduction to five sub-rungs (wave 15); A2T, A2P, A2M, A2N (waves 16 to 20); A2R
(waves 21 and 22).  A2R is the rotation of the contour, done in `w = log z` with real parts taken
at finite `R`, so that no decay of `Y₀` on the real axis is used: `J₀` and `H₀⁽¹⁾` at complex
arguments from integral representations (`hE` on `Re z > 0`, `hK` on `Im z > 0`, equal on the
open quadrant by Cauchy's theorem for `e^{z sinh w}`); two rectangles with a common side at
`Im w = π/4`; the vertical sides bounded by the Mellin integrands themselves through
`‖J₀(z)‖ ≤ I₀(Im z)` and `‖H₀⁽¹⁾(z)‖ ≤ (2/π) K₀(Im z)`.

**B, the one rung left.**  `D₀₁ = (8/π⁵) R₆,₂ + (12/(5π⁵)) ζ(5)`: Sections 3 and 4 of the paper.
Cut (wave 23) into BP and BM above.  The same regulator `x^{-s}` is used on both sides, so the
rung is the uniqueness of one limit and no constant can be lost between two cutoffs.  Checked
numerically from the Lean definitions before the cut was made: the two sub-rungs, Zhou's two
parametrisations, the calculus of `x` and the Fricke forms (BM 2 and the Fricke part of BM 1), the
two asymptotics at the cusp in BM 4, and all of BP.  The identities derived by hand in wave 23 (the
four identities for `θZ`, `θU`, `θE`, `g₄`, the quadratic relation in BM 1, and the operator
identities of BM 3 and BM 4) were checked exactly by a program in wave 24 (PREREG2 Addendum 131),
and BM 1, BM 2 and the exact part of BM 5 are now proved in Lean (waves 24 to 27).

*BM, the modular side.*  No eta products: with `e_d = E₂(i d y)`,

`Z = (e₁ - 4e₂ - 3e₃ + 12e₆)/6`,  `U = (-e₁ + e₂ + 3e₃ - 3e₆)/24`,  `P = -e₁ + 2e₂ - 3e₃ + 6e₆`,  `x = 8 √(U/Z)`,

and the one quadratic relation of `Level6.lean` among the four series is
`P² = 16Z² + 320ZU + 1024U²`, that is `P = (Z/2) √((x²+4)(x²+16))`.

1. *The calculus on the axis.*  The relations of `Level6.lean` evaluated at `q = e^{-2πy}`;
   `θZ = ZE`, `θU = U(E + P/4)`, `2θE - E² = -8ZU - 64U²`, `g₄ = 8UP` (`E = θ log Z`,
   `θ = q d/dq`); the Fricke forms `Z(iy) = 48 y'² U(iy')`, `P(iy') = 6y² P(iy)` (`y' = 1/(6y)`);
   `U, Z, P > 0`.
2. *The variable `x`.*  `x' = -(π/4) P x`, decreasing from `∞` to `0`, `x(y) x(1/(6y)) = 8`,
   `log x(y) = π/(6y) + O(e^{-π/(3y)})`.
3. *The equation on the Bessel side.*  `f` and `g` are annihilated by the symmetric fourth power
   `θ⁵ - 4t²(5θ³ + 15θ² + 18θ + 8) + 64t⁴(θ + 2)` of the Bessel operator (`θ = t d/dt`).  Its
   Hankel dual is `(ϑ - 2)² L₃` with `L₃ = x⁴(ϑ+2)³ + 4x²(ϑ+1)(5ϑ²+10ϑ+8) + 64ϑ³` (`ϑ = x d/dx`),
   every integral absolutely convergent; the kernel of `(ϑ - 2)²` is excluded at `x → ∞`.  For
   `g` the same through `ajG`, whose `ϑ`-derivatives are transforms of `θ^k g`.
4. *The pull-back.*  `L₃` is `256/σ` times the symmetric square of `∂² + x²(x²+8)/256`, `∂ = σϑ`,
   `σ = √((x²+4)(x²+16))/16`, and `d³/dy³ [(a∘x)/Z] = -(2π)³ Z² (σ/256) (L₃a)∘x` for every `a`.
   So a solution is `Z (c₁ + c₂y + c₃y²)`, and the constants are read off at the cusp `y → 0`
   from `x² hjF = 3 log²x + o(1)` and `x · ajG' = 2 log x + o(1)`:
   `hjF(x(y)) = (π²/16) Z(iy)` and `ajG(x(y)) = (π²/2) 𝒜₁(y)` (Zhou's parametrisations).
5. *The limit.*  The substitution `x = x(y)`; `∫₀^∞ y⁻⁶ e^{-πs/(6y)} dy/162 = (16/π⁵) · 72/s⁵`;
   dominated convergence.

   State: **all five items are proved** (waves 24 to 47): `limBM`, `zhouF`, `zhouG`, so `RungBM` holds
   and `rv6_of_rungBP` needs `RungBP` only.  The history of item 3 follows.
   Items 1, 2 and 5 were proved in waves 24 to 28: `rungBM_of_zhou2 : ZhouF → ZhouG → RungBM`.
   Item 3 has begun: the fifth-order equation of `f` and of `g` is proved (wave 29, `l5_fB`,
   `l5_gB`), and for `f` its Hankel dual at fixed `x` (waves 30, 31, `hk_relation_F`); next the
   `x`-derivative of `hk`, which turns that relation into `(ϑ - 2)² L₃′ hjF = 0`.  Left: the Hankel duals and the constants of item 3, and item 4, for `f` (`ZhouF`)
   and for `g` (`ZhouG`).

*BP, the Bessel side.*  Real variables only: no contour and no Mellin inversion.

   State: **proved** (waves 48 to 65, `rungBP`).  The proof follows the plan below with one change in
   item 4: the model is the integral over `(0, 1]²` of `3 g_L(τ) g_L(t) k_H`, `g_L = 2(a₀ - log t)/t`,
   computed exactly (`hM_eq`), and `|H - H_m| ≤ K s²` (`hH_sub_hM_le`) comes from `k_H ≤ (s²/2)(min/max)² max^s`
   and power bounds `|G| ≤ C t^{-5/4}`, `|G - g_L| ≤ C t^{-1/4}`, `|F₂ - 3 g_L| ≤ C τ^{-1/4}`.

1. `hjF x = x⁻² ∫ F₂(t)(1 - J₀(xt)) dt` and `ajG x = ∫ G(t)(1 - J₀(xt)) dt`, with `F₂ = (t f')' > 0`
   and `G = -g' > 0` (two integrations by parts).
2. The kernel: `∫₀^∞ (1 - J₀(xτ))(1 - J₀(xt)) x^{-1-s} dx = j(s) [min^s - max^s h_s((min/max)²)]`,
   `h_s(w) = mean_θ |1 - √w e^{iθ}|^s - 1`, `0 ≤ h_s(w) ≤ C s² w`,
   `j(s) = ∫₀^∞ (1 - J₀(y)) y^{-1-s} dy` (the product formula of `J₀`).
3. By Tonelli, `pairS s = R(s) (B(s) - H_s/s)` with `R = s j`,
   `B(s) = -∫ f' g t^s dt = (4/5) ∫ I₀²I₁K₀⁵ t^s dt + (3/5) s ∫ I₀³K₀⁵ t^{s-1} dt` (its expansion
   is sub-rungs A2M and A2P) and `H_s = ∫∫ F₂(τ) G(t) max^s h_s`.
4. `H_s = 12 [T₀ (2/s³ + 2a₀/s² + a₀²/s) + T₁ (1/s² + a₀/s)] + O(s²)`: only the singular parts
   `6(a₀ - log τ)/τ` and `2(a₀ - log t)/t` matter, and `T₀`, `T₁` are the value and the derivative
   at `u = 0` of the two-sided Mellin transform `s/(u(s-u)) - j(u) j(s-u)/j(s)` of the remainder
   kernel.
5. `R(s) = 2^{-s} Γ(1 - s/2)/Γ(1 + s/2) = exp(-a₀ s + ζ(3) s³/12 + ζ(5) s⁵/80 + O(s⁷))`, with two
   derivatives: the only place where `ζ(5)` enters.  Then every pole and every `a₀` cancels, and
   the limit is `R₆,₂/2 + 12 · ζ(5)/80`.

## Notes on compiling without a local Lean

Every compile is a CI run.  What has cost a run so far, so that it does not cost another:

* The body of `∫ x, …` and `∫ x in a..b, …` extends over `+` and `-`.  An integral that is followed
  by an operator is written in parentheses.  `∑` and `∑'` stop at `+`.
* A lemma whose conclusion contains a function variable applied to a non-variable (`C (n + 1)`,
  `f p.1 * g p.2`) is not given against an expected type: `have h := lemma …; exact h`.
* `|x|` and `‖x‖` on `ℝ` are rewritten into each other (`Real.norm_eq_abs`), never unfolded.
* `push_cast` pushes a cast `ℕ → ℤ` through a natural-number division; casts of such terms are
  pushed with an explicit list of lemmas.
* Algebraic steps are `linear_combination` with cofactors checked beforehand in exact rational
  arithmetic, with `x⁻¹` treated as an independent variable and `x * x⁻¹ = 1` as a hypothesis.
* An explicit lambda given as an argument leaves `(fun n => …) k` in the type of the result.
  A typed `have` absorbs it (the check is up to beta); `rw` finds the instance through it.
* Integrability of an integrand whose integral is known and non-zero is
  `Integrable.of_integral_ne_zero`; for an integrand that agrees with an integrable one on the
  domain, `IntegrableOn.congr_fun`.
* A lemma about a numeral that `simp` is to use is stated with `ofNat(n)` (Mathlib's
  `no_index (OfNat.ofNat n)`); stated with `OfNat.ofNat n` it is found by `rw` but not by `simp`.
* `exact_mod_cast` does not move a cast `ℝ → ℂ` across `12⁻¹ * ·`.  The cast equation is stated
  and proved by `push_cast`, then `Complex.ofReal_injective`.
* `unfold` reduces closed natural-number arithmetic (`0 / 2`); a following `rw [Nat.zero_div]`
  finds nothing.
* When a tactic may or may not close the goal (`push_cast`), the next one goes under `first`.
* `ring` does not identify `(1/2)^(2k)` with `(1/4)^k`: a numeral under a variable exponent is
  rewritten by `pow_mul` first.
* `IntegrableOn` is not unfolded by dot notation: `Integrable.const_mul h c`, not `h.const_mul c`.
* `rw` rewrites the first match in pre-order (the left-hand side of a relation before the right,
  a term before its subterms) and then every instance of that match; before a `rw [mul_one]` or
  `rw [neg_pow]` the first match is worked out by hand, or the lemma is given its arguments.
* `Continuous.mul`, `HasDerivAt.mul`, `Continuous.pow`, `HasDerivAt.div` are stated for `f * g`,
  `f ^ n`, `f / g` as functions; a typed `have` written with `fun x => f x * g x` accepts them.
* What the five files of waves 8 (second session) to 10 had in common, all green at the first
  compile: every combinator result (`.mul`, `.comp`, `.sub`, `.fun_div`, …) is restated by a typed
  `have` before it is used; no `field_simp` (cancellations are `linear_combination` with
  `x * x⁻¹ = 1` or `a / b * b = a` as a hypothesis); no `positivity` on a goal that needs a
  hypothesis; a `by` block is never left inside a `rw [...]` term without a type ascription;
  nonlinear steps are given to `linarith` as explicit products (`mul_le_mul …`), not left to
  `nlinarith`.
* Waves 11 to 13 (five more files, all green at the first compile) added: every Mathlib name is
  read off the local copy of the pinned version before it is used (`continuous_finsetSum`,
  `Set.indicator_of_notMem`, `abs_add_le` are this version's names); a goal produced by
  `refine … (fun n => ?_)` is restated by `show` before a `rw`; an inequality between functions
  (`0 ≤ f`, `f ≤ g`) is given as a typed `have` before it is passed to `integral_mono` or
  `integral_nonneg`; an instance that Mathlib does not provide (`IsFiniteMeasure` of Lebesgue
  measure restricted to a box in `Fin 5 → ℝ`) is declared once, after rewriting the measure as a
  product; a constant is integrated as `c * 1` with the integral of `1` proved once.
* Waves 14 and 15: a new top-level name is counted across `Tower/` before the first push (a clash
  with an older file fails the build of `Audit` although the new file compiles); lemmas produced
  by `@[to_dual]` or `@[to_additive]` (`Ioo_mem_nhdsGT`, `Filter.Tendsto.abs`,
  `squeeze_zero_norm'`) have no `theorem` line of their own, so they are found through the dual
  or multiplicative name; limits at `0+` are stated with `nhdsWithin 0 (Set.Ioi 0)` written out
  and combined by `.mul`, `.add`, `.sub`, `.const_mul`, each result restated by a typed `have`;
  two functions that must be the same lambda in two hypotheses are compared as text by a script
  before the push.
* Waves 16 to 20 (seven files, six green at the first compile): `congr 1` can close a goal by
  `rfl`, and a tactic after it then fails with "no goals" (the one failed run): an exponential is
  split with a lemma `e^a e^b = e^c` given `a + b = c` (`exp_mul_exp_of_add_eq (by ring)`), stated
  as a typed `have`; the name checker's regular expression reads a primed name as its unprimed
  stem, so no declaration name carries a prime; factorial values are `by decide` on the natural
  number, then `rw` and `norm_num` for the cast; closed natural-number arithmetic in exponents and
  indices (`2 + 1` for `3`) is accepted by `exact` up to definitional equality; unused binders are
  written `_`; a constant that would be a long expression is a `noncomputable def`, unfolded once
  at the end; long repeated integrands are substituted by a generator in `tools/`; a dominated
  convergence along `s → 0+` is `tendsto_integral_filter_of_dominated_convergence` on the
  restricted measure, with the bound stated through `ae_restrict_of_forall_mem` and the result
  taken by `have hD := …; exact hD`; Mathlib's one-dimensional change of variables
  (`integral_image_eq_integral_abs_deriv_smul`, `integral_comp_exp`) is given as a typed `have`
  whose two sides are written out, and the pointwise simplification is a separate function
  equality (`funext`, `show`, `rw`).
* Waves 21 and 22 (nine files, eight green at the first compile).  The one failed run: the chain
  rule `HasDerivAt.comp x h₂ h₁` was given against a typed `have` with the composite written as
  a lambda; the outer function was a definition of the form `c * g (a * z)`, the unifier unfolded
  it and split the composite at the wrong place.  A composition lemma is therefore called with no
  expected type (`have h := HasDerivAt.comp x h₂ h₁`) and the lambda form is stated afterwards
  through `.differentiableAt` or a typed `have`.  Also: Mathlib's `@[to_fun]` generates the
  lambda forms `DifferentiableAt.fun_mul`, `fun_pow`, `fun_add`, `fun_sub`; an identity in `ℂ`
  with real inputs is `push_cast` followed by `linear_combination q * Complex.I_sq`, the cofactor
  `q` being the quotient by `i² + 1` computed in exact arithmetic by the generator; the real part
  of `↑a + ↑b * I` is the chain `Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
  Complex.ofReal_im, neg_zero, add_zero`; Mathlib's rectangle theorem is instantiated with corners
  `(⟨a, b⟩ : ℂ)` and restated by a typed `have` (the projections reduce by definition);
  `re (∫ f) = ∫ re f` on an interval is `Complex.reCLM.intervalIntegral_comp_comm` (the
  application of `reCLM` unfolds by definition); a definition is unfolded inside a typed `have`
  (`have d : mellM 1 5 s = ∫ x, … := rfl`); an integral over a lambda that could be eta-reduced
  is transported by `congrArg (fun F => ∫ x, F x) hfun`, not by `rw`; a local hypothesis is never
  named like a definition of the development (`hE`, `hK`); a norm bound for a quotient of Gamma
  type is avoided altogether when a pointwise bound by a real integrand does the job
  (`‖cos w‖ ≤ cosh (Im w)`).
* Waves 24 to 27 (seven files; six green at the first compile).  The one failed run: Mathlib's
  `div_inv_eq_mul` takes `a` and `b` explicitly in this version, so `have h : a / u⁻¹ = a * u :=
  div_inv_eq_mul` is a type mismatch; given as `div_inv_eq_mul a u`.  Also: files whose algebra is
  long are written by a generator that checks every `linear_combination` in exact arithmetic
  (`tools/gen_modaxis.py`); a power series is evaluated on the axis through its coefficient
  sequence (`evA F y = qa (cfS F) y`), so that Mathlib's `PowerSeries.coeff_mul` and
  `coeff_expand` and the repository's `qa_mul`, `qa_dilate` do all the work; positivity of a
  solution of a linear equation `F' = a F` is obtained from an explicit primitive (`F e^{-A}` has
  derivative `0` and limit `1`), never from a uniqueness theorem; a sign is obtained from "no zero
  and positive somewhere" by `intermediate_value_Icc`; `ring` does not cancel `x * x⁻¹` and does not
  simplify `(x⁻¹)⁻¹`, so such terms are rewritten (`div_inv_eq_mul`) or cancelled by
  `linear_combination` with `x * x⁻¹ = 1`; a Bochner integral over an image is moved by
  `integral_image_eq_integral_abs_deriv_smul` with `f'` given by name and `smul_eq_mul` simplified
  in the result before it is restated; deprecated in this version: `if_pos`, `if_neg` (warnings).
* Wave 28 (two files; `LimBM.lean` green at the first compile, `BMBounds.lean` at the second):
  `Real.pow_div_factorial_le_exp` takes `x` explicitly (`variable (x y : ℝ)` in its file), so a
  lemma stated under `variable (x)` is called with `x` first.  Also: a domination for dominated
  convergence is cleanest when the domain is split into pieces on each of which one explicit
  integrable majorant holds (here `(0, 1]` and `(1, ∞)`), with `setIntegral_union` at the end;
  `tendsto_integral_filter_of_dominated_convergence` is given `(F := FS) (f := f0)` by name, the
  three hypotheses as typed `have`s, and the result taken by `have hD := …; exact hD`;
  integrability of an integrand whose integral is a non-zero number is
  `Integrable.of_integral_ne_zero` (here the pole integrand, through `pole_eq`); `ContinuousAt`
  of a combination is built from typed `have`s with `ContinuousAt.const_mul c` and
  `ContinuousAt.div_const c` (constants given), never with `continuousAt_const.mul`; a long
  expression from an earlier file (the integrand of `D01E_integrand`) is inserted by a script, not
  retyped.
* Wave 29 (one generated file, green at the first compile): the product rule for four factors is
  one lemma (`hasDerivAt_prod4`, from `HasDerivAt.mul` three times and a typed `have`); a sum of
  `const_mul` terms built by `.add` is matched against an explicit lambda by `rw [hfun]` followed
  by `refine h0.congr_deriv ?_`; a goal `D = R / t` becomes a ring goal by
  `rw [eq_div_iff ht.ne']`; a derivative `R / t` multiplied back by `t` is cancelled by
  `linear_combination c * hinv` with `hinv : t * t⁻¹ = 1`; a definition equal to an explicit
  lambda by its body is `rfl`, and `θ⁰f = fB` is `funext x; rfl` when the two bodies are the
  same text.  The arguments of a lemma instantiated with a lambda come back beta-reduced, so a
  `beta_reduce` after them is flagged by the unused-tactic linter (removed in the next commit).
* Waves 30 and 31 (four files; two green at the first compile, two at the second).  The failed
  runs: `tendsto_id` is `Filter.tendsto_id` (the file opened only `MeasureTheory`), and a lemma
  of another new file (`hasDerivAt_sqx`) was used without importing that file.  Also: a predicate
  that is a conjunction of bounds is an `abbrev`, so that anonymous constructors and `obtain`
  see through it; a goal that comes out of such a predicate with a lambda argument is restated by
  `show` before `rw`; `integral_Ioi_deriv_eq_zero` (and any lemma whose conclusion contains a
  function variable applied to a bound variable) is called with `(F := …) (F' := …)` given, and its
  result restated by a typed `have` before `rw [integral_sub …] at`; `Filter.Tendsto.congr` takes
  the pointwise equality first (`(tendsto…).congr heq`); a continuous kernel `t ↦ x * t` is
  `continuous_const.mul continuous_id` inside a typed `have`; linearity of `hk` over long sums is
  a chain of `rw [hk_add_cmul …]` with the `HDom` proof of each prefix written out by the
  generator.
* Wave 23 (one file, green at the first compile): a cancellation by `π⁵` is `linear_combination`
  with `π ^ 5 * (π ^ 5)⁻¹ = 1` as a hypothesis (`ring` normalises `(π ^ 5)⁻¹` and
  `12 / (5 * π ^ 5)` to the same atom); two `Tendsto` hypotheses about the same lambda give the
  equality of their limits by `tendsto_nhds_unique` with no further unfolding.

## Five steps: rung A

Wave RV5-A (`Tower/RV5/`, sixteen files: `Defs.lean` by hand, the other fifteen written by `tools/gen_rv5.py` from the
six-step files, with the declarations of `tools/rv5_replace/` taken verbatim). **`Tower.RV5.mu5_eq_bessel`**:
`m(1 + x₁ + x₂ + x₃ + x₄) = (42/π⁴) ∫₀^∞ I₀(t) I₁(t) K₀(t)⁵ dt`, with no hypotheses; in the form of the ladder,
`Tower.RV5.rungA : μ₅ = (30/π⁴) R₅,₁` with `R₅,₁ = FP ∫ I₀ K₀⁴ dt/t = (7/5) ∫₀^∞ I₀ I₁ K₀⁵ dt`. This is rung A of the
six-step ladder with one step fewer, and nothing more: no statement about `L(f, 4)` is made or used.

* The generator selects in each six-step file the declarations that depend on the number of steps (seed tokens, then
  closure under use), rewrites them (`Fin 5 → Fin 4`, `J₀⁶ → J₀⁵`, `I₀² I₁ K₀⁵ → I₀ I₁ K₀⁵`, the first index of the
  Mellin transforms `M_{a,b}` lowered by one, `8/5 → 7/5`, `48 → 42`) and uses everything else from `Tower.RV6`
  through a selective `open`. 145 declarations are restated; none of `TrigA2` and `PoleM` (sub-rung A2T is the same
  statement for five and six steps, because the three poles are the same).
* Written by hand, because substitution does not give it:
  - the odd power: `J₀⁵` has no sign, so the bounds are `|J₀⁵| ≤ J₀²` and `|J₀⁵| ≤ 1`, and the Mellin transform of
    `J₀⁵` is shown to exist for `0 < s < 2` only (decay `t⁻²` from the energy bound), which is all that the limit
    `s → 0+` needs;
  - the pole of the moment with no factor `I₀`: `mellK_sub_pole_bounded` for `M₀,₅`, from the algebraic core
    `core_sub_pow_le` of `PoleM` with `I = 1`;
  - the rotation polynomial `G₅(J, H) = (3/8) H⁵ - (15/8) J H⁴ + (5/2) J² H³`, with `Re G₅(J, H) = J⁵` for real
    `J = Re H`; `J · G₅` is the six-step polynomial, so the two `linear_combination` certificates are those of
    `GPoly` divided by `J`;
  - `I₀² K₀³ (e^u) ≤ κ e^{-3u}` in place of `(I₀ K₀)³ ≤ t⁻³`.
* The rotation formula, for `0 < s < 1`:
  `N(s) = (12/π⁵) sin(πs/2) M₀,₅(s) - (30/π⁴) cos(πs/2) M₁,₄(s) - (20/π³) sin(πs/2) M₂,₃(s)`, with
  `M₁,₄ = (7/5) P + (s/5) M₂,₅` (the Wronskian) and the poles `120/s⁶`, `6/s⁴`, `120/s⁶`.
* Every step was checked numerically from the definitions before it was stated.
* To regenerate: `python3 tools/gen_rv5.py . .` from the root of the repository.

### Five steps: the quadratic relation

Wave RV5-Q (`Tower/RV5/Tw5Cas.lean` generated by `tools/gen_tw5cas.py`, `Tw5Ladder.lean` generated by
`tools/gen_tw5ladder.py`, `Tw5Max.lean`, `Tw5Quad.lean`, `Det5.lean`). The Casoratian route of wave C6-R6 with five
factors: `A`, `B` the Mellin transforms of `I₀K₀⁴`, `K₀⁵`.

* **`r51_eq_quad`**: `120 R₅,₁ = 104 IKM(1,4;1) IKM(0,5;1) - 225 (IKM(1,4;3) IKM(0,5;1) + IKM(1,4;1) IKM(0,5;3))`, no
  hypotheses. With `rungA`, **`mu5_eq_quad`**: `μ₅ = Q₅/(4π⁴)`, `Q₅` the right side.
* What differs from six factors. The recurrence (`P₀ = s⁶`, `P₁ = -(35s⁴+140s³+252s²+224s+80)`,
  `P₂ = 259s²+1036s+1140`, `P₃ = -225`) is self-adjoint, `Pₗ(s-2l) = Pₗ(-s)`; for an even number of factors it is
  anti-self-adjoint. So `Û = -s⁶A`, `V̂ = -s⁶B(-·)`, the Lagrange identity reads
  `C(s+2) - C(s) = B(-s)(𝒫A)(s) - A(s)(𝒫B)(-s)`, and the constant term at `s = 0` is a symmetric form, not a
  determinant. The lattice sum is the same one, `C(s) = -4!·5! ∑_m (s+2m)⁻⁵`, so `t6Lat` of `Tw6Max.lean` is reused.
  The poles are `4!e^{κs}/s⁵` and `5!e^{κs}/s⁶`; the coefficients have degree at most 4, so one use of the recurrence
  still gains `|Im s|⁻²`.
* **`rv5_iff_quad`** (no hypotheses): for every real `L`, `μ₅ = 6(√15/(2π))⁵ L ↔ Q₅ = (675√15/(4π)) L`. For
  `L = L(f, 4)`, `f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`, the left side is the conjecture of Rodriguez Villegas. `L(f, 4)`
  is not defined in the repository and nothing is proved about it.
* The determinant `detN5 = IKM(0,5;1) IKM(2,3;3) - IKM(0,5;3) IKM(2,3;1)` of Zhou (arXiv:1711.01829, (1.9)) and of
  Broadhurst (arXiv:1604.03057, (101)) has the row `I₀²K₀³`. From `r51_eq_quad` it is reached through two statements
  that `Det5.lean` takes as hypotheses: `Quad23` (the Casoratian relation of `I₀²K₀³`, `I₀K₀⁴`; a theorem since wave
  RV5-Q23) and `SumRule5`, `IKM(1,4;1) = (2π/√15) IKM(2,3;1)` (a theorem since wave RV5-Q2; both in the next
  sections). Under them and `IKM(2,3;1) ≠ 0`: `r51_eq_det_of`, `mu5_eq_det_of` (Zhou's (1.9)) and `rv5_iff_det_of`
  (`μ₅ = 6(√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`).
* Checked numerically from the definitions first: the Casoratian identity at `s = 0.7` (24 digits), the relation at
  `s = 0`, `Quad23` and `SumRule5` (30 digits).

### Five steps: the second quadratic relation

Wave RV5-Q23 (`Tower/RV5/Tw5Scale.lean`, `Tw5Lat3.lean` written by `tools/port_tw5lat3.py`, `Tw5LadderS.lean`
generated by `tools/gen_tw5ladder_s.py`, `Tw5Max23.lean` written by `tools/port_tw5max23.py`, `Tw5Quad23.lean`). The
same route for `A`, `B` the Mellin transforms of `I₀²K₀³`, `I₀K₀⁴`.

* **`quad23 : Quad23`**, no hypotheses:
  `104 IKM(2,3;1) IKM(1,4;1) = 225 (IKM(2,3;3) IKM(1,4;1) + IKM(2,3;1) IKM(1,4;3))`. With `ikm23_1_pos`, the
  determinant now depends on `SumRule5` alone: **`r51_eq_det_of_sumRule`**, **`mu5_eq_det_of_sumRule`**,
  **`rv5_iff_det_of_sumRule`** (`SumRule5 → ∀ L, μ₅ = 6(√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`). `SumRule5` is proved
  in the next section; `L(f, 4)` is not defined in the repository.
* The obstacle and how it is met. `I₀²K₀³` decays like `t^{-5/2} e^{-t}` and the elements of its ladder like
  `t^{5/2} e^{-t}`, outside the class `TwAdm` (which asks for `O(e^{-t})`); `twAdm_twMono` needs
  `9(a+b)+8 ≤ 7(c+d)`. `Tw5Scale.lean` runs the ladder for `t ↦ g(3t)`: `twMonoS a b c d t = twMono a b c d (3t)`
  decays like `e^{-9t/8}` as soon as `8(a+b)+(b+d)+3 ≤ 8(c+d)` (`twAdm_twMonoS`), the rule for `θ` gets `9t²` in
  place of `t²`, and `twM (g(3·)) s = 3^{-s} twM g s` (`twM_comp_three`) turns the scaled relations into those of
  `t5Rec_of_ladder` for `x_{j,r} = 3^{s+2r} twM g_j (s+2r)`. Result: `t5Rec_twMono_2030`, the recurrence of
  `Tw5Cas.lean` for the Mellin transform of `I₀²K₀³`. The function itself is in `TwAdm` (`twAdm_twMono_2030`, from
  `I₀ ≤ e^t`, `K₀ ≤ 2e^{-t}`); its regular part and pole are `twAdm_besselIK_sub_twLg_of`, `twM_besselIK_pole_of`,
  the lemmas of `C6/TwPole.lean` with admissibility as a hypothesis.
* What differs from the first pair. The poles are `3!e^{κs}/s⁴` and `4!e^{κs}/s⁵`, `Û V̂ = -3!·4! s³ - s⁶ H`, and
  `C(s) = 3!·4! ∑_m (s+2m)⁻³` (`t5C_eq23`; `t5Lat3` is the sum without its central term). At `s = 0` the central
  term is cancelled by the pole part and the rest is odd, so the constant term is `0`: the relation has no regular
  part on its left side. `Tw5Max23.lean` repeats only the pole-dependent part of `Tw5Max.lean`; growth bounds, the
  gain of decay and the functions `t5U`, `t5V`, `t5Cr`, `t5C` are used from there.
* Checked numerically from the definitions first: `C(s) = 144 ∑_m (s+2m)⁻³` at `s = 0.7` (residual `1.1e-22` on
  `358.2`), `Quad23` to 33 digits.

### Five steps: the full quadratic relation, the sum rule, the determinants

Wave RV5-Q2 (`Tower/RV5/Tw5Zeta.lean`, `Tw5Lat4.lean` and `Tw5Lat2.lean` written by `tools/gen_tw5lat.py`,
`Tw5Max11.lean` and `Tw5Max22.lean` written by `tools/port_tw5max_pair.py`, `Tw5Quad2.lean`). Write
`a = (IKM(1,4;1), IKM(1,4;3))`, `b = (IKM(2,3;1), IKM(2,3;3))`, `Q(u,v) = 104 u₁v₁ - 225 (u₃v₁ + u₁v₃)`; `quad23` is
`Q(a,b) = 0`.

* The two diagonal pairs, same route. **`quad11`**: `Q(a,a) = 104 IKM(1,4;1)² - 450 IKM(1,4;1) IKM(1,4;3) = 4π⁴/5`.
  **`quad22`**: `Q(b,b) = 104 IKM(2,3;1)² - 450 IKM(2,3;1) IKM(2,3;3) = -3π²`. For pole data `c_A e^{κs}/s^{e_A}`,
  `c_B e^{κs}/s^{e_B}` the Casoratian is `λ ∑_m (s+2m)^{-e}` with `e = e_A + e_B - 6`, `λ = -c_A c_B (-1)^{e_B}`:
  `576 ∑ (s+2m)⁻⁴` and `-36 ∑ (s+2m)⁻²`. The exponent is even, so the constant term at `s = 0` is
  `λ · 2ζ(e)/2^e`, not zero; `ζ(2)`, `ζ(4)` are Mathlib's `hasSum_zeta_two`, `hasSum_zeta_four` (`Tw5Zeta.lean`).
  For the exponent 2 the decay of the lattice sum is proved by comparison with a telescoping series
  (`sum_inv_sq_shift`), the termwise bound of the other exponents being a harmonic series there.
* **`sumRule5 : SumRule5`**, `IKM(1,4;1) = (2π/√15) IKM(2,3;1)`, no hypotheses. `Q` has no `u₃v₃` term, so `(0,1)`
  is isotropic and the three relations fix the ratio of the first coordinates:
  `a₁² Q(b,b) + b₁² Q(a,a) - 2a₁b₁ Q(a,b) = 0` is `3π² a₁² = (4π⁴/5) b₁²` (`fifteen_ikm14_1_sq`), and `a₁, b₁ > 0`
  (`ikm14_1_pos`, `ikm23_1_pos`). The closed forms of the two moments (Bailey–Borwein–Broadhurst–Glasser; Zhou,
  arXiv:1706.08308) are not used.
* With no hypotheses: **`r51_eq_det`**: `R₅,₁ = (√15π/4) detN5`; **`mu5_eq_det`**: `μ₅ = (15√15/(2π³)) detN5`
  (Zhou, arXiv:1711.01829, (1.9)); **`rv5_iff_det`**: for every real `L`,
  `μ₅ = 6(√15/(2π))⁵ L ↔ detN5 = (45/(8π²)) L`. For `L = L(f, 4)` this is the equivalence of the conjecture of
  Rodriguez Villegas for five steps with (101) of Broadhurst, arXiv:1604.03057. `L(f, 4)` is not defined in the
  repository and neither side is proved.
* **`detM5_eq`**: `IKM(1,4;1) IKM(2,3;3) - IKM(1,4;3) IKM(2,3;1) = 2π³/(75√15)` (`= 2π³/√(3³5⁵)`).
* Literature. The three relations are the quadratic relation of Broadhurst and Roberts for five Bessel factors
  (proved by Fresán–Sabbah–Yu, arXiv:2006.02702, and Zhou, arXiv:2012.03523). In Zhou's normalisation,
  `P₃ = [[a₁/π², -a₃/π²], [b₁/π, -b₃/π]]`, `P₃ D₃ P₃ᵀ = B₃` with `D₃ = [[13/8, 225/64], [225/64, 0]]`,
  `B₃ = diag(1/80, -3/64)` (Table II there, `m = 3`): `quad11`, `quad23`, `quad22` are its entries times `64π⁴`,
  `64π³`, `64π²`. That the three equations determine every entry from the first one, hence the sum rule, is
  remarked there after (4.37). Nothing here is new mathematics; what is new is that it is machine-checked.
* Checked numerically from the definitions first: both Casoratian identities at `s = 0.7` (23 and 24 digits), the
  two constant terms, `detM5` and the sum rule by quadrature (40 digits).

### Five steps: `L(f, 4)` and the conjecture as a statement

Wave RV5-L (`Tower/RV5/LF.lean`). `f = (η(3τ)η(5τ))³ + (η(τ)η(15τ))³`, weight 3, level 15.

* The definition. `fCoef N = ∑_{3x²+5y²=8N} χ(x)χ(y)xy + ∑_{x²+15y²=8N} χ(x)χ(y)xy` (`χ` the character mod 4), which is
  the coefficient of `q^N` in `f` by Jacobi's identity for `η³`; `Lf4 = ∑_{N ≥ 1} fCoef N / N⁴`. Jacobi's identity is
  NOT proved here: the definition is the theta form. Proved about it: `fCoef 1..6 = 1, 1, -3, -3, 5, -3` (kernel
  `decide`), the range of summation is complete (`theta_range`), `|fCoef N| ≤ 16N(N+1)` (`abs_fCoef_le`), and the
  series converges (`summable_Lf4`). Checked outside Lean: equality with the eta quotient for `N ≤ 300` (exact), and
  the partial sum to `N = 20000` against a 31-digit value of `L(f, 4)` (difference `4.9e-13`).
* The statements, as propositions and NOT as theorems: `RV5Conj : μ₅ = 6(√15/(2π))⁵ Lf4` (Rodriguez Villegas) and
  `BM101 : detN5 = (45/(8π²)) Lf4` (Broadhurst, arXiv:1604.03057, (101)). Both are open.
* Theorems, no hypotheses: **`rv5_iff_bm101`**: `RV5Conj ↔ BM101`; **`rv5_iff_bessel`**:
  `RV5Conj ↔ ∫₀^∞ I₀I₁K₀⁵ dt = (225√15/(224π)) Lf4`; **`rv5_iff_r51`**: `RV5Conj ↔ R₅,₁ = (45√15/(32π)) Lf4`.

---

### The statements with their convergence explicit

Wave ST (`Tower/RV6/Statement.lean`, `Tower/C6/TwInt.lean`, `Tower/C6/Tw6Statement.lean`, `Tower/RV5/Statement5.lean`).
Lean gives a divergent integral or series, `x/0` and `log 0` the value `0`, so an identity `∫ A = ∑ B` alone reads
"each side is what it claims, or zero" (point raised by A. Mellit, 3 Dec 2026). These files remove that reading:
**`rv6_full`**: the integrand of `μ₆` is integrable on `[0,1]⁵`, its argument is non-zero almost everywhere (so
`log 0` never enters), `∑ |a(n)/n⁵|` converges, `μ₆ > 0`, `L(f,5) > 0`, and `μ₆ = (648/π⁶) L(f,5)`.
**`bm6_det_full`**: the four moments of `detN6` have integrable integrands, `detN6 > 0`, and `bm6_det`.
**`mu5_eq_det_full`**, **`rv5_iff_bm101_full`**: the same for five steps (Zhou's (1.9); the equivalence with the
convergence of `∑ fCoef N / N⁴` attached).

# Roadmap, part 2: Broadhurst's Conjecture 6

Target: **`Tower.C6.c6 : Lf7 = 128 * π ^ 2 / 6075 * detM2`** with no hypotheses: Conjecture 6 of
D. Broadhurst, *Feynman integrals, L-series and Kloosterman moments* (arXiv:1604.03057, (160)–(161)),
`L(f, 7) = (128π²/6075) det M₂` for the weight-six level-six newform `f` of his (135) and
`M₂ = ∫₀^∞ K₀⁶ [[K₀², t²(1 - 2t²)K₀²], [I₀², t²(1 - 2t²)I₀²]] t dt`.

**State (wave C6-L161).**  **Proved: `Tower.C6.c6` holds with no hypotheses** (`Tower/C6/C6.lean`, `c6_of_R2_Gram rungR2 rungGram`); its line in the axiom audit is `[propext, Classical.choice, Quot.sound]`.  The rest of this part is the history of the cut and of the waves.  The objects are defined (`Tower/C6/Defs.lean`): the four moments and
`detM2`, the coefficients `a66` of (135) (eta quotients, inverse factors as truncated geometric
series), `Lf7 = Σ a66(n)/n⁷`, `Lambda7 = ∫₀^∞ (Σ a66(n) e^{-2πny}) y⁶ dy` (the Mellin transform of the
`q`-series of (135) on the axis; no eta function, as in part 1), and the regularised moment in
convergent form, `R82 = (10/7) ∫ I₀² I₁ K₀⁷`.  **`Tower.C6.c6_of_R2_B8`** gives the target from the two
remaining rungs `RungR2` and `RungB8`: rung D7 is proved.  **`Tower.C6.c6_of_R2_QQ_Gram`** splits `RungB8`
into Lemma QQ and the Gram rung (wave C6-L5, `Tower/C6/SplitB8.lean`), both about the modular number
`Q₀₀ = (π/4) FP ∫₀^∞ P(iy) A₀(y)² dy`, `A₀(y) = ∫_y^∞ g₄`, defined (`Q00`) as the convergent integral of
`P A₀² - ct` with the counterterm `ct(y) = (2/(3y²))(8U³ + C₀)²`, `U = 1/(6y)`, `C₀ = 4ζ(3)/π³`, as `D01` is in part 1.
Wave C6-L6 (`Tower/C6/QQLadder.lean`): Lemma QQ is the agreement of two limits of `X(s) - poleQ(s)`, the Bessel side
`RungQQa` and the modular side, which follows from `ZhouA` and `LimQQ` through the exact change of variables
`X(s) = (π⁷/256) ∫ P A₀² xm^{-s}` (`XF_eq_YS`, as `pairS_eq_JS`); `c6_of_R2_QQa_ZhouA_LimQQ_Gram`.
Wave C6-L7 (`Tower/C6/ZhouA.lean`): `zhouA` proved, so the target follows from `RungR2`, `RungQQa`, `LimQQ` and
`RungGram` (`c6_of_R2_QQa_LimQQ_Gram`).
Wave C6-L8 (`Tower/C6/PoleQ.lean`): the polar part of `LimQQ` is three Gamma integrals (`pole_ctQ`).
Wave C6-L9 (`Tower/C6/CuspA0.lean`): `A₀` at the cusp `0`, `A0_fricke : A₀(y) = 8U³ + C₀* - Â₂(U)/6` with
`C₀* = (1/6) ∫₀^∞ u² ĝ(iu) du` and `Â₂(U) = ∫_U^∞ u² ĝ(iu) du` (`ĝ` the Fricke image of `g₄`, `|ĝ(iu)| = O(e^{-2πu})`);
`C₀* = 4ζ(3)/π³` is Ramanujan's `ζ(3)` formula at level six, stated as `RungC0`.
Wave C6-L10 (`Tower/C6/CuspBounds.lean`): the estimates at both cusps for `LimQQ`: `|P - 4| = O(e^{-2πy})` (`Pax_tail`),
`|A₀(y)| ≤ K_A e^{-2πy}` for `y ≥ 1` (`A0_tail`), `|Â₂(U)| ≤ K₂ e^{-πU}` (`Ahat2_le`), `|xm^{-s} - e^{-πsU}| ≤ K_x e^{-2πU}`
(`xm_pole_le`), `ct = 24U²(8U³ + C₀)²` (`ctQ_fricke`), `P(iy) = 6U² P(iU)` (`Pax_cusp`) and `A₀' = -g₄` (`hasDerivAt_A0`).
Wave C6-L11 (`Tower/C6/QQDom.lean`): the dominations.  Under `RungC0`, `P A₀² - ct = 6U²(P(iU) - 4)A₀² + 24U²(h² - 2(8U³ + C₀)h)`,
`h = Â₂(U)/6` (`fQ_cusp`), so the integrand of `Q₀₀` is bounded on `(0, 1]` (`fQ_bound_Ioc`) and so is `FQ(s, ·)` for
`0 ≤ s ≤ 1` (`FQ_bound_Ioc`); on `(1, ∞)` `|FQ(s, ·)| ≤ GQ`, integrable (`FQ_bound_Ioi`); `FQ(s, y) → fQ(y)` (`tendsto_FQ`).
Wave C6-L12 (`Tower/C6/LimQQ.lean`): dominated convergence on the two pieces, **`limQQ_of_C0 : RungC0 → LimQQ`**, so
**`c6_of_R2_QQa_C0_Gram`**: the target follows from `RungR2`, `RungQQa`, `RungC0` and `RungGram`.
Wave C6-L13 (`Tower/C6/ZetaSigma.lean`), the first step to `RungC0`: `Σ σ₃(n) n^{-s} = ζ(s) ζ(s - 3)` for `Re s > 4`
(`LSeries_sigma3`).  Wave C6-L14 (`Tower/C6/LSeriesG.lean`): `ĝ = Σ bh(n) e^{-2πnx}` and
`Σ bh(n) n^{-s} = (288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s)ζ(s - 3)` for `Re s > 5` (`LSeries_bh`, with the dilation
`LSeries_dil`).  Wave C6-L15 (`Tower/C6/MellinG.lean`): the Mellin transform of `ĝ` is
`∫₀^∞ t^{s-1} ĝ(it) dt = Γ(s)(2π)^{-s}(288 - 4608·2^{-s} - 2592·3^{-s} + 41472·6^{-s}) ζ(s)ζ(s - 3)` for `Re s > 5`
(`mellin_ghC_eq`, from Mathlib's `hasSum_mellin`).  Wave C6-L16 (`Tower/C6/RungC0.lean`): `ĝ(iu) = u⁻⁴ g₄(i/(6u)) - 144` is
bounded near the origin (`ghatE_small`), so `mellin ĝ` is holomorphic on `Re s > 0`; the identity theorem on the convex region
`{Re s > 1, Im s - Re s > -4}`, which contains `s = 3` and avoids the poles at `s = 1` and `s = 4` (`mellin_ghC_eqOn`), and
`Γ(3) = 2`, `ζ(0) = -1/2`, bracket `-192` give `∫₀^∞ u² ĝ(iu) du = 24ζ(3)/π³`: **`rungC0`**, hence `limQQ` and
**`c6_of_R2_QQa_Gram`**: the target follows from `RungR2`, `RungQQa` and `RungGram`.
`RungQQa` is taken by the real-variable route of part 1 (`RungBP`) with `G = -F'` on both sides: `A = ∫ G (1 - J₀(xt)) dt`, the
kernel `j(s)(min^s - k_H)`, `X(s) = R(s)(T(s) - H(s)/s)` with `T(s) = ∫ F² t^{s-1}`, the model `H_M` of `H` over `(0, 1]²` with
`G ≈ 3(a₀ - log t)²/t`, and the even part of the two-sided Mellin transform of the kernel at three interior points (no derivative).
Wave C6-L17 (`Tower/C6/QFubini.lean`): **`XF_eq_fubini`**: `X(s) = j(s) ∫∫ G(τ)G(t)(min(τ,t)^s - k_H(s,τ,t))` for `0 < s ≤ 1`
(`ajF_eq_one_sub`, `integrableOn_gF_rpow`).  Wave C6-L18 (`Tower/C6/QMin.lean`): the `min^s` part,
**`fubini_minF`**: `∫∫ G(τ)G(t) min(τ,t)^s = s T(s)`, `T(s) = ∫ F² t^{s-1}` (`inner_min_integralF`, `outer_min_integralF`).
Wave C6-L19 (`Tower/C6/QSplit.lean`): **`XF_eq_sTS_sub_HS`**: `X(s) = j(s)(s T(s) - H(s))`, `H(s) = ∫∫ G(τ)G(t) k_H(s,τ,t)`.
Wave C6-L20 (`Tower/C6/QTS.lean`, the seventh-power copies of sub-rungs A2P and A2M): `M₂,₆ = (10/7) P₇ + (s/7) M₃,₇` (`mellM26_eq`),
`(10/7) P₇(s) → R₈,₂`, the pole of `M₃,₇`, so **`tendsto_TS_sub_P6`**: `T(s) - P₆(s) → R₈,₂ + a₀⁷/7`.
Wave C6-L21 (`Tower/C6/QHM.lean`, the copy of part 1's model `hM` for `g_M = 3L_c²/t`): `∫₀¹ x^{c-1}(-log x)^j = j!/c^{j+1}`,
`∫₀¹ x^{s-1} L_c^k = P_k(s)`, `∫₀¹ h_s(r²) log² r dr/r = T₂`, the region integral, so **`HM_eq`**:
`H_M(s) = 18 [P₄ Λ(0) + 2 P₃ T₁ + P₂ T₂]`.
Wave C6-L22 (`Tower/C6/QHD.lean`, part 1's `BPD.lean` with `G` on both sides): `|θf + 3L_c²| ≤ C t E³` on `(0,1]`
(`thF1_model`), `|G - 1_{t≤1} g_M| ≤ C t^{-1/4}`, so **`HS_sub_HM_le`**: `|H(s) - H_M(s)| ≤ K s²` on `(0,1]`.
Wave C6-L23 (`Tower/C6/QNodes.lean`, new against part 1): three nodes `u = s/2, 3s/4, 7s/8` with weights `w_i(s)` solving the
even Vandermonde system of the moments; termwise `(h_N - k_N) 2N³sΠ = -num` and `|h_N - k_N| ≤ 49/(sN²)`, so
**`HM_div_sub_nodes_le`**: `|H_M(s)/s - Σ_i w_i (Λ(-u_i) + Λ(u_i - s))| ≤ C s`.
Wave C6-L24 (`Tower/C6/QEll.lean`, part 1's `BPQexp.lean` one order further): `zN 3 = ζ(3)`, `zN 7 = ζ(7)`,
**`ellQ_expansion9`**: `|ℓ(s) - ζ(3)s³/12 - ζ(5)s⁵/80 - ζ(7)s⁷/448| ≤ s⁹/64`, and the nodes through `exp_w_sub_one`
(`nodesL_eq_exp`).
Wave C6-L25 (`Tower/C6/QPoly.lean`, written by `tools/gen_qpoly.py`, and `Tower/C6/QAsm.lean`): with `ellT` the expansion of `ℓ`,
the nodes with `e^W - 1` replaced by `W + W²/2` (`nodesT`) and `RT = T₇(s)(1 + ellT + ellT²/2)`: `|nodes - nodesT| ≤ C s²`,
`|R - RT| ≤ 7 s⁸`, and the exact identity `RT₇(P₆ - nT₀) - poleQ = -a₀⁷/7 - 9ζ(7)/112 + s Q₃` (`main_eq`) give
**`tendsto_main`**: `R(s)(P₆(s) - nodes(s)) - poleQ(s) → -a₀⁷/7 - 9ζ(7)/112`, and with the waves C6-L17 to C6-L24,
**`rungQQa`**: Lemma QQ, the Bessel side, and with `rungQQb`, **`rungQQ`**: `R₈,₂ = (π⁶/64) Q₀₀ + 9ζ(7)/112`.  So
**`c6_of_R2_Gram`**: the target follows from `RungR2` and `RungGram`.
Wave C6-R1 (`Tower/C6/TwCas8.lean`, generated by `tools/gen_twcas8.py`; `Tower/C6/TwMax.lean`): the Casoratian route to `RungR2`,
independent of the Gram rung.  `TwCas8` is algebra over a commutative ring: the Mellin recurrence `∑ₗ Pₗ(s) M(s+2l) = 0` of a product of
eight Bessel factors from the ladder `(j+1) Eⱼ₊₁(s) = -s Eⱼ(s) - (9-j) Eⱼ₋₁(s+2)` (`twRec_of_ladder`), its anti-self-adjointness
(`twP1_refl` … `twP4_refl`), the discrete Lagrange identity for the Casoratian (`twCas_shift`, `twCas_left`, `twCas_right`) and the
constant term `twCasReg_zero`.  `TwMax` has no Bessel function: for `A`, `B` satisfying `TwHyp` (differentiable and bounded on vertical
strips of `Re s > 0`, the recurrence, and the pole at `0`, `A = Aᵣ + 6! e^{κs}/s⁷`, `B = Bᵣ + 8! e^{κs}/s⁹` with `Aᵣ`, `Bᵣ` differentiable
on `Re s > -2`), **`twC_eq`**: the Casoratian is `-6!·8! ∑_{m ∈ ℤ} (s+2m)⁻⁷` on `0 < Re s < 3/2` (identity theorem on the strip, period `2`,
decay from boundedness and two uses of the recurrence, maximum modulus), and **`tw_R2_abstract`**:
`Aᵣ(0) = (128/35)(B(2)(A(4) - 2A(6)) - (B(4) - 2B(6))A(2))`.  `RungR2` follows from one instance of `TwHyp`, for the Mellin transforms of
`I₀²K₀⁶` and `K₀⁸` with `κ = log 2 + eulerW`, together with `Aᵣ(0) = R₈,₂`: the ladder of eight factors (as `BesselL5`), one integration
by parts per step, the pole subtraction (as `PoleM`, `RungA2M`) and the identity of `RungA2P` one level up: waves C6-R2 to C6-R5.
Waves C6-R2 to C6-R5 (`Tower/C6/TwBessel.lean`, `TwMellin.lean`, `TwLadder.lean` generated by `tools/gen_twladder.py`, `TwPole.lean`,
`RungR2.lean`): the instance of `TwHyp`, and **`rungR2 : RungR2`** with no hypotheses.  C6-R2 (`TwBessel`), pointwise bounds for the monomials
`twMono a b c d = I₀^a (tI₁)^b K₀^c (tK₁)^d`: `t K₁(t) ≤ 8 K₀(7t/8)` (`mul_besselK1_le_besselK0`; the repository had no decay bound for `K₁`),
`twMono ≤ C e^{-t}` on `[1, ∞)` when `9(a+b) + 8 ≤ 7(c+d)` (`twMono_le_exp`), `twMono ≤ e^{a+b} t^b λ^c` on `(0, 1]` with `λ = 1 + log(2/t)`
(`twMono_le_small`), and `K₀` to second order at `0`: `0 ≤ K₀(t) - (a₀ - log t) ≤ t²(1/2 + log(2/t)/4)` (`besselK0_sub_log_nonneg`,
`besselK0_sub_log_le`; from `(K₀ + log t)' = (1 - tK₁)/t`, `(tK₁)' = -tK₀` and three monotonicity arguments), hence
`|I₀^a K₀^n - twLg^n| ≤ C t² λ^{n+1}` for the truncated logarithm `twLg = max (a₀ - log t) 0` (`abs_besselIK_sub_twLg_le`).  C6-R3 (`TwMellin`):
`twM g s` is Mathlib's `mellin` of a real function; for `g` admissible of order `β` (`TwAdm β g`: continuous, `O(e^{-t})` at `∞`, `O(t^{-b})`
at `0` for all `b > β`) it is differentiable on `Re s > β` and bounded on vertical strips; **`twM_ibp`**: `g' = g₁/t` gives
`twM g₁ s = -s · twM g s` on `Re s > 0`; **`twM_twLg_pow`**: `twM (twLg^{n+1}) s = (n+1)! e^{a₀ s}/s^{n+2}` (from Mathlib's transform `1/s` of the
indicator of `(0, 1]`, by differentiating in `s` and uniqueness of derivatives, then `t ↦ e^{-a₀} t`).  C6-R4 (`TwLadder`): the monomial rule
`hasDerivAt_twMono`, the ladders `twEA0 … twEA8` of `I₀²K₀⁶` and `twEB0 … twEB8` of `K₀⁸` (coefficients of `wʲ` in `(X+wY)^p (Z-wV)^q`), their
derivatives `θeⱼ = (j+1)eⱼ₊₁ + (9-j)t²eⱼ₋₁`, the relations `twEA_lad0 …` for the transforms, and **`twRec_twEA0`**, **`twRec_twEB0`**: the
recurrence `∑ₗ Pₗ(s) M(s+2l) = 0` on `Re s > 0` (`twRec_of_ladder`).  C6-R5 (`TwPole`, `RungR2`): the regular parts are admissible of order `-2`
(`twAdm_besselIK_sub_twLg`), `twM_besselIK_pole`: `∫ I₀^a K₀^{n+1} t^{s-1} dt = Reg(s) + (n+1)! e^{a₀ s}/s^{n+2}`; **`twAr_zero`**: `Aᵣ(0) = R₈,₂`,
from `θ(I₀³K₀⁷) = 10 t I₀²I₁K₀⁷ - 7 I₀²K₀⁶` (the Wronskian), one integration by parts on `Re s > 0`, cancellation of the poles
(`seven_twAr_eq`: `7Aᵣ(s) = 10Q(s) + s Mᵣ(s)`) and continuity at `0`; **`twHyp_bessel`**; `twA 2 = m₂₁`, `twA 4 - 2 twA 6 = m₂₂`, `twB 2 = m₁₁`,
`twB 4 - 2 twB 6 = m₁₂`; **`rungR2`**; and **`c6_of_Gram`**: the target follows from `RungGram` alone.  No period matrix, Deligne determinant or
Tate twist is used: Mathlib's real and complex analysis and the Bessel library of part 1.
Wave C6-R6 (`Tower/C6/Tw6Cas.lean` generated by `tools/gen_tw6cas.py`, `Tw6Max.lean`, `Tw6Ladder.lean` generated by `tools/gen_tw6ladder.py`,
`Tw6Det.lean`): the same route for six Bessel factors, and the six-Bessel determinant formula of Broadhurst and Mellit.  `Tw6Cas`, `Tw6Max` are
`TwCas8`, `TwMax` with `k = 6` (recurrence of order three, poles `4!/s⁵` and `6!/s⁷`, lattice sum `∑ (s+2m)⁻⁵`; `T6Hyp`, `t6C_eq`,
`t6_det_abstract : Aᵣ(0) = (16/5)(B(2)A(4) - B(4)A(2))`); `Tw6Ladder` has the ladders of `I₀²K₀⁴` and `K₀⁶` and `t6Rec_t6EA0`, `t6Rec_t6EB0`;
`TwBessel`, `TwMellin` and the general lemmas of `TwPole` are reused unchanged.  `Tw6Det`: `t6Hyp_bessel`, `t6Ar_zero : Aᵣ(0) = R₆,₂` (from
`θ(I₀³K₀⁵) = 8 t I₀²I₁K₀⁵ - 5 I₀²K₀⁴`), **`r62_eq_det : R₆,₂ = (16/5) detN6`** with
`detN6 = IKM(0,6;1) IKM(2,4;3) - IKM(0,6;3) IKM(2,4;1)`, and, with `rungA` and `rv6` of part 1,
**`bm6_det : detN6 = 27/(4π²) L(f, 5)`**: the determinant formula of Broadhurst, arXiv:1604.03057, (114), no hypotheses.  (The definitions
`twU`, `twV` of `TwMax` were renamed `twUA`, `twVB`: `CurveBot` of wave C6-L44 defines `twU`.)
Wave C6-L26 (`Tower/C6/GLetters.lean`), the first step of the Gram rung (plan below): the line letters `lc`, `ls`, the towers `hT`,
their convergence (`summable_mn`, `summable_hT_term`) and the heat equation `∂ₓ lc_{k+1} = ∂_y ls_k`, `∂ₓ ls_{k+1} = -∂_y lc_k`
(`hasDerivAt_lc_x`, `hasDerivAt_ls_y`, `hasDerivAt_ls_x`, `hasDerivAt_lc_y`).
Wave C6-L27 (`Tower/C6/GLipschitz.lean`): `∫₀^∞ v^j e^{av} dv = j!/(-a)^{j+1}` for `Re a < 0` (`integral_pow_mul_cexp_Ioi`), the Fourier
transform of `η₊^{k-1} e^{2πiη₊z}` (`fourier_gz`) and, by Mathlib's Poisson summation, **`lipschitz_char`**:
`Σ_{J ≥ 0} (x + J)^{k-1} e^{2πi(x+J)z} = Σ_{n ∈ ℤ} (k-1)!/(-2πi(z - n))^k e^{2πinx}` for `k ≥ 2`, `Im z > 0`, `0 < x < 1`.
Wave C6-L28 (`Tower/C6/GLattice.lean`): for `k ≥ 3` the lattice sum `Σ_{(n,b) ∈ ℤ²} e(nx)/(n·iy + b)^k` converges absolutely
(`summable_latT`, from `EisensteinSeries.summable_norm_eisSummand`); summed by rows (`row_pos`, `row_neg`, `row_zero`, the first by
`EisensteinSeries.qExpansion_identity_pnat`) it is **`lattice_rows`**: `-(2πi)^k B_k/k! + ((-2πi)^k/(k-1)!) Σ_n (e((n+1)x) + (-1)^k e(-(n+1)x)) S_{n+1}(y)`,
i.e. `B_k`-term plus the letter `2 lc_k` or `2i ls_k` (`ofReal_lc`, `ofReal_ls`).
Wave C6-L29 (`Tower/C6/GSigma.lean`): the same sum by columns (`col_zero` from the Bernoulli Fourier series, `col_pos`, `col_neg` from
the Lipschitz formula), **`lattice_cols`**: `(iy)^{-k} (-(2πi)^k B_k(x)/k! + ((-2πi)^k/(k-1)!) ((-1)^k hT_k(x, 1/y) + hT_k(1-x, 1/y)))`,
and **`sigma_map`** (rows = columns), Brunault–Zudilin's `E^(k)_(0,x)(iy) = i^k y^{-k} E^(k)_(x,0)(i/y)` for `k ≥ 3`, in complex form.
Wave C6-L30 (`Tower/C6/GSigmaReal.lean`): the row sum is `2 lc_k` for even `k` and `2i ls_k` for odd `k` (`row_sum_even`,
`row_sum_odd`), and dividing by `(-2πi)^k/(k-1)!` gives the σ-map in real form for `k ≥ 3`, `0 < x < 1`, `y > 0`:
**`sigma_map_even`**: `B_k/k - 2 lc_k(x,y) = (-1)^{k/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) - hT_k(1-x, 1/y))` and
**`sigma_map_odd`**: `-2 ls_k(x,y) = (-1)^{(k-1)/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) + hT_k(1-x, 1/y))`.
Wave C6-L31 (`Tower/C6/GTwoLimit.lean`), the constant of the case `k = 2`: `Σ_{J ≥ 0} (J+x) e^{-a(J+x)}` in closed form
(`tsum_tower_one`), `Y² hT₂(x,Y) = Σ_m φ(2π(m+1)Y)/(2π(m+1))²` (`sq_mul_hT_two`) with `φ → 1` at `0⁺` and `0 ≤ φ ≤ 3 + 2/x`, and by
dominated convergence and `ζ(2) = π²/6`, **`tendsto_sq_mul_hT_two`**: `Y² hT₂(x, Y) → 1/24` as `Y → 0⁺` (`0 < x ≤ 1`).
Wave C6-L32 (`Tower/C6/GTwoSigma.lean`), the case `k = 2`: `∂ₓ hT₃ = 2 hT₂ + Y ∂_Y hT₂` and `∂_Y (Y² hT₂) = Y ∂ₓ hT₃`
(`hasDerivAt_hT3_x`, `hasDerivAt_sq_mul_hT2`), the `k = 3` σ-map differentiated in `x` (`deriv_sigma_three`), the heat equation
`∂_y lc₂ = -dC₂`, so `F(y) = 2 lc₂ + y⁻² hT₂(x,1/y) + y⁻² hT₂(1-x,1/y) - y⁻² B₂(x)/2 - 1/12` is constant on `y > 0` and tends to `0`
(`tendsto_lc_atTop`, `tendsto_sq_mul_hT_two`): **`sigma_map_two`**, and **`sigma_map_even_two_le`**, the even σ-map for every
even `k ≥ 2`.  Step 3 of the plan is complete.
Wave C6-L33 (`Tower/C6/GLettersSix.lean`), step 4: the characters of `ℤ/d` (`sum_cos_div`), the distribution relation
`Σ_{j<d} lc_k(j/d, y) = d lc_k(0, dy)` (`lc_distribution`), `E₂(iy) = 1 - 24 lc₂(0,y)` and `E₄(iy) = 1 + 240 lc₄(0,y)` (Mathlib's
`tsum_prod_pow_eq_tsum_sigma`), and the Gram letters at `t = 1/6`: **`Pax_eq_lc`** `P(iy) = 4 - 48 (lc₂(1/6,y) + lc₂(1/2,y))` and
**`g4_eq_lc`** `g₄(iy) = 96 lc₄(1/6,y) - 96 lc₄(1/3,y) + 32 lc₄(1/2,y) - 32 lc₄(0,y)`.
Wave C6-L34 (`Tower/C6/RegInt.lean`), the first part of step 5: constant terms at both ends (`HasCTtop`, `CTtop`,
`HasCTzero`, `CTzero`; the constant of a polynomial expansion is unique, `HasCTtop.unique`), the class `IsPP f A B` of
functions with `f(y) = A(1/y) + O(e^{-κ/y})` on `(0, 1]` and `f(y) = B(y) + O(e^{-κy})` on `[1, ∞)`, and the regularised
primitive `rp f (y) = CT_∞(∫₁^Y f) - ∫₁^y f`, i.e. `Reg ∫_y^{→∞} f`: its expansions (`rp_eq_of_one_le`, `rp_eq_of_le_one`,
through the polynomial antiderivatives `intB`, `intA`), **`IsPP.isPP_rp`** (for `A₀ = A₁ = 0` the primitive is again `IsPP`),
linearity on `(0, ∞)` and `rp f(y) = ∫_y^∞ f` for `B = 0`.  The length-one value `CT₀(rp f)` is `M*(f, 1)`.
Wave C6-L35 (`Tower/C6/RegWord.lean`): `IsPP` is an algebra (`IsPP.add`, `IsPP.const_mul`, **`IsPP.mul`**, through
`prod_rem_bound`); letters (`IsLetter`: no constant and no `1/y` term at `0`) times `IsPP` functions are letters, and the
regularised words `RI₁ f = CT₀(rp f)`, `RI₂ f g = CT₀(rp(f · rp g))`, `RI₃ f g h = CT₀(rp(f · rp(g · rp h)))` are multilinear
(`RI3_add_left`, …, `RI2_const_mul_right`) and depend only on the letters on `(0, ∞)` (`RI3_congr`, `RI2_congr`).  Numerically
(`T230-N1`) `-i RI₃` is Brunault–Zudilin's `Λ` word by word.
Wave C6-L36 (`Tower/C6/GLetterPP.lean`): the real line letters `lE k x = B_k/k - 2 lc_k(x, ·)` (even `k`) and
`lO k x = -2 ls_k(x, ·)` (odd `k`) are letters for `0 < x < 1` (**`isPP_lE`**, **`isPP_lO`**: at infinity `|lc|, |ls| ≤
lcA_k e^{-πy}`; at `0` the σ-map leaves `(-1)^⌊k/2⌋ (B_k(x)/k) y^{-k}` plus towers `≤ hT_k(x, 1/2) e^{-πx/y}`), the weight-four
letter at `x = 0` is a letter through `E₄(i/y) = y⁴ E₄(iy)` (**`isPP_lE_four_zero`**), and so are the Gram letters
`P = 24 (lE₂(1/6) + lE₂(1/2))` and `g₄ = -48 lE₄(1/6) + 48 lE₄(1/3) - 16 lE₄(1/2) + 16 lE₄(0)` (`isLetter_Pax`, `isLetter_g4`).
Wave C6-L37 (`Tower/C6/LemmaNa.lean`), Lemma N, analytic half: an `IsPP` function tending to `0` at infinity has `B = 0`
(`IsPP.B_eq_zero`), so its regularised primitive is `∫_y^∞`; `g₄, A₀ → 0` and `P → 4` (`tendsto_g4_atTop`, `tendsto_A0_atTop`,
`tendsto_Pax_atTop`); the inner primitives are `rp g₄ = A₀` and `rp(g₄ · rp g₄) = A₀²/2` (`rp_g4`, `rp_g4_A0`, by the
improper fundamental theorem with `-A₀²/2`); the counterterm integrates to `∫_y^∞ ct = 2/(15309 y⁷) + C₀/(81 y⁴) + 2C₀²/(3y)`
(`integral_ctQ_Ioi`), which has no constant term, and `|∫₀^y (P A₀² - ct)| ≤ K y` (`fQ_bound_Ioc`, `rungC0`), so
**`RI3_Pax_g4_g4`**: `RI₃(P, g₄, g₄) = (2/π) Q₀₀`.  Numerically (`T232-N1`) the 71 words of the integral member at `t = 1/6`
give the same value, `f_L(1/6) = (2/π) Q₀₀` to `1e-14`.
Wave C6-L38 (`Tower/C6/RegLin.lean`, and `Tower/C6/LemmaNb.lean` written by `tools/gen_lemma_nb.py`), C1a and Lemma N: a
letter vanishing on `(0, ∞)` kills a regularised word in any position (`RI3_eq_zero_left`, …), the odd line letters vanish at
`x = 1/2` (`lO_half`), and `RI₃` is linear in each slot for combinations of letters (`RI3_lin2_left`, `RI3_lin4_mid`,
`RI3_lin4_right`).  `fL t` is the integral member of the admissible line family, 71 regularised words in the real letters at
`x = t, 2t, 3t, 0` with coefficients `φ_w s_w`; at `t = 1/6` the 39 words with an odd letter at `x = 1/2` vanish and the 32 others
are the expansion of `RI₃(P, g₄, g₄)` (`RI3_Pax_g4_g4_expand`): **`fL_one_sixth`** (C1a), and with `RI3_Pax_g4_g4`,
**`lemmaN`**: `Q₀₀ = (π/2) f_L(1/6)`.  Of step 5 only `M*` remains (71 of the 128 words of the family carry a
nonzero coefficient in the integral member).
Wave C6-L39 (`Tower/C6/Mstar.lean`), the regularised Mellin transform: the expansions of an `IsPP` function are unique
(`IsPP.A_unique`, `IsPP.B_unique`), so `M*(f, w) = ∫₁^∞ (f - B) y^{w-1} + ∫₀¹ (f - A(1/y)) y^{w-1} - Σ b_j/(j + w) + Σ a_j/(w - j)`
(terms with a zero denominator omitted: the constant term at a pole) is well defined for integer `w` (`Mstar`, `IsPP.Mstar_eq`);
it is linear (`Mstar_add`, `Mstar_const_mul`), vanishes on constants (`Mstar_const`), is the Mellin transform when there are no
pure powers (`IsPP.Mstar_eq_integral`), and `M*(f, 1) = RI₁ f` for letters (`IsPP.Mstar_one`).  Step 5 of the plan is complete.
Wave C6-L40 (`Tower/C6/RegIBP.lean`), preparation for step 7: a regularised primitive is determined by its derivative and its
constant term at `∞` (`rp_eq_of_hasDerivAt`, `IsPP.hasCTtop_rp`), and integration by parts lowers the length of a word with a
derivative letter `du` (`u` with expansions `A`, `B`): `RI₃(f, g, du) = B₀ RI₂(f, g) - RI₂(f, g u)`, `RI₃(f, du, h) = RI₂(f, u h) - RI₂(f u, h)`,
`RI₃(du, g, h) = RI₂(u g, h) - A₀ RI₂(g, h)` and the two length-two cases (`RI3_ibp_right`, `RI3_ibp_mid`, `RI3_ibp_left`,
`RI2_ibp_right`, `RI2_ibp_left`): with the heat equation of wave C6-L26 this is the line form of Brunault–Zudilin's (22).
Wave C6-L41 (`Tower/C6/RegBound.lean`), step 7, part 1: pure-power expansions with a size (`PPB f A B E κ N`: remainders `≤ E e^{-κ/y}`,
`E e^{-κy}`, degrees `≤ N`, coefficients `≤ E`); the size is multiplicative for products (`PPB.mul`) and the regularised primitive is
bounded (`PPB.isPPB_rp`), so **`RI3_bound`**: `|RI₃(a, b, c)| ≤ C(κ, N) E_a E_b E_c`, the regularised word is a bounded trilinear form.
The `t`-derivative of a word will follow from this by the trilinear telescoping, without differentiating under the integral sign.
Wave C6-L42 (`Tower/C6/RegDeriv.lean`), step 7, part 2: letters with a size (`LB`), curves of letters differentiable in size
(`LD t F dF κ N`: `F s - F t - (s - t) dF` has size `≤ E |s - t|²` near `t`), and the Leibniz rule **`RI3_hasDerivAt`**:
`d/ds RI₃(F s, G s, H s) = RI₃(dF, G, H) + RI₃(F, dG, H) + RI₃(F, G, dH)` at `t` (error `≤ 23 C E³ |s - t|²`, from `RI3_le` and the
perturbation lemmas `RI3_pert_left`, `RI3_pert_mid`, `RI3_pert_right`).  Remaining for the derivative of `f_L`: the line letters are
such curves, with `dF` the `y`-derivative of the letter of weight one less (heat equation), including the weight-one letter.
Wave C6-L43 (`Tower/C6/CurveTop.lean`), step 7, part 3: the second-order Taylor bound `taylor2`, applied termwise to the double
series: `|lc_{k+1}(x₂, y) - lc_{k+1}(x₁, y) - (x₂ - x₁) dS_k(x₁, y)| ≤ (2π)² S_{2,k}(y) (x₂ - x₁)²` (`lc_taylor`), the same for `ls`
with `dC` (`ls_taylor`), with `S_{a,b}(y) = Σ m^a n^b e^{-2πmny} ≤ S_{a,b}(1/2) e^{-πy}` for `y ≥ 1` (`mnS`, `mnS_le`), and
`|dS_k|, |dC_k| ≤ 2π S_{1,k}` (`abs_dS_le`, `abs_dC_le`).  This is the side at infinity of the letters as `LD` curves; the towers
(the side at `0`) are next.
Wave C6-L44 (`Tower/C6/CurveBot.lean`), step 7, part 4: the general tower sums `twr a b x Y = Σ m^a (J + x)^b e^{-2πmY(J + x)}`
(`hT k = twr 0 (k - 1)`), their termwise `x`-derivative `twrx` and the majorant `twU a b x₀ Y` on `x ∈ [x₀, 1]`, which decays like
`e^{-πx₀Y}` (`twU_le`); `|twr(x₂) - twr(x₁) - (x₂ - x₁) twrx(x₁)| ≤ (b + 2πY)² twU_{a+2,b}(x₀, Y) (x₂ - x₁)²` (`tw_taylor`), hence
`∂ₓ twr = twrx` (`hasDerivAt_tw`), and `|twrx| ≤ (b + 2πY) twU_{a+1,b}` (`abs_twx_le`).  Next: the `x`-derivative of the σ-map (the
expansion at `0` of `dS`, `dC`) and the letters `lE k (c t)`, `lO k (c t)` as `LD` curves.
Wave C6-L45 (`Tower/C6/CurveSigma.lean`), step 7, part 5: rates and degrees of pure-power data can be weakened and every `IsPP`
function has such data (`PPB.mono_rate`, `PPB.mono_deg`, `IsPP.exists_PPB`), so curves are brought to a common rate and degree:
`LDx` and the Leibniz rule `RI3_hasDerivAt'`; `dS`, `dC` are continuous in `y`; the `x`-derivative of the σ-map:
`-2 dS_{k-1}(x, y) = (-1)^{k/2} y^{-k} (B_{k-1}(x) - twrx(x, 1/y) + twrx(1 - x, 1/y))` (`dsigma_even`) and its odd analogue
(`dsigma_odd`); `ppb_of_bounds`, the quantitative `isPP_of_bounds`.
Wave C6-L46 (`Tower/C6/CurveLetter.lean`, written by `tools/gen_curve_letter.py`), step 7, part 6: the letters are curves
differentiable in size.  `x ↦ lE k x` (even `k ≥ 2`) and `x ↦ lO k x` (odd `k ≥ 3`) are `LDx` curves at every `x ∈ (0, 1)`
with derivative letters `-2 dS (k-1) x`, `-2 dC (k-1) x` (`ldx_lE_x`, `ldx_lO_x`); a linear change of parameter
(`LD.comp_mul`) gives `s ↦ lE k (c s)`, `lO k (c s)` at `t` with `0 < c t < 1` (`ldx_lE`, `ldx_lO`).  The Taylor remainder is
bounded at `∞` termwise and at `0` through the σ-map (`rem_even_eq`, `rem_odd_eq`, `tw_taylor_soft`, `bernoulli_taylor`).
Next: the weight-one letter and its σ-map, then the derivative of `fL` (Leibniz rule, heat equation, integration by parts).
Wave C6-L47 (`Tower/C6/WeightOne.lean`), step 7, part 7: the weight-one letter.  `∂_Y (Y twr 0 0 x Y) = twrx 0 1 x Y`
(`hasDerivAt_mul_tw00`); `lO 1 x` and its σ-form `lO1G x` have the same `y`-derivative `-2 dS 1 x y`, so
`lO 1 x y = lO1G x y + cone x` (`lO_one_eq`), and `y ↦ lO 1 x y - cone x` has pure-power behaviour (`isPP_lO_one`:
`(x - 1/2)/y` at `0`, the constant `-cone x` at `∞`).  Next: `cone x = cot(πx)/2`.
Wave C6-L48 (`Tower/C6/WeightOneCot.lean`), step 7, part 8: `cone x = cot(πx)/2` (`cone_eq`, `lO_one_eq_cot`).  Summing over `m`
first, `twr 0 0 x Y = Σ_J e^{-s_J}/(1 - e^{-s_J})` (`hasSum_twr_zero_zero_J`); `Y (twr 0 0 x Y - twr 0 0 (1-x) Y) → cot(πx)/2`
as `Y → 0+` by dominated convergence in `J` (`tendsto_mul_tw_diff`, with `gY_diff_abs_le` from `s² e^{-s} ≤ (1 - e^{-s})²`)
and the Mittag-Leffler expansion `Σ_J (1/(J+x) - 1/(J+1-x)) = π cot(πx)` on `(0, 1)` (`hasSum_cot_real`, from Mathlib's
complex statement).  Next: the derivative of `fL` (Leibniz rule, heat equation, integration by parts).
Wave C6-L49 (`Tower/C6/LetterIBP.lean`), step 8, part 1: the derivative of a word as two-letter words.  The derivative
letter of `lE k (c t)` is `c ∂_y u`, `u = lO (k-1) (c t)` (`k = 2`: `u = lO 1 (c t) - cone (c t)`), that of `lO k (c t)` is
`c ∂_y u`, `u = -lE (k-1) (c t)` (`IsPrim`, `isPrim_lE_two`, `isPrim_lE`, `isPrim_lO`).  For three `Slot`s, `word_hasDerivAt`:
`d/dt RI₃(F₁, F₂, F₃) = c₁ RI₂(u₁ F₂, F₃) + c₂ (RI₂(F₁, u₂ F₃) - RI₂(F₁ u₂, F₃)) + c₃ (b₃ RI₂(F₁, F₂) - RI₂(F₁, F₂ u₃))`.
Next: the derivative of `fL` itself (generated from the 71 words), then the product (Fay) identities: 25 coefficient
identities at the arguments `t`, `2t`, `3t`, weights 4 to 6.
Wave C6-L50 (`Tower/C6/FLDeriv.lean`, written by `tools/gen_fl_deriv.py`), step 8, part 2: **`hasDerivAt_fL`**: for
`0 < t < 1/3`, `fL` is differentiable at `t` with derivative `fLd t`, a combination of two-letter words whose letters are
line letters and products of a line letter with a primitive (`lO 1 x - cone x`, `-lE 2 x`, `lO 3 x`, `-lE 4 x`).
Next: the product (Fay) identities, which turn these products into single letters.

Wave C6-L51 (`Tower/C6/FayCoef.lean`, `Tower/C6/FayPoint.lean` written by `tools/gen_fay_point.py`), step 9, part 1: Fay's
identity in Fourier form.  The line letters are bilateral Fourier series in the characteristic,
`Λ_k(x) = Σ_{m ∈ ℤ} c_k(m) e(mx)`, with `c_k(m) = p_k(u(m))`, `u(m) = 1/(1 - q^m)`, `q = e^{-2πy}` (`uq`, `pk`, `c0`, `cF`).
Fay's identity for the Kronecker series, `F(x₁,α₁) F(x₂,α₂) = F(x₁+x₂,α₁) F(x₂,α₂-α₁) + F(x₁+x₂,α₂) F(x₁,α₁-α₂)`, is in this
form a pointwise identity between the coefficients at `(m, m+n)`, and its Taylor coefficients in `(α₁, α₂)` are polynomial
identities in `u(m)`, `u(n)`, `u(m+n)` modulo `uq_mul : u(m) u(n) = u(m+n) (u(m) + u(n) - 1)`, with
`uq_neg : u(-n) = 1 - u(n)`.  **`fayPt_i_j`** (the seven pairs `(i, j)` of weights 4, 5, 6 that the Gram rung uses): the
coefficient identity for all integers `m`, `n`, including the lines `n = 0`, `m = 0`, `m + n = 0`, which carry the single
letters.  Next: the bilateral series, their products, and the passage from the coefficients to the letters.

Wave C6-L52 (`Tower/C6/Bilateral.lean`), step 9, part 2: bilateral series.  `Tame q f` (bounded for `m ≥ 0`, `O(q^{-m})`
for `m < 0`), `BS f z = Σ_{m ∈ ℤ} f(m) z^m`, absolutely convergent for `q < |z| < 1` (`Tame.summable_norm`).  Products of
two bilateral series are double series over `ℤ × ℤ`; in the coordinates `(m, n)` with the monomial `z₁^m z₂^{m+n}` the six
kinds of terms of the pointwise identity sum to `BS a z₁ · BS b z₂` (`a(m) b(m+n)`), `BS f (z₁z₂) · BS g z₂` (`f(m) g(n)`),
`BS f (z₁z₂) · BS g z₁` (`f(m+n) g(-n)`) and `BS h (z₁z₂)`, `BS h z₂`, `BS h z₁` (the three lines)
(`Tame.hasSum_typeA … typeD2`).  **`fay_damped`**: a pointwise identity of the shape of `fayPt_i_j` between tame families
gives the identity between the products of bilateral series for `q < |z₁|, |z₂|, |z₁z₂|`, `|z₁|, |z₂| < 1`.  Next: the
radial limit `|z| → 1` and the identification of the bilateral series with the line letters.

Wave C6-L53 (`Tower/C6/FayLimit.lean`), step 9, part 3: the radial limit.  `eC x = e^{2πix}`; `Decay q f`
(`|f(m)| = O(q^{|m|})`); **`Decay.tendsto_BS`**: `BS f (r e(x)) → BS f (e(x))` as `r → 1⁻` (dominated convergence on `ℤ`).
`RadLim f x L` (the radial limit of the bilateral series at `e(x)` is `L`), `RadLim.const_mul`, `RadLim.tendsto_sq` (along
`z₁z₂ = r² e(x₁+x₂)`).  **`fay_limit`**: under the hypotheses of `fay_damped` and radial limits of all the series
involved, the identity holds between the limits.  Next: the coefficients `cF k q` are tame (decaying for `k ≥ 2`, a
Heaviside part plus a decaying part for `k = 1`), their radial limits, and the limits as line letters.

Wave C6-L54 (`Tower/C6/FayCF.lean`), step 9, part 4: the coefficients.  `hv` (Heaviside coefficients) with
`BS hv z = 1/2 + z/(1-z)` (`hasSum_hv`) and radial limit `1/2 + e(x)/(1-e(x))` for `e(x) ≠ 1` (`radLim_hv`).  For `m ≠ 0`,
`P = q^{|m|}`, `v = 1/(1-P)`: `u(m) = v` or `1 - v`, `u(u-1) = P v²`, `|u| ≤ 1/(1-q)`; `p_k(u) = u(u-1) s_k(u)` for
`k ≠ 1`, so `cF k q` decays (`decay_cF`), and `cF 1 q = hv + cFd q` with `cFd q` decaying (`decay_cFd`); **`tame_cF`**.
`LamC k q x` is the radial limit of the bilateral series of `cF k q` at `e(x)` (`BS (cF k q) (e(x))` for `k ≠ 1`,
`1/2 + e(x)/(1-e(x)) + BS (cFd q) (e(x))` for `k = 1`): **`radLim_cF`**.  Next: Fay's identity for `LamC` (the seven
pairs and the regular combinations at `x₁ + x₂ = 0`), then `LamC` as line letters.

Wave C6-L55 (`Tower/C6/FayReal.lean`, `Tower/C6/FayLam.lean` written by `tools/gen_fay_lam.py`), step 9, part 5: Fay's
identity for the limits.  **`fay_real`**: a pointwise identity between the coefficients `cF`, in the shape of
`fayPt_i_j`, gives the identity between the limits `LamC k q x` when `e(x₁), e(x₂) ≠ 1` and either `e(x₁+x₂) ≠ 1` or no
weight one occurs at `x₁ + x₂`.  **`fayL_i_j`** (seven pairs, weights 4, 5, 6): `FAY_{i,j}(x₁, x₂)` for `LamC`.
**`fayLreg_0_2`, `fayLreg_0_3`, `fayLreg_0_4`, `fayLreg_1_3`**: the regular combinations `FAY_{i,j} + FAY_{i+1,j-1}`, in
which the terms with `Λ_1(x₁+x₂)` cancel; they hold for all `x₁, x₂` with `e(x₁), e(x₂) ≠ 1`, in particular at `x₂ = -x₁`,
and replace the degenerate (derivative) form of Fay's identity.  Next: `LamC` as line letters (`-lE k`, `-i lO k`,
`-i (lO 1 - cot(πx)/2)`), then the five product identities of the groups of `fLd`.

Wave C6-L56 (`Tower/C6/GeomPow.lean` written by `tools/gen_geom_pow.py`, `Tower/C6/LetterRows.lean`), step 9, part 6: the
rows of the letters.  **`hasSum_pow_geom_p`** (`p = 0, …, 5`): `Σ_n n^p Q^n = pk (p+1) (1/(1-Q))` for `0 ≤ Q < 1`, by
the recursion from the index shift; `bernoulli_six_div`.  With `q = e^{-2πy}`: `ew y (m, n) = (q^{m+1})^{n+1}`, the row
sums `Σ_n (n+1)^{k-1} ew y (m, n) = rowc k (q^{m+1})` (`hasSum_row`), and **`hasSum_lc_rows`**, **`hasSum_ls_rows`**:
`lc k x y = Σ_m cos(2π(m+1)x) rowc k (q^{m+1})`, `ls k x y = Σ_m sin(2π(m+1)x) rowc k (q^{m+1})` (`1 ≤ k ≤ 6`).  Next:
the bilateral series on the unit circle from these rows: `LamC` as line letters.

Wave C6-L57 (`Tower/C6/LamLetters.lean`), step 9, part 7: the limits are the letters.  With `q = e^{-2πy}`:
`BS (cF k q) (e(x)) = lc + i ls + c0 k + (-1)^k (lc - i ls)` for `2 ≤ k ≤ 6` (`BS_cF_unit`, from the rows and the
reflection `p_k(1-u) = (-1)^k p_k(u)`), hence **`LamC_two`, `LamC_four`, `LamC_six`**: `LamC k q x = -lE k x y`, and
**`LamC_three`, `LamC_five`**: `LamC k q x = -i lO k x y`.  For weight one, `BS (cFd q) (e(x)) = 2 i ls 1 x y`
(`BS_cFd_unit`) and `1/2 + e(x)/(1 - e(x)) = (i/2) cot(πx)` (`half_add_eC`): **`LamC_one_eq`**:
`LamC 1 q x = -i (lO 1 x y - cot(πx)/2)` for `e(x) ≠ 1`.  Next: the five product identities of the groups of `fLd`
between the real letters (generated from the certificates), then the regrouped derivative of `fL`.

Wave C6-L58 (`Tower/C6/LetterParity.lean`, `Tower/C6/FayGroups.lean`, the latter written by `tools/gen_fay_groups.py`),
step 9, part 8: the product identities of the groups of `fLd`.  Parity of the letters (`lE_neg`, `lO_neg`, `lO_zero`,
`cot_pi_neg`) and `eC_ne_one`, `eC_neg_ne_one` (`e(±x) ≠ 1` for `0 < x < 1`).  The products of a primitive with a letter
in `fLd` collect into fifteen groups (by the fixed last or first letter of the two-letter word); five vanish identically
and the other ten fall into five classes up to a factor.  With `X_1(p) = lO 1 (pt) - cone (pt)`, `X_k(p) = lE k (pt)`
(`k` even), `X_k(p) = lO k (pt)` (`k` odd), for `0 < t < 1/3` and `y > 0`: **`fayGroup_w4`** (2 products of weight 4
`=` letters `lE 4` at `0, 3t`), **`fayGroup_w5`** (15 products `=` letters `lO 5` at `t, 2t, 3t`), **`fayGroup_w6a`**
(3 products `=` `lE 6` at `0, 3t`), **`fayGroup_w6b`** (15 products `=` `lE 6` at `0, t, 2t, 3t`), **`fayGroup_w6c`**
(16 products `= 0`).  Each is a rational combination of instances of `fayL_i_j` at `(p₁t, p₂t)` and `fayLreg_i_j` at
`(pt, -pt)`, found by exact elimination and checked symbolically by the generator, with the limits `LamC` replaced by
the letters.  Next: the regrouped derivative of `fL` (two-letter words in line letters only).

Wave C6-L59 (`Tower/C6/LetterSixZero.lean`, `Tower/C6/RegLin2.lean`, `Tower/C6/FLRegroup.lean`, the last written by
`tools/gen_fl_regroup.py`), step 9, part 9: the derivative of `f_L` as two-letter words in line letters.
`lE 6 0 = E₆(iy)/252` is a letter (`E6ax_axis` from Mathlib's `q`-expansion, `E6ax_inv`: `E₆(i/y) = -y⁶ E₆(iy)`,
`isPP_lE_six_zero`, **`isLetter_lE_six_zero`**).  `RI₂` is linear in each place over finite families of letters
(`RI2_sum_left`, `RI2_sum_right`), so a pointwise linear relation between letters gives the relation between the words
(**`RI2_relation_left`**, **`RI2_relation_right`**); products of a letter and a primitive are letters
(`IsLetter.mul_prim`, `IsLetter.prim_mul`, `hasPP_prim_two`, …).  In `fLd` the 253 words with a product are collected
into the fifteen groups (`fLd_pf_k_c`: fixed last letter; `fLd_lf_k_c`: fixed first letter); with the product
identities `fayGroup_w4`, …, `fayGroup_w6c` each group is a combination of words in single letters (five groups
vanish).  **`fLd_eq_fL2`**: `fLd t = fL2 t` on `(0, 1/3)`, where `fL2` is a combination of 37 words `RI₂(letter, letter)`:
20 of total weight 9 (`RI₂(lO 3, lE 6)`, `RI₂(lO 5, lE 4)`), 15 of weight 7 and 2 of weight 5 (the boundary terms), all
of odd total weight; **`hasDerivAt_fL2`**: `HasDerivAt fL (fL2 t) t`.  Next: Lemma R (Rogers–Zudilin on the line) for
the words `RI₂(E_u, E_v)` of odd total weight.

Plan for the rest of Theorem B (steps 10 ff., "H-frame").  After the Rogers–Zudilin substitution both factors are kept as
`q`-series in the same variable `Z`: with `H_K(x, Z) = Σ m^{K-1} cos/sin(2πmx) e^{-2πmnZ}` (power on `m`), every word is
`RI₂(L_k(α), L_l(β)) = c · ∫₀^∞ Z^{k+l-3} (H̃_{k-1}(β) H̃_{l-1}(α) - κκ) dZ` + Mellin transforms of single letters, where
`H̃_K = 2 H_K + κ_K` and `κ_K` is a polynomial in `cot(πx)`; all product integrals converge absolutely.  The antiderivative
is `Ψ(t) = Σ_q d_q ∫ Z^{A+B} (H̃_A(at) H̃_B(bt) - κκ) dZ` (36 terms), its derivative is taken under the integral sign, and the
matching with `fL2` needs two instances of Fay's identity for the derivatives of `Λ₁`.

Wave C6-L60 (`Tower/C6/QSeries2.lean`), step 10, part 1: the two-parameter `q`-series `qc a b x Z`, `qs a b x Z`
(`Σ m^a n^b cos/sin(2πmx) e^{-2πmnZ}`): summability and the majorant `mnS` (`abs_qc_le`, `abs_qs_le`),
**`hasDerivAt_qc_x`**, **`hasDerivAt_qs_x`** (`∂ₓ qc a b = -2π qs (a+1) b`, `∂ₓ qs a b = 2π qc (a+1) b`), the line
letters and the derivative letters in this notation (`lc_eq_qc`, `ls_eq_qs`, `dS_eq_qs`, `dC_eq_qc`), parity, continuity
in `Z`; the letters `Hq K` (`qc (K-1) 0` for even `K`, `qs (K-1) 0` for odd `K`) with **`hasDerivAt_Hq_x`**:
`∂ₓ H_K = sK K · 2π · H_{K+1}`.  Next: the polynomials `κ_K` in `cot(πx)`, the towers and their relation to `H_K`
(the weight-one σ-map differentiated in `x`).

Wave C6-L61 (`Tower/C6/KappaTower.lean`), step 10, part 2: `hasDerivAt_cot_pi`; `kap K`: `κ_1 = cot(πx)/2`,
`κ_{K+1} = sK K · κ_K'/(2π)`, and **`hasDerivAt_kap`**: on `(0, 1)`, `∂ₓ κ_K = sK K · 2π · κ_{K+1}` (the rule of `H_K`, so
`2 H_K + κ_K` is closed under `∂ₓ`; obtained from the towers, `hasDerivAt_kap_of_tower`); the towers
`GTw j x t = Σ n^j [e^{-2πn(J+x)t} + (-1)^{j+1} e^{-2πn(J+1-x)t}]` with **`hasDerivAt_GTw`**: `∂ₓ GTw j = -2πt GTw (j+1)`,
and the corrections `corrT` of weight one and two; **`tower_eq_Hq`**: for `0 < x < 1`, `t > 0` and every `j`,
`GTw j x t - corrT j x t = cL (j+1) t^{-(j+1)} (2 H_{j+1}(x, 1/t) + κ_{j+1}(x))`, by induction on `j` from the σ-map
of weight one (`lO_one_eq_cot`): the relation at `t = 1` makes `κ_{j+1}` differentiable on `(0, 1)`, and both sides are
differentiated in `x`; `Hq_eq_tower` (solved for the completed letter).  Next: the
behaviour of the completed letters as `Z → 0`, the product integrals and their derivative in `t`.

Wave C6-L62 (`Tower/C6/HSmall.lean`), step 10, part 3: the completed letter `Ht K x Z = 2 H_K(x, Z) + κ_K(x)`;
**`abs_Ht_le_small`**: `|Ht (j+1) x Z| ≤ CH j x₀ / Z` on `(0, 1]` for `x ∈ [x₀, 1 - x₀]` (through `Hq_eq_tower`: the towers
decay like `e^{-π x₀/Z}`, `abs_GTw_le`, and the corrections of weight one and two give the single power, `abs_corrT_le`);
`abs_kap_le` (`κ_K` bounded on `[x₀, 1 - x₀]`); `abs_Ht_sub_kap_le` (`|Ht - κ| ≤ EH e^{-πZ}` for `Z ≥ 1`); the completed
products `PiF A B x y n Z = Z^n (Ht A x Z Ht B y Z - κ_A(x) κ_B(y))` with the majorant `abs_PiF_le`
(`PM (Z^n + e^π) e^{-πZ}`, `n ≥ 2`) and **`integrableOn_PiF`**; `PiT A B x y n` = the integral over `(0, ∞)`
(`PiT A B x y (s-1) = Π̃(A, x; B, y; s)`).  Next: the derivative of `PiT A B (a t) (b t) n` in `t` (Lemma D′).

Wave C6-L63 (`Tower/C6/PiDeriv.lean`), step 10, part 4: `hasDerivAt_Ht` (`∂ₓ H̃_K = sK K · 2π · H̃_{K+1}` on `(0, 1)`);
`hasDerivAt_PiF_t` (the integrand along the ray `(a t, b t)`); **`hasDerivAt_PiT`** (Lemma D′): for `a, b > 0` and
`0 < a t₀, b t₀ < 1`, `d/dt PiT (i+1) (j+1) (a t) (b t) n = 2π (a sK (i+1) PiT (i+2) (j+1) .. + b sK (j+1) PiT (i+1) (j+2) ..)`,
by `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with the majorant of `abs_PiF_le` on a neighbourhood of `t₀`.

Plan for Lemma R′ (step 11).  For `f = L_k(α)`, `g = L_l(β)`, `k + l` odd, `c_f = ε_k B_k(α)/k`, `c_g = B_l/l` (`l` even, else 0):
(I1) `RI2 f g = T1 - c_g M*(f, 2) + c_f M*(rp g, 1 - k)` with the absolutely convergent `T1 = ∫₀^∞ (f - c_f y^{-k})(rp g + c_g y) dy`
(unfold `RI2` into `MsAB` of `f · rp g` at `1`; the polynomial constants cancel); (I2) `M*(rp g, 1 - k) = M*(g, 2 - k)/(1 - k)`
(integration by parts); (I3) by the σ-map of `f`, Tonelli and the substitution `y = ((J + α)/(μ + 1)) u` in each term,
`T1 = (ε_k/π) ∫₀^∞ u^{-k} H_{k-1}(β, 1/u) GT_{l-1}(α, u) du`; then `tower_eq_Hq` turns this into completed products.

Wave C6-L64 (`Tower/C6/T1Terms.lean`), step 11, part 1: the term families `t1Phi` (of `T1`) and `t1Psi` (of the
`H`-frame side), indexed by `((m, J), (μ, ν))`; **`phi_subst`** (the substitution in one term), `integral_t1Phi_eq`,
`integral_abs_t1Phi_eq` (the integrals of the terms and of their absolute values agree), `integrableOn_t1Phi`,
`integrableOn_t1Psi`.

Wave C6-L65 (`Tower/C6/T1Sums.lean`), step 11, part 2: `exp_neg_le_factorial_div`; polynomial bounds at small argument
`twr_zero_le_poly`, `mnS_zero_le_poly` (with `W2 N = Σ m^{-N} n^{-2}`); the `S2` series `SBs`; `Hq_eq_trigK`;
**`hasSum_t1Phi`** (the terms `t1Phi` sum to `hT (a+2) x (1/y) / y^{a+2} · SBs a b β y`) and **`hasSum_t1Psi`** (the terms
`t1Psi` sum to `H_{a+1}(β, 1/u) / u^{a+2} · twr b 0 x u`, after the permutation `t1Perm` of the indices).

Wave C6-L66 (`Tower/C6/T1Tonelli.lean`), step 11, part 3: finite partial sums of `|t1Phi · y|` are bounded by
`hT (a+2) x (1/y) mnS 0 b y / y^{a+2}` (`sum_abs_t1Phi_le`), which is dominated by `t1K a b x (y e^{-πy} + e^π e^{-πy})`
(`t1Maj_le`); hence `summable_integral_abs_t1Phi`, and **`tonelli_T1`**: for `0 < x ≤ 1`,
`∫₀^∞ hT_{a+2}(x, 1/y) / y^{a+2} · SBs a b β y dy = ∫₀^∞ H_{a+1}(β, 1/u) / u^{a+2} · twr b 0 x u du`
(`integral_tsum_of_summable_integral_norm` on both sides, termwise `integral_t1Phi_eq`).

Wave C6-L67 (`Tower/C6/S2Letter.lean`), step 11, part 4: termwise differentiation gives `∂_y SBs a b β = -2π SBd a b β`
(`hasDerivAt_SBs`), with `SBd = lc_{b+2}(β, ·)` for `a` odd and `= ls_{b+2}(β, ·)` for `a` even; `SBs → 0` at `∞`.  Hence, by
`rp_eq_of_hasDerivAt`, **`rp_lE_SBs`**: `rp (lE (b+2) β) y + B_{b+2}/(b+2) · y = -(1/π) SBs a b β y` (`a` odd) and
**`rp_lO_SBs`**: `rp (lO (b+2) β) y = -(1/π) SBs a b β y` (`a` even), for every `β`: this is `S2 = rp g + c_g y`.  The σ-maps
give the remainder of the first letter in tower form, **`RF_lE`** / **`RF_lO`**:
`L_k(α) - ε_k B_k(α)/k · y^{-k} = -ε_k (hT_k(α, 1/y) ± hT_k(1-α, 1/y)) / y^k` (`+` for `k` even, `-` for `k` odd).

Wave C6-L68 (`Tower/C6/LemmaI1.lean`), step 11, part 5: **`RI2_eq_T1`** ((I1)): if `f` has the pure-power expansions `cf y^{-k}`
at `0` (`k ≥ 2`) and `bf` at `∞`, and `g` has `A_g(1/y)` at `0` (no constant, no `1/y` term) and `cg` at `∞`, then
`RI2 f g = ∫₀^∞ (f - cf y^{-k})(rp g + cg y) dy - cg M*(f, 2) + cf M*(rp g, 1 - k)`.  No parity condition is needed: the
integrals are matched on `(0, 1]` and `(1, ∞)` by two pointwise identities (`I1_core`), and the polar constants cancel
identically (`I1_consts`: `polZero_shift` moves the pole of `cf X^k A_r` at `1` to the pole of `A_r` at `1 - k`, and the two
`(2-k)`-poles cancel).

Wave C6-L69 (`Tower/C6/LemmaI2.lean`), step 11, part 6: **`MsAB_rp_ibp`** ((I2) integrated by parts): for `g` as above, `r = rp g`
(`A_r = intA A_g + C cz`, `B_r = C(-cg) X`) and every integer `w ≤ 0`,
`w MsAB r A_r B_r w = MsAB g A_g (C cg) (w+1) + polInf (C cg) (w+1) - polZero A_g (w+1) - cg - A_r(1) - w polInf B_r w + w polZero A_r w`,
by the fundamental theorem of calculus for `Φ = (r + cg y) y^w` on `(1, ∞)` (`integral_Ioi_of_hasDerivAt_of_tendsto`) and
`Ψ = (r - A_r(1/y)) y^w` on `(0, 1]` (`integral_eq_sub_of_hasDerivAt_of_tendsto`), with the limits from the exponential
remainders of `IsPP`.

Wave C6-L70 (`Tower/C6/LemmaI2c.lean`), step 11, part 7: the constants.  For `w ≤ -1` the `A_g` terms cancel termwise
(`polZero_intA`, `polZero_Ag_succ`, `i2_term`), the `czero` terms cancel and the `cg` terms leave the resonance at `w = -1`
(`i2_consts`), so **`Mstar_rp_mul`**: `w M*(rp g, w) = M*(g, w+1) - [w = -1] cg`, and **`Mstar_rp_eq`** ((I2)):
`M*(rp g, 1-k) = M*(g, 2-k)/(1-k) + [k = 2] cg` for `k ≥ 2`.

Wave C6-L71 (`Tower/C6/T1Comb.lean`), step 11, part 8: the Tonelli interchange redone for the combined terms
`t1Phi(α) + s t1Phi(1-α)` (**`tonelli_T1_comb`**; no integrability of the two towers separately is needed), hence
**`T1_lO_lE`** / **`T1_lE_lO`**: for letters with `k + l` odd,
`∫₀^∞ (L_k(α) - c_f y^{-k})(rp L_l(β) + c_g y) dy = (ε_k/π) ∫₀^∞ H_{k-1}(β, 1/u) u^{-k} GTw_{l-2}(α, u) du`.

Wave C6-L72 (`Tower/C6/LemmaRword.lean`), step 11, part 9: `Z = 1/u` (`integral_inv_Ioi`, from `integral_comp_rpow_Ioi`) and Lemma 60′
under the integral (`U_eq_Z`), hence the **per-word Lemma R′** (`lemmaR_lO_lE`, `lemmaR_lE_lO`): for `k = a + 2`, `l = b + 2`, `k + l` odd,
`RI2(L_k(α), L_l(β)) = (ε_k/π) ∫₀^∞ Z^a H_{a+1}(β, Z) (corrT_b(α, 1/Z) + c_{b+1} Z^{b+1} H̃_{b+1}(α, Z)) dZ - c_g M*(L_k(α), 2)
  + c_f M*(L_l(β), 2-k)/(1-k)` (`c_f = ε_k B_k(α)/k`, `c_g = B_l/l` for `l` even, `0` for `l` odd; the second letter may sit at `β = 0`).

Wave C6-L73 (`Tower/C6/QTsplit.lean`), step 12, part 1: for `0 < α, β < 1` the per-word integral splits into the correction term
and the completed product: `Z^n H_K(β) H̃_L(α) = (1/2) PiF - κ_K(β) Z^n H_L(α)` (`qt_pt`), `Z^n H_L(α)` is integrable for `n ≥ 1`
(`integrableOn_powHq`, majorant `MH (Z^n + e^π) e^{-πZ}`), so **`perword_b0`**, **`perword_b1`**, **`perword_bge2`**:
`∫ = [b=0](α - 1/2) ∫ Z^a H_K(β) - [b=1] ∫ Z^{a+1} H_K(β)/(2π) + c_{b+1} [(1/2) Π̃(K, β; L, α; n) - κ_K(β) ∫ Z^n H_L(α)]`.

Wave C6-L74 (`Tower/C6/QTsplit0.lean`), step 12, part 2: the words with the second letter at `0` (`(k, l) ∈ {(3,4), (5,4), (3,6)}`).
Level-1 completion `κ⁰_K = -B_K/K`, `H̃⁰_K = 2 H_K(0, ·) + κ⁰_K`, `PiF0`, `PiT0`; the product `Z^n H_K(0) H̃_L(α)` is integrable for
`n ≥ K + 2` (`abs_prod0_le`: `H_K(0, Z) ≤ mnS 0 (K-1) Z ≤ (K+1)!/(2πZ)^{K+1} W2(K+1)` on `(0, 1]`, `mnS_swap`), hence
**`perword0_bge2`**: `∫ = c_{b+1} [(1/2) Π̃₀(K; L, α; n) - κ⁰_K ∫ Z^n H_L(α)]`.

Wave C6-L75 (`Tower/C6/DFay.lean`, written by `tools/gen_dfay.py`), step 13, part 1: Fay's identity of weight 2 (`fayPt_0_0`,
`fayL_0_0`) in the H-frame, **`dfay_0`**: `H̃₁(x₁)H̃₁(x₂) - H̃₁(x₁₂)H̃₁(x₂) - H̃₁(x₁₂)H̃₁(x₁) = 1/4 - 2(qc₀₁(x₁₂) + qc₀₁(x₂) + qc₀₁(x₁))`
(`LamC 1 = i H̃₁`, `LamC 2 = -lE 2`), and its `x₂`-derivatives **`dfay_1` … `dfay_5`** (each from the previous one: both sides agree on
an open interval, `deriv_zero_of_eq`): `H̃₁(x₁)H̃_{j+1}(x₂) - Σ_b c_{j,b} H̃_{j-b+1}(x₁₂)H̃_{b+1}(x₂) - H̃_{j+1}(x₁₂)H̃₁(x₁) = r_j (q_j(x₁₂) + q_j(x₂))`;
for odd `j`, `c_{j,b} = C(j,b)`, `r_j = 2`, `q_j = qs j 1`: the identities `dFAY_{0,3}`, `dFAY_{0,5}` of the matching.  `dfayK_j`: the same
for `κ` (limit `Z → ∞`, `tendsto_Ht`, `tendsto_qc`, `tendsto_qs`), right-hand side `1/4` (`j = 0`), `0` (`j ≥ 1`).

Wave C6-L76 (`Tower/C6/PiDeriv0.lean`; `Tower/C6/DFayInt.lean`, written by `tools/gen_dfay_int.py`), step 13, parts 2-3: `PiT_comm`
(`Π̃(A, x; B, y) = Π̃(B, y; A, x)`), **Lemma D′ at level 1** (`hasDerivAt_PiT0`: `d/dt Π̃₀(i+1; j+1, bt) = 2π b sK(j+1) Π̃₀(i+1; j+2, bt)`
for `n ≥ i + 3`, dominated by `abs_PiF0_le`), and the **integrated `dFAY_{0,j}`** (`intfay_1_2`, `intfay_3_4`, `intfay_5_6`):
`Π̃(1, x₁; j+1, x₂) - Σ_b C(j,b) Π̃(j-b+1, x₁₂; b+1, x₂) - Π̃(j+1, x₁₂; 1, x₁) = ∫₀^∞ Z^{j+1} · 2 (qs_{j,1}(x₁₂) + qs_{j,1}(x₂)) dZ`.

Wave C6-L77 (`Tower/C6/ProductPart.lean`, written by `tools/gen_product.py`), step 13, part 4: **the antiderivative of the product part**.
`Wprod t = Σ_words e ε_k c_L Π̃(K, bt; L, at)` (the product part of `fL2 t` is `Wprod t/(2π)` by Lemma R′), `PsiS = Σ_q d_q Π̃(A, at; B, bt)`
over the 36 derivative columns of the matching, `Ψ̃_H = PsiS/(8π²)` with `Ψ̃_H' = PsiSD/(4π)` (`hasDerivAt_PsiS`, `hasDerivAt_PsiH`), and the
exact matching **`product_match`**: `2 Wprod = PsiSD + 663552 I₃ - 442368 I₅` (`I_j = ∫ Z^{j+1} 2 (qs_{j,1}(3t) + qs_{j,1}(2t))`,
`intfay_j` at `(t, 2t)`, 20 instances of `PiT_comm`), hence **`product_part`**: `Wprod t/(2π) = Ψ̃_H'(t) + (165888/π) I₃(t) - (110592/π) I₅(t)`.

Wave C6-L78 (`Tower/C6/WordSplit.lean`, written by `tools/gen_wordsplit.py`), step 14, part 1: each of the 37 words of `fL2` split by
Lemma R′ into its product part and its single-letter part, `RI2 = (ε_k c_L)/(2π) Π̃(K, bt; L, at) + sw_i t` (`word_1` … `word_37`), hence
`fL2_split` (`fL2 = Wprod/(2π) + Single`) and **Theorem B′ in structural form**, **`thmB_struct`**: `d/dt (f_L - Ψ̃_H) = ρ̃` on `(0, 1/3)`,
`ρ̃ = Single + (165888/π) I₃ - (110592/π) I₅` an explicit combination of single-letter integrals `∫ Z^n H_K(x)`, `κ_K(x)` and `M*` of letters.

Wave C6-L79 (`Tower/C6/FourierMellin.lean`), step 14, part 2: Mellin transforms of the single series.  `∫₀^∞ Z^n e^{-cZ} = n!/c^{n+1}`
(`integral_pow_mul_exp_neg`); **`mellin_gen`**: `∫₀^∞ Z^n Σ_{m,ν} m^a ν^b T(m) e^{-2πmνZ} dZ = n!/(2π)^{n+1} zr(n+1-b) Σ_m T(m)/m^{n+1-a}` for bounded `T`
(`a + 2, b + 2 ≤ n + 1`; termwise by `integral_tsum_of_summable_integral_norm`), hence `mellin_qc`, `mellin_qs` (Fourier series `fC`, `fS`)
and the Fay columns in closed form, `Ifay3_eq`, `Ifay5_eq` (`I_j = (j+1)!/(2π)^{j+2} ζ(j+1) · 2 (S₂(3t) + S₂(2t))`).

Wave C6-L80 (`Tower/C6/LatticeKappa.lean`), step 14, part 3: the lattice sums `latS n x = Σ_{J ∈ ℤ} (J+x)^{-n}` on `(0, 1)`:
`latS 1 = π cot(πx)`, `d/dx latS n = -n latS (n+1)` (termwise), hence **`latS_eq`**: `latS (j+1) = cl (j+1) κ_{j+1}`
(`cl 1 = 2π`, `cl (n+2) = -(2π sK(n+1)/(n+1)) cl (n+1)`).
Wave C6-L81 (`Tower/C6/MstarSigma.lean`), step 14, part 4: **`Mstar_sigma`** — for `IsPP f (C c X^l) (C B)` and `w ≤ -1`,
`M*(f, w) = ∫₀^∞ (f(y) - c y^{-l}) y^{w-1} dy`; **`mellin_hT_pair`** — the Mellin transform of a pair of towers, termwise;
**`Mstar_lE_neg`** — for even `l ≥ 2`, `0 < β < 1`, odd `r ≥ 1`:
`M*(lE l β, -r) = -(-1)^{l/2} (r+l-1)!/(2π)^{r+l} zr(r+l) latS (r+1) β`, so with `latS_eq` the even letters at negative odd
exponents are `κ`-values times zeta values.
Wave C6-L82 (`Tower/C6/MstarOdd0.lean`), step 14, part 5: at `w = 0` the lattice sum `Σ_J ((J+x)^{-1} - (J+1-x)^{-1})`
converges only after pairing.  **`hT_pair_bound`** (mean value theorem in the lattice variable) makes the paired terms absolutely
summable after integration, so **`mellin_hT_diff0`**: `∫₀^∞ Z^n (hT (n+1) x Z - hT (n+1) (1-x) Z) dZ = n!/(2π)^{n+1} zr(n+1) latS 1 x`;
with **`Mstar_sigma0`** this gives **`Mstar_lO_zero`**: for odd `l ≥ 3`,
`M*(lO l β, 0) = -(-1)^{(l-1)/2} (l-1)!/(2π)^l zr(l) π cot(πβ)` (the values needed by the six `k = 2` words).
Wave C6-L83 (`Tower/C6/MstarLevel1.lean`), step 14, part 6: for the level-1 letters the remainders at `0` are, by the
`S`-transformation, `-2 y^{-4} lc₄(0, 1/y)` and `2 y^{-6} lc₆(0, 1/y)`, so **`Mstar_lE_four_zero_neg`**:
`M*(lE 4 0, -r) = -2 (r+3)!/(2π)^{r+4} zr(r+1) zr(r+4)` and **`Mstar_lE_six_zero_neg`**:
`M*(lE 6 0, -r) = 2 (r+5)!/(2π)^{r+6} zr(r+1) zr(r+6)` (`r ≥ 1`; `mellin_lc_zero`).
Wave C6-L84 (`Tower/C6/AxisLipschitz.lean`), step 15, part 1: the Lipschitz formula on the imaginary axis.  With
`aₙ = 2π(n+1)` and `axS m u = Σₙ Re(2 (u - i aₙ)^{-m})`: **`hasSum_axT_one`** (Mittag-Leffler for `cot` at `iu/(2π)`):
`Σₙ 2u/(u² + aₙ²) = 1/(e^u - 1) - 1/u + 1/2`; termwise derivatives of both sides give **`lipschitz_axis`**:
`Σ_{n ≥ 1} n^j e^{-nu} - j!/u^{j+1} = j! axS (j+1) u` (`j ≥ 1`), and `|axS m u| ≤ 2 zr(m)/(2π)^m` (`abs_axS_le`).
Wave C6-L85 (`Tower/C6/AxisMellin.lean`), step 15, part 2: with `G = axS 1` (`G' = -axS 2`, `G'' = 2 axS 3`, ...), the
antiderivatives `-u axS 2 - axS 1` and `-6u axS 4 - 2 axS 3` vanish at `0` and tend to `-1/2`, `0` at `∞`:
**`integral_mul_axS_three`**: `∫₀^∞ u axS 3 u du = -1/4` (this is `ζ(0) = -1/2`), **`integral_mul_axS_five`**:
`∫₀^∞ u axS 5 u du = 0` (`ζ(-2) = 0`); `integrableOn_mul_axS`, `tendsto_axS_succ`, `PhiS_le`.
Wave C6-L86 (`Tower/C6/MstarOddTwo.lean`), step 15, part 3: summing the `n`-series first, the remainder of an odd letter at
`0` is a sum of rows, `lO_k(x, y) - c y^{-k} = -2 (2i)! Σ_m sin(2π(m+1)x) axS k (2π(m+1)y)` (`lO_rem_rows`, `k = 2i+1`); the rows
are integrable against `y dy` and summable in norm, so **`Mstar_lO_three_two`**: `M*(lO 3 x, 2) = fS 2 x/(4π²)` and
**`Mstar_lO_five_two`**: `M*(lO 5 x, 2) = 0` (the `T3` terms of the words; `Mstar_sigmaZ`, `Mstar_lO_two`).
Wave C6-L87 (`Tower/C6/WordClosed.lean`, written by `tools/gen_wordclosed.py`), step 16, part 1: the Bernoulli Fourier series
(`fC_two`, `fS_three`, `fS_five`), the Mellin transforms `∫₀^∞ Z^n H_L` in closed form (`IH_n_L`) and the closed forms of `M*` of the
second letters (`D_*`): in every one of the 37 words the `κ × Mellin` term and the `Bernoulli × M*` term **cancel** (`AD_i`), so the
single-letter part is the correction plus the `T3` term: **`sw_closed_i`**: `sw_i t = Rw_i t`.
Wave C6-L88 (`Tower/C6/RhoClosed.lean`), step 16, part 2: `ζ(6) = π⁶/945` (`zr_six`), `∫ Z H_1 = fS(2, ·)/24` (`IH_1_1`); in
`Single = Σ e_i sw_i` the `fS(2, t)` and `fS(2, 2t)` parts cancel and word 1 cancels the `T3` part of word 2 (**`Single_closed`**), and with
the Fay columns: **`rhoT_closed`**: on `(0, 1/3)`, `ρ̃(t) = (13824/(5π))(3t − 1/2) Mlg2(3t) + (27648/π)(3t − 1) Mlg4(3t)
+ (50688/35) fS(2, 2t)/π² + (42624/35) fS(2, 3t)/π²`, with the log-type Mellin integrals `Mlg2 x = ∫ Z H_2(x)`, `Mlg4 x = ∫ Z³ H_4(x)`.
Wave C6-L89 (`Tower/C6/LogMellin.lean`), step 17: differentiation under the integral (`hasDerivAt_mellinHq`:
`d/dx ∫ Z^n H_{j+1}(x) = sK(j+1) 2π ∫ Z^n H_{j+2}(x)` on `(0, 1)`) turns the conditionally convergent log-type integrals into derivatives of
absolutely convergent ones: **`hasDerivAt_fS_two`**: `d/dx fS(2, x) = 48π Mlg2 x`, `hasDerivAt_fS_two'`: `= 480π Mlg4 x`, hence
**`Mlg4_eq`**: `Mlg4 = Mlg2/10`, and **`rhoT_closed2`**: `ρ̃(t) = (13824/(5π))(6t − 3/2) Mlg2(3t) + (50688/35) fS(2, 2t)/π² + (42624/35) fS(2, 3t)/π²`.
Wave C6-L90 (`Tower/C6/EbarAnti.lean`), step 18: `d/dx fC(3, x) = −2π fS(2, x)` (`hasDerivAt_fC_three`); the antiderivative
`Ē(t) = (96/(5π²))(6t − 3/2) fS(2, 3t) − (6432/(35π³)) fC(3, 3t) − (12672/(35π³)) fC(3, 2t)` of `ρ̃` (**`hasDerivAt_Ebar`**), and
**`thmB_const`**: `f_L − Ψ̃_H − Ē` is constant on `(0, 1/3)` (Theorem B′ integrated).  What remains for the Gram rung: the value of
`Ψ̃_H(1/6)` (C3), the constant (the anchor), and the assembly.
Wave C6-L91 (`Tower/C6/DegFay.lean`, by `tools/gen_degfay.py`), C3 step 1: parity `H̃_{j+1}(1 − x) = (−1)^{j+1} H̃_{j+1}(x)`
(`Ht_one_sub`, through the towers), `qc_one_sub`, `qs_one_sub`; the degenerate Fay identity of weight (1, 1), **`deg0`**:
`H̃₁(a)² + H̃₂(a) = 2 qc₀₁(0) + 4 qc₀₁(a) − 1/4` on `(0, 1)` (the limit `x₂ → 1 − x₁` of `dfay_0`), and its diagonal derivatives `deg1`–`deg4`.
Wave C6-L92 (`Tower/C6/C3Reduce.lean`, by `tools/gen_c3reduce.py`), C3 step 2: parity at `2/3`, `5/6`, `1/2`; **`W4x_eq`**, **`W6x_eq`**:
two instances of `dfay_2`, six of `dfay_4` and `deg4` at `1/3` rewrite the products of `Ψ̃_H(1/6)` at `{1/6, 1/3, 1/2}` without any product
of two odd letters.
Wave C6-L93 (`Tower/C6/C3Letters.lean`, by `tools/gen_c3letters.py`), C3 step 3: the limits `Z → ∞` of `deg0`–`deg4` give
`κ₂, …, κ₆` in terms of `κ₁ = cot(πx)/2` (`kap_solved`) and their values at `1/6, 1/3, 1/2`; **`qc_distribution`**:
`Σ_{j<d} qc_{a,b}(j/d, Z) = d^{a+1} qc_{a,b}(0, dZ)` (`qc_half`, `qc_third`, `qc_sixth`), and `qc_zero_sig`: `qc_{a,0}(0, Z) = Σ σ_a(n) e^{−2πnZ}`.
Wave C6-L94 (`Tower/C6/C3Ring.lean`, by `tools/gen_c3ring.py`), C3 step 4: the even letters `24 H̃₂(y)`, `240 H̃₄(y)` at `0, 1/6, 1/3, 1/2`
as integer combinations of `E₂(q^d)`, `E₄(q^d)` (`LT2y`, `LF4y`); the products of `W4`, `W6` in the ring of `Level6.lean`: **`Q4_eq`**
(`5 Q4` a combination of `E₄(q^d)` and `θE₂(q^d)`) and **`Q6_eq`** (`147 Q6 = 133772083200 f₆₆ +` a combination of `E₆(q^d)` and `θE₄(q^d)`,
`f₆₆ = Ψ^W (T_A + T_B)`), by `linear_combination` over `Ram6`, `Rf1`–`Rf9`, `PsiS_Gamf`, `TAs_e2`, `TBs_e2`.
Wave C6-L95 (`Tower/C6/C3Axis.lean`, by `tools/gen_c3axis.py`), C3 step 5a: evaluation at `q = e^{-2πy}` as the relation `Ev y F a`
(absolute convergence and value), closed under sums, products and constant multiples; **`wE_eq`**: the coefficients of `E₆ - 1` are `-504 σ₅`
(Mathlib's `q`-expansion of `E₆` and the uniqueness of `q`-series), so `vE_eq_S5`; the values of `E_k(q^d)`, `θE₂(q^d)`, `θE₄(q^d)`; and
**`Q4_axis`**, **`Q6_axis`**: the identities of C3Ring as identities of real functions of `y > 0`.
Wave C6-L96 (`Tower/C6/C3Integrand.lean`, by `tools/gen_c3integrand.py`), C3 step 5b: **`qc_one_zero`**: `qc_{k+1,1}(0, y) = Σ n σ_k(n) e^{-2πny}`
(uniqueness of derivatives); the even letters on the axis (`LT2sixth_eq`, …, `LF4zero_eq`); **`psiS_integrand`**: the integrand of `Ψ^S(1/6)`
is `Z⁴ J4(Z) + Z⁶ J6(Z)`, `J4` a combination of `Σσ₃(n)e^{-2πndZ}`, `Σnσ₁(n)e^{-2πndZ}`, `J6` of `Ψ^W(T_A + T_B)`, `Σσ₅(n)e^{-2πndZ}`,
`Σnσ₃(n)e^{-2πndZ}` (`d ∣ 6`), with no constant term (the constants `Σ d κκ` cancel through `kap_solved` and the values of `κ₁`).
Wave C6-L97 (`Tower/C6/C3Mellin.lean`, by `tools/gen_c3mellin.py`), C3 step 6: `Ψ^S(1/6) = ∫₀^∞ PsiSint` (`psiS_sixth_integral`); the
Mellin transforms of the atoms (`mellin_qaS`, `mellin_qaN`: change of variables and `mellin_qc` at `x = 0`; `mellin_f66`: `Λ(f,7)`), and
**`psiH_sixth`** (C3): `Ψ̃_H(1/6) = (27648/(7π²)) Λ(f,7) - (19688/105) ζ(3)/π³ + 48 ζ(5)/π⁵ - (436/7) ζ(7)/π⁷`.
Wave C6-L98 (`Tower/C6/AnchorPsi1.lean`), the anchor, Ψ-side step 1: **`PiT_split`**, **`PiT0_split`**: every term of `Ψ^S` is
`4 Pq + 2 κ_A(x) M_B(y) + 2 κ_B(y) M_A(x)` with `Pq = ∫ Z^n H_A H_B`, `M_K = ∫ Z^n H_K` in closed form (`MK_even`, `MK_odd`), so that at the
soft point `3t = 1 - 3s` all the singular behaviour sits in the explicit `κ M` part.
Wave C6-L99 (`Tower/C6/AnchorPsi2.lean`), Ψ-side step 2: the uniform bound **`abs_Hq_le_rpow`** `|H_{j+1}(x, Z)| ≤ C Z^{-(j+5/4)}` for every
real `x`, a dominating function `C Z^{-1/2} e^{-πZ} + C' Z^n e^{-πZ}`, hence **`integrableOn_Pq_all`** and **`continuous_Pq`**: `Pq` is
continuous on `ℝ × ℝ`, so every `Pq` term of `Ψ^S` at `t = 1/3 - s` tends to its value at `s = 0` (both-soft and level-1 terms included).
Wave C6-L100 (`Tower/C6/AnchorCot.lean`), Ψ-side step 3: the soft letter **`kap_one_soft`** `κ₁(1 - 3s) = -w/(6πs)`, `w = 3πs·cot(3πs)`, and
**`ucot_le`**, **`ucot_ge`**: `1 - u²/3 - u⁴/45 - u⁶/360 ≤ u cot u ≤ 1 - u²/3 - u⁴/45` on `(0, 1]` (Taylor chain to order 7 by monotonicity).
Wave C6-L101 (`Tower/C6/AnchorKap.lean`, generator `tools/gen_anchorkap.py`), Ψ-side step 4: **`kapK_soft`** (`K = 1..5`):
`κ_K(1 - 3s) - Λ_K(s) → 0` as `s → 0⁺`, with `Λ₁ = -1/(6πs)`, `Λ₂ = -1/12 - 1/(36π²s²)`, `Λ₃ = 1/(108π³s³)`, `Λ₄ = 1/120 + 1/(216π⁴s⁴)`,
`Λ₅ = -1/(324π⁵s⁵)` (exact identities `kapK_soft_eq` through `w = 3πs·cot(3πs)` and `vS = (w - W₄)/s⁵ → 0`).
Wave C6-L102 (`Tower/C6/AnchorBern.lean`, generator `tools/gen_anchorbern.py`), Ψ-side step 5: the Bernoulli polynomials `B₃..B₇`
(`bernoulliFun_k_poly`) and **`MK_poly_K_n`**: every `M` partner of `Ψ^S` is `ζ(n+1)/π^{K-1}` times an explicit rational polynomial on `[0, 1]`.
Wave C6-L103 (`Tower/C6/AnchorPsiDec.lean`, generator `tools/gen_anchorpsi.py`), Ψ-side step 6: **`psiS_anchor_eq`**:
`Ψ^S(1/3 - s) = 4·APqS s + ARegS s + Σ_K κ_K(1 - 3s)·AQ_K s + ACS s` on `0 < s < 1/3` (the `Pq` part, the interior letters, the soft letters with
polynomial partners, the level-1 part), and `continuous_Pq_comp`.
Wave C6-L104 (`Tower/C6/AnchorPsiLim.lean`, generator `tools/gen_anchorlim.py`), Ψ-side step 7: **`psiS_anchor_lim`**:
`Ψ^S(1/3 - s) - ASing s → 4·APqS 0 + ARegS 0 + ACS 0 + Ag0` as `s → 0⁺`, with the singular part `ASing` (`ζ(7)/π⁵` times `s⁻¹…s⁻⁴`) and the
constant `Ag0` explicit; the limit agrees with `8π²·c₀(Ψ_H)` of the research wave to 4e-23.
Wave C6-L105 (`Tower/C6/AnchorRing.lean`, generator `tools/gen_anchorring.py`), Ψ-side constant step 1: after parity and the Fay
reduction at `1/3`, the even products of the anchor's flat integrand at the thirds are, in the level-6 ring, combinations of `E_k(q), E_k(q³)`
and `θE_{k-2}(q), θE_{k-2}(q³)` with no cusp form (**`QA4_eq`**, **`QA6_eq`**).
Wave C6-L106 (`Tower/C6/AnchorFlat.lean`, generator `tools/gen_anchorflat.py`), Ψ-side constant step 2: the Fay lemmas at `1/3`
(`fay_third_13`, `fay_third_33`, `fay_third_15`) and **`aflat_integrand`**: the flat integrand of the anchor is `Z⁴ JA4 + Z⁶ JA6` with `JA4`, `JA6`
combinations of `Σσ₃, Σnσ₁` resp. `Σσ₅, Σnσ₃` at `q, q³`.
Wave C6-L107 (`Tower/C6/AnchorFlatInt.lean`, generator `tools/gen_anchorflatint.py`), Ψ-side constant step 3: `Hq_one`, **`aflat_value`**
(`∫ AFlat` in closed form) and **`apqs_zero_eq`**: `4·APqS 0 = ∫ AFlat - Σ 2c(κ̂M + κ̂M)`.
Wave C6-L108 (`Tower/C6/AnchorPsiC0.lean`, generator `tools/gen_anchorc0.py`), the Ψ side of the anchor closed: **`psiH_anchor_lim`**:
`Ψ_H(1/3 - s) - ASing(s)/(8π²) → (2816/21) ζ(3)/π³ - 48 ζ(5)/π⁵ - (37072/45) ζ(7)/π⁷` as `s → 0⁺` (`psiS_anchor_c0`).
Wave C6-L109 (`Tower/C6/RegShuffle.lean`), the fL side, step 1: shuffles of regularised words (`CTzero_mul_of_hasPP`, `rp_shuffle`,
`RI2_shuffle`, `RI2_self`, `RI3_shuffle`, `RI3_shuffle3`): `RI₁ f · RI₂(g, h) = RI₃(f, g, h) + RI₃(g, f, h) + RI₃(g, h, f)`.
Wave C6-L110 (`Tower/C6/RegT1three.lean`), the fL side, step 2: **`RI3_eq_T1`**: for a first letter with expansions `cf y^{-k}`, `bf`,
`RI₃(f, g, h) = ∫₀^∞ (f - cf y^{-k})(G - (cg ch/2) y²) + (cg ch/2) M*(f, 3) + cf M*(G, 1 - k)`, `G = rp(g · rp h)`.
Wave C6-L111 (`Tower/C6/SoftDual.lean`), step 3: the soft letters in the `S`-dual frame, `hT k x Z = x^{k-1} S(xZ) + hTp k x Z`
(`hT_split`, `S(v) = 1/(e^{2πv} - 1)`), `lO_soft`, `lE_soft`, uniform bounds and `ε → 0⁺` limits of the hard rests.
Wave C6-L112 (`Tower/C6/RIoneLetter.lean`), step 4: **`RI1_lO`**: `RI₁(lO k x) = (1/2 - x) B_{k-1}/(k-1)` for odd `k ≥ 3`, `0 < x < 1`
(`rp (lO k x) = ∫_{1/2}^x lE (k-1) ξ dξ - (x - 1/2) B_{k-1}/(k-1)` by the heat equation, `rp_lO_eq`).
Wave C6-L113 (`Tower/C6/BoseBasics.lean`), step 5: Bose integrals, `mellin_Sb`: `∫₀^∞ Z^n S(Z) dZ = n!/(2π)^{n+1} ζ(n+1)`, bounds of `S` and of the tails `F̃_a(V) = ∫_V^∞ v^a S(v) dv`.
Wave C6-L114 (`Tower/C6/BoseShuffle.lean`), step 6: Bose tails `F̃_a`: `F̃_a(V) = F̃_a(0) - ∫_0^V v^a S`, `F̃_a' = -V^a S`, right-continuity at 0 and decay at ∞, `V^n F̃_j ≤ F̃_{n+j}`; moments `integral_pow_mul_Fbt`: `∫₀^∞ V^n F̃_j = F̃_{n+1+j}(0)/(n+1)`; the shuffle relation `Jb_shuffle`: `J(a,b) + J(b,a) = M(a+1) M(b+1)` for `J(a,b) = ∫₀^∞ V^a S F̃_b`.
Wave C6-L115 (`Tower/C6/BoseStuffle.lean`), step 7: the Bose product identity `Sb_mul`: `S(u)S(v) = S(u+v)(1 + S(u) + S(v))`; `G_b(u) = ∫₀^∞ v^b S(v+u)`, `H_b(u) = ∫₀^∞ v^b S(v)S(v+u)` with `S(u)M(b+1) = G_b + S G_b + H_b`; two Fubini swaps; `stuffle_raw`: `M(a+1)M(b+1) = ∫ u^a G_b + ∫ u^a S G_b + ∫ u^b S G_a`.
Wave C6-L116 (`Tower/C6/BoseWeight7.lean`), step 8: `G_b(u) = Σ_j C(b,j)(-u)^{b-j} F̃_j(u)`; the weight-7 stuffle relations `stuffle_23`, `stuffle_14`; with the shuffle relations the depth-2 weight-7 Bose values `Jb_two_three`: `J(2,3) = 3M3M4 - M7/20`, `Jb_three_two`, `Jb_four_one`, `Jb_one_four`.
Wave C6-L117 (`Tower/C6/Word2Split.lean`), step 9: word 2 `= 73728 RI₃(lE₂@t, lO₃@3t, lO₅@3t)`, part 1: uniform letter bounds `|lO_k(x,y)| ≤ 2hT_k(1,y)`, `|rp(lO_k x)(y)| ≤ hT_k(1,y)/π`, `lO_k(1-3s,y) → 0`; `RI3_eq_T1_zero` and `word2_split`: `RI₃ = ∫(f - c y^{-2}) rp(g rp h) - c M*(g rp h, 0)`.
Wave C6-L118 (`Tower/C6/Word2T1.lean`), step 10: word 2, part 2: the soft-pair primitive `G_x = rp(lO₃(x) rp lO₅(x))` satisfies `|G_x(y)| ≤ hT₃hT₅/(2π²)` uniformly and `G_{1-3s}(y) → 0`; with the uniform bounds of `lE₂(1/3-s)`, dominated convergence gives `tendsto_T1w2`: the `T₁` term of word 2 tends to `0`.
Wave C6-L119 (`Tower/C6/Word2Mstar.lean`), step 11: word 2, part 3: `Mstar_w2`: `M*(lO₃·rp lO₅, 0) = ∫₁^∞ F/y + ∫₁^∞ (F(1/Z) - a₃Z³(a₅Z⁴/4 + c₅))/Z dZ + a₃(-a₅/28 - c₅/3)` (`MsAB` at `w = 0`, `y = 1/Z`); `cz5_eq`: `c₅ = (1/2 - x)B₄/4`; `tendsto_top_w2`: the top part tends to `0`.
Wave C6-L120 (`Tower/C6/Word2Zframe.lean`), step 12: word 2, part 4: the `Z`-frame: `lO₃(1-ε)(1/Z) = a₃Z³ - Z³(ε²S(εZ) + H₃)`, `lO₅(1-ε)(1/Z) = a₅Z⁵ + Z⁵(ε⁴S(εZ) + H₅)`, `rp(lO₅)(1/Z) = c₅ + a₅Z⁴/4 - F̃₃(εZ) - K_Y`; `w2_integrand`: the `Z`-integrand is `-a₃Z²(F̃₃ + K_Y) - Z²(ε²S + H₃)(c₅ + a₅Z⁴/4 - F̃₃ - K_Y)`.
Wave C6-L121 (`Tower/C6/Word2Pieces.lean`), step 13: word 2, part 5: `|K_Y| ≤ C e^{-πZ/4}`, continuity of `K_Y` and `H₃`, `H₃ → 0`; the three hard-rest pieces of the `Z`-integral tend to `0` (`tendsto_P2`, `tendsto_P3b`, `tendsto_P4`).
Wave C6-L122 (`Tower/C6/Word2Explicit.lean`), step 14: word 2, part 6: the Bose pieces after `V = εZ`, `∫₀^∞ g₃ = c₅M₃ + a₅ε⁻⁴M₇/4 - J(2,3)`, and the `∫₀^ε` bounds `O(ε³)`, `O(ε²)`.
Wave C6-L123 (`Tower/C6/Word2Final.lean`), step 15: word 2, part 7: `M*(F,0) - Mexp2(ε) → 0` (top, three hard rests, two `∫₀^ε` terms), the polynomial identity, and **`word2_limit`**: `W(s) - Sing2(s) → c2w = J(2,3)/18 - M₃/2160 + M₇/180`; ×73728 this is `(64/15)ζ3/π³ + 1152ζ7/π⁷`.
Wave C6-L124 (`Tower/C6/UniformPP.lean`), design v4, U1: `IsPPc` (pure-power expansions with explicit constants), the domination bounds of the two halves of `MsAB`, `IsPPc.rp` with constants `(K + K/κ, κ)`, continuity of evaluation and polar parts in the coefficients, and **`tendsto_MsAB`** (dominated convergence for families with uniform constants).
Wave C6-L125 (`Tower/C6/UniformLetters.lean`), design v4, U2: `isPPc_of_bounds`; the tower bound `hT_half_le` uniform in `x ∈ [δ, 1]`; the letters `lE k x`, `lO k x` at `x ∈ [δ, 1 - δ]` are `IsPPc` with constants depending only on `δ` (`isPPc_lE`, `isPPc_lO`); `abs_eval_le`; products with explicit constants (`IsPPc.mul`); `abs_czero_le`.
Wave C6-L126 (`Tower/C6/SingleSoft.lean`), design v4, U3: `polZero_mul` (polar part of a product), `MsAB_sum_shift`, `single_soft_eq` (`M*(XP) - Σ_j p_j M*(X, w - j) = ∫₀^∞ X (P - A_P(1/y)) y^{w-1}`) and **`single_soft_tendsto`**: a soft family against a hard family with uniform constants has `M*(X_s P_s, w) - Σ_j p_j(s) M*(X_s, w - j) → 0`.
Wave C6-L127 (`Tower/C6/SoftMellin.lean`), design v4, U4: `M*` of odd and even letters at every negative exponent through the lattice sums `hzs n x = Σ_J (J+x)^{-n}` (`Mstar_lO_neg'`, `Mstar_lE_neg'`); at the soft point `hzs n ε = ε^{-n} + hzs n (1+ε)` and continuity at `1` give the singular term and the constant of `M*(lO l (1-ε), -r)` and `M*(lE l (1-ε), -r)`; `π cot(πε) - 1/ε → 0`.
Wave C6-L128 (`Tower/C6/HardPair.lean`), design v4, U5a: `intA_add`, `intA_CXpow`, `isPPc_rp_letter` (the regularised primitive of a letter with explicit constants) and `isPPc_G`: for letter-like `g`, `h` with common constants and bounded coefficients, `rp(g · rp h)` is `IsPPc` with constants depending only on those bounds.
Wave C6-L129 (`Tower/C6/HardCont.lean`), design v4, U5b: `MsAB_one_eq_czero` (`MsAB f A B 1 = czero f A B`), `tendsto_czero` (constant terms of families with uniform constants, pointwise convergence and converging coefficients of bounded degree converge), `continuous_lO_x`, `tendsto_eval_intA`/`tendsto_eval_intB`, and `tendsto_rp` (pointwise convergence of regularised primitives).
Wave C6-L130 (`Tower/C6/RIoneEven.lean`): `RI₁` of an even letter does not depend on the point. For even `k ≥ 4` and `x, x₀ ∈ (0,1)`, `Vle = ∫_{x₀}^x lO_{k-1}(ξ, ·) dξ` satisfies `∂_y Vle = lE_k(x) - lE_k(x₀)` (heat equation, `hasDerivAt_Vle`), so `rp lE_k(x) - rp lE_k(x₀) = -Vle` (`rp_lE_sub`), `Vle` has no constant term at `0` (`hasCTzero_Vle`), and `RI1_lE_const`: `RI₁(lE_k(x)) = RI₁(lE_k(x₀))`.
Wave C6-L131 (`Tower/C6/RIoneJump.lean`): the jump of `RI₁(lE₄)` at the cusp. With the σ-forms of `lE₄(1-ε)` and `lE₄(0)` under `y = 1/Z`, `RI1_lE4_jump_formula` writes `RI₁(lE₄(1-ε)) - RI₁(lE₄(0))` as a top integral, a Bernoulli polynomial, a tower integral and the Bose piece `F̃₂(ε)`; dominated convergence gives `tendsto_RI1_jump`, and with L130 `RI1_lE4_jump`: `RI₁(lE₄(x)) - RI₁(lE₄(0)) = -F̃₂(0) = -2ζ(3)/(2π)³` for `x ∈ (0,1)` (`RI1_lE4_eq`).
Wave C6-L132 (`Tower/C6/SoftFirst.lean`), soft-first words: `RI₃(X, g, h) = M*(X · rp(g · rp h), 1)` (`RI3_eq_RI1`, `RI1_eq_Mstar`), the expansion of `g · rp h` at `0` with constant term `RI₂(g, h)` (`isPP_gh`, `RI2_eq_czero_gh`, `AG_eq`), and `soft_first_tendsto`: for a soft family `X_s` and uniform hard letters, `RI₃(X_s, g_s, h_s) - [a_g a_h/((k_h-1)(k_g+k_h-2)) M*(X_s, 3-k_g-k_h) + a_g c_h/(k_g-1) M*(X_s, 2-k_g) + RI₂(g_s,h_s) M*(X_s,1)] → 0`. With the shuffle, every single-soft word of `f_L` reduces to soft-first words.
Wave C6-L133 (`Tower/C6/HardRI2.lean`), continuity of hard two-letter words: uniform IsPPc data of `g · rp h` (`isPPc_gh`, `Agh_eq`, `Bgh_eq`), convergence of the expansion coefficients and of `czero` (`tendsto_coeff_one/two`, `tendsto_czH`), and `tendsto_RI2_pair`: `RI₂(g_s, h_s) → RI₂(g₀, h₀)` for uniformly converging hard letters (also `ev_abs_le_of_tendsto`: a convergent family is eventually bounded).
Wave C6-L134 (`Tower/C6/GroupD3.lean`), the D3 group: the nineteen `(D3, H, H)` words of `f_L` reduce by seven shuffles to soft-first words (`GD3_eq`); with `soft_first_tendsto` and `RI₁(lE₄(x)) = RI₁(lE₄(0)) - M₃` (`czH_lE4`) every word is `a₁ M*(D3, -5) + a₂ M*(D3, -1) + RI₂ M*(D3, 1) + o(1)` (`D3_word_tendsto`), and `tendsto_GD3`: `GD3(1/3 - s) - ED3(s) → -RD3(1/3)/24`, the hard-pair constant at `1/3`.
Wave C6-L135 (`Tower/C6/GroupD4.lean`), the D4 group: `D4f x = lE₄(x) - lE₄(0)` (letter, `D4f_eq`, `isPP_D4f`); the four `(H, D4, H)`, `(H, H, D4)` words reduce by two shuffles to `RI₁(D₄)·(RI₂ - RI₂) - RI₃(D₄, lE₂, lE₄@t) + RI₃(D₄, lE₂, lE₄@2t)` (`GD4_eq`); `soft_first_tendsto` expands both soft-first words (`D4_word_tendsto`) and `tendsto_GD4`: `GD4(1/3 - s) - ED4(s) → 0` with the explicit pole function `ED4` (constant term `-460/9 ζ₇/π⁷`).
Wave C6-L136 (`Tower/C6/GroupD35.lean`), the (D3, D5) group: the three words with the soft pair `(lO₃(3t), lO₅(3t))` and `lE₂(t)` have equal coefficients, so one shuffle makes them a product (`G35_eq`: `G35 = 73728 RI₁(D₃)(RI₁(lE₂) RI₁(D₅) - RI₂(D₅, lE₂))`); `single_soft_tendsto` expands `RI₂(D₅, lE₂)` through `M*(D₅, 0) = C₅ π cot(πε)` (`Mstar_lO_zero`), and `tendsto_G35`: `G35(1/3 - s) - E35(s) → 0` with the explicit `E35` (constant term `-256 ζ₅/π⁵`).
Wave C6-L137 (`Tower/C6/GroupS2.lean`), the S2 group: the four `(S2, lE₄, lE₄)` words are `55296 RI₃(S₂, E4d, E4d)` with `E4d = lE₄(t) - lE₄(2t)` (`GS2_eq`, `RI1_E4d`, `RI2_E4d`, `czH_E4d`); `single_soft_tendsto'` (soft letter with a non-zero pointwise limit) expands `M*((S₂ - B₂/2)·rp(E4d rp E4d), 1)`, the constant part tends to 0 (`tendsto_MsAB`), and `tendsto_GS2`: `GS2(1/3 - s) - ES2(s) → 0` with `ES2 = 55296 a₁(s) M*(lE₂(1-3s), -5)_lead`; c₀ = 80/9 ζ(7)/π⁷.
Wave C6-L138 (`Tower/C6/PairSoft.lean`), the pair-soft theorem (design v5): two soft factors in the `Z`-frame, `X(1/Z) = ρZ^a(α + sε^{a-1}S(εZ) + H_X)` and `R = rp Y` with `R(1/Z) = c_z + βZ^{q+1} + τF̃_q(εZ) + K_R`; **`pair_soft_tendsto`**: `μ(ε)(M*(XR, 1 - r) - Lpair - polZero(Apair, 1 - r)) → 0` with the explicit Laurent part `Lpair` in `F̃_n(0)` and `J(p,q)` (scaling `integral_Ioi_one_scale`, crude cut-offs `S(V) ≤ 1/(2πV)`, `eps_Sb_le`).
Wave C6-L139 — the soft primitive in the z-frame: `integral_Sb_scale_gen`, `rp_soft_inv`, `abs_tail_le`, `tendsto_tail`, `pm_tendsto` (pair-soft limit with `R = rp Y`) (`Tower/C6/SoftZ.lean`).
Wave C6-L140 — soft letter data: z-frame forms and bounds of the letters D3, D4, S2 (`Tower/C6/SoftData.lean`).
Wave C6-L141 — composite single-soft: `comp_soft_tendsto` for soft letters multiplied by uniform hard products (`Tower/C6/CompSoft.lean`).
Wave C6-L142 — the triple-soft word: `rp_mul_rp_self`, the depth-three Bose constant `Tb`, and `triple_soft_tendsto` for `M*(X R², 1)` (`Tower/C6/TripleSoft.lean`).
Wave C6-L143 — the six pair Mellins at the soft point: `czD3`, `czD4`, `top_soft_tendsto` and the instances of `pm_tendsto` (`Tower/C6/PMInst.lean`).
Wave C6-L144 — `RI₁(lE₄(x)) = 0` on (0,1) and `RI₁(lE₄(0)) = F̃₂(0)` by the distribution relation at `1/2` (`Tower/C6/RIoneZero.lean`).
Wave C6-L145 — the pair groups DD and SD at the cusp: `tendsto_GDD`, `tendsto_GSD` with the leading functions `EDD`, `ESD` (`Tower/C6/PairGroupsA.lean`).
Wave C6-L146 — the triple group at the cusp: the soft triple `tri_S2D4` and `tendsto_GTR` with leading function `ETR` (`Tower/C6/PairGroupsB.lean`).
Wave C6-L147 — the pair groups (D3,D3)+lE₄ and (D3,D4)+lO₃ at the cusp: `tendsto_G33`, `tendsto_G34` with leading functions `E33`, `E34` (`Tower/C6/PairGroupsC.lean`).
Wave C6-L148 — the pair group (D3,S2)+O5s at the cusp: `piece_R2`, `piece_R3`, `tendsto_GDS` with leading function `EDS` (`Tower/C6/PairGroupsD.lean`).
Wave C6-L149 — Bose chains I: the five-term Bose identity and the per-u depth-three relation `perU_rel` (`Tower/C6/BoseChain.lean`).
Wave C6-L150 — Bose chains II: convergence and measurability of the depth-three integrands and the integrated relation `int_rel` (`Tower/C6/BoseConv.lean`).
Wave C6-L151 — Bose chains III: finite linear combinations of Bose integrals (`S2L_ok`, `S3L_ok`) and the weight-7 relations `rel7` (`Tower/C6/BoseLin.lean`).
Wave C6-L152 — Bose chains IV: the regularised depth-three constant as a Bose chain integral, `Tb_bridge` (`Tower/C6/BoseReg.lean`).
Wave C6-L153 — Bose chains V: the depth-three Bose constant `Tb_eq`: T = 2 F̃₂(0) F̃₃(0) − (61/1440) F̃₆(0) (`Tower/C6/BoseT.lean`).
Wave C6-L154 — the global decomposition `fL_decomp`: f_L = FH + ten groups on (0,1/3), and `tendsto_FH` (`Tower/C6/Decomp.lean`, generated by `gen/gen_decomp.py`).
Wave C6-L155 — the Laurent algebra: the leading functions in closed form (`ED3_eq` … `EDS_eq`), `sumE_eq` (the polar parts cancel against ASing) and `tendsto_sumE` (`Tower/C6/Laurent.lean`).
Wave C6-L156 — the degenerate Fay identity at level 1: `fz_G0` … `fz_G3_at0`, `fay_level1_two`, `fay_level1_three`, `dfay_2x` (`Tower/C6/FayZero.lean`).
Wave C6-L157 — RD3 at 1/3 by the degenerate Fay identity: the relations at 1/3, `mellin_Hq5_third`, `PiT14_third`, `PiT0_sub_third` and `RD3_third`: RD3(1/3) = −2304 ζ(5)/π⁵ (`Tower/C6/ThirdOdd.lean`).
Wave C6-L158 — the f_L side of the anchor: `fL_anchor_lim`: f_L(1/3 − s) − ASing(s)/(8π²) → −96 ζ(5)/π⁵ − (34732/45) ζ(7)/π⁷ (`Tower/C6/AnchorFL.lean`).
Wave C6-L159 — the close: `thmB_C` (the constant of Theorem B′ from the two anchors), `Ebar_sixth_sub_third`, `fL_sixth`, **`rungGram`** (the Gram rung, with `lemmaN`) and **`c6_of_R2`**: Conjecture 6 from rung R2 alone (`Tower/C6/Close.lean`).
Wave C6-L160 — **`Tower.C6.c6 : Lf7 = 128 * π ^ 2 / 6075 * detM2`** with no hypotheses (`Tower/C6/C6.lean`): the two halves are joined, `rungR2` (the Casoratian route, waves C6-R1 to C6-R5) and `rungGram` (waves C6-L26 to C6-L159), through `c6_of_R2_Gram`.  Two lemmas of the Gram side are renamed because the names are also declared on the Casoratian side: `summable_one_div_succ_pow` (`FourierMellin.lean`), `nonneg_of_hasDerivAt_nonneg_of_zero` (`AnchorCot.lean`).
Wave C6-L161 — the statement with its convergence explicit (`Tower/C6/C6Statement.lean`): the four integrands of `det M₂` are integrable on `(0, ∞)` (`integrableOn_m11` … `integrableOn_m22`), `∑ |a(n)/n⁷|` converges (`summable_abs_Lf7`), `R₈,₂ > 0` (`R82_pos`), hence `detM2_pos` and `Lf7_pos`; **`c6_full`**: all of this together with `c6`.
* Wave C6-L3 (rung E66, `Tower/C6/E66.lean`): `c66_eq_conv : a66(n) = Σ_{i+j=n} psiW(i) pq(j)`, i.e.
  (135) `= f₄,₆ · P/4` with `f₄,₆ = (η(τ)η(2τ)η(3τ)η(6τ))²` and
  `P/4 = -(1/4)E₂(τ) + (1/2)E₂(2τ) - (3/4)E₂(3τ) + (3/2)E₂(6τ)`.  The two weight-two eta quotients
  `T_A = η(2τ)⁷η(3τ)⁷/(η(τ)⁵η(6τ)⁵)`, `T_B = η(τ)⁷η(6τ)⁷/(η(2τ)⁵η(3τ)⁵)` have `T_A T_B = f₄,₆`,
  `T_A² T_B + T_A T_B² = (135)` and `T_A + T_B = P/4`; each is an explicit combination of the `E₂(dτ)`,
  proved by the method of rung E″ (the first-order equation of the eta quotient, Ramanujan's
  identities and the level-six relations; certificates from `tools/gen_e66.py`).
* Wave C6-L4 (`Tower/C6/BoundD7.lean`): `|a66(n)| ≤ 75140000 n^{23/4}` (`c66_abs_le`, from
  `c66_eq_conv`, the `psiW` bound of part 1 and `σ₁(j) ≤ 4n^{5/4}`), hence **`rungD7 : RungD7`** through
  `rungD7_of_bounds`.

| rung | statement | route | infrastructure to reuse |
|---|---|---|---|
| `RungD7` | `Λ(f,7) = (45/(8π⁷)) L(f,7)` | **proved** (`rungD7`, wave C6-L4): termwise Mellin transform and the bound `a66(n) = O(n^{23/4})` | `MellinSeries`, the `psiW` bounds of `PsiW` |
| └ E66 | (135) `= f₄,₆ · P/4` | **proved** (`c66_eq_conv`, wave C6-L3) | `EtaRec`, `Level6` |
| `RungR2` | `R₈,₂ = (128/35) det M₂` | **proved** (`rungR2`, waves C6-R1 to C6-R5) by the Casoratian route: the Mellin recurrence of eight Bessel factors is anti-self-adjoint, its Casoratian for `I₀²K₀⁶`, `K₀⁸` is `2`-periodic up to explicit poles, and the maximum modulus principle gives `twC_eq`; the value at `s = 0` is the rung.  (Cited before: Fresán–Sabbah–Yu's complete quadratic relations at `k = 8`.) | `TwCas8`, `TwMax`, `TwBessel`, `TwMellin`, `TwLadder`, `TwPole` |
| `RungB8` | `R₈,₂ = (216π⁵/7) Λ(f,7)` | the two sub-rungs below (`rungB8_of_QQ_Gram`) | |
| └ QQ (`RungQQ`) | `R₈,₂ = (π⁶/64) Q₀₀ + 9ζ(7)/112` | **proved** (`rungQQ`, wave C6-L25: `rungQQ_of rungQQa rungQQb`); the Bessel side by the real-variable route, the modular side by `zhouA` and `limQQ` | the BP waves (`pairS`) |
| ┊ └ QQa (`RungQQa`) | `X(s) - poleQ(s) → R₈,₂ - 9ζ(7)/112`, `X(s) = ∫ A(x)² x^{-s-1} dx`, `A = AJ[I₀K₀³]` | **proved** (`rungQQa`, waves C6-L17 to C6-L25): the real-variable route of `RungBP` for `(G, G)`, `G = -F'`; `XF_eq_fubini` (C6-L17), `fubini_minF` (C6-L18), `XF_eq_sTS_sub_HS` (C6-L19), `tendsto_TS_sub_P6` (C6-L20), `HM_eq` (C6-L21), `HS_sub_HM_le` (C6-L22), `HM_div_sub_nodes_le` (C6-L23), `ellQ_expansion9` and `nodesL_eq_exp` (C6-L24), `tendsto_main` (C6-L25, the polynomials from `tools/gen_qpoly.py`) | the BP waves (`pairS`, `jS`, `kerS`) |
| ┊ └ `ZhouA` | `A(xm y) = (π³/8) A₀(y)` | **proved** (`zhouA`, wave C6-L7): `A' = x HJ[I₀K₀³]`, `zhouF`, the chain rule | `ZhouG`, `AJ`, `XMod` |
| ┊ └ `LimQQ` | `Y(s) - (256/π⁷) poleQ(s) → ∫ (P A₀² - ct)` | **proved** (`limQQ`; `limQQ_of_C0`, wave C6-L12, and `rungC0`, wave C6-L16): the pole is a Gamma integral, `∫ ct(y) e^{-πs/(6y)} dy = (256/π⁷) poleQ(s)` (`pole_ctQ`, wave C6-L8); `A₀` at the cusp `0`, `A₀ = 8U³ + C₀* - Â₂(U)/6` (`A0_fricke`, wave C6-L9); the bounds at both cusps (`CuspBounds`, wave C6-L10); the dominations (`QQDom`, wave C6-L11, from `RungC0`); then dominated convergence on `(0, 1]` and `(1, ∞)`, as `limBM` | `LimBM`, `BMBounds`, `Eichler2` |
| ┊ ┊ └ `RungC0` | `C₀* = (1/6) ∫₀^∞ u² ĝ(iu) du = 4ζ(3)/π³` | **proved** (`rungC0`, waves C6-L13 to C6-L16): Ramanujan's formula for `ζ(3)` at level six, the Mellin transform of `ĝ` continued to `s = 3`, `-192 (2π)⁻³ 2! ζ(3) ζ(0)` | `CuspA0`, `ZetaSigma`, `LSeriesG`, `MellinG` |
| └ Gram (`RungGram`) | `Q₀₀ = (13824/(7π)) Λ(f,7) - (36/7) ζ(7)/π⁶` | **proved** (`rungGram`, waves C6-L26 to C6-L159): a family of length-3 iterated Eisenstein integrals on the line `(0, t)`, `0 < t < 1/3`: the derivative formula, Fay's identity for the products, the line Rogers–Zudilin formula, the antiderivative, the anchor `t → 1/3`, the decomposition at `t = 1/6`.  In Lean the anchor is exact: soft letters in the frame `Y = 1/Z`, Bose integrals up to the depth-three constant `Tb_eq`, the Laurent algebra `sumE_eq`, and the degenerate Fay identity at level one for the one hard pair (`RD3_third`); no expansion by regions and no table of multiple zeta values is used | built here (waves C6-L26 to C6-L159) |

The Gram rung is most of the work: it needs iterated integrals of Eisenstein series with
characteristics and their derivative in the characteristic, which Mathlib does not have; waves C6-L26 to
C6-L159 build what is needed, on the imaginary axis and in real variables.

### The Gram rung: plan

Everything stays on the imaginary axis `τ = iy`, in real variables.  Letters with characteristic `(0, x)`
("line letters") are the double series
`lc k x y = Σ_{m,n ≥ 1} n^{k-1} cos(2πmx) e^{-2πmny}`, `ls k x y = Σ_{m,n ≥ 1} n^{k-1} sin(2πmx) e^{-2πmny}`,
so that Brunault–Zudilin's `E^(k)_(0,x)(iy)` is `B_k/k - 2 lc k x y` for even `k` and `-2i ls k x y` for odd `k`.
Letters with characteristic `(x, 0)` are the towers `hT k x Y = Σ_{m ≥ 1, J ≥ 0} (J + x)^{k-1} e^{-2πm(J+x)Y}`.
The steps, in order (wave numbers are estimates):

1. **Letters** (C6-L26): `lc`, `ls`, `hT`, their bounds, and the heat equation
   `∂ₓ lc_{k+1} = ∂_y ls_k`, `∂ₓ ls_{k+1} = -∂_y lc_k`.
2. **Lipschitz with a characteristic** (C6-L27): `Σ_{m ∈ ℤ} e(mx)/(z + m)^k` for `0 < x < 1`, `Im z > 0`, `k ≥ 2`,
   by Mathlib's Poisson summation and Fourier inversion of `ξ ↦ ξ^{k-1} e(ξz) 1_{ξ>0}`.
3. **The σ-map** (C6-L28): for `0 < x < 1`, `B_k/k - 2 lc_k(x,y) = (-1)^{k/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) - hT_k(1-x, 1/y))`
   (`k` even) and `-2 ls_k(x,y) = (-1)^{(k-1)/2} y^{-k} (B_k(x)/k - hT_k(x, 1/y) + hT_k(1-x, 1/y))` (`k` odd): for `k ≥ 3` from
   Mathlib's `EisensteinSeries.qExpansion_identity`, step 2 and the Fourier series of the Bernoulli polynomials, through the
   absolutely convergent lattice sum; for `k = 2` from `k = 3` by the heat equation.
4. **The letters at `t = 1/6`** (C6-L29): `P(iy) = 4 - 48 (lc₂(1/6, y) + lc₂(1/2, y))` and
   `g₄(iy) = 96 lc₄(1/6, y) - 96 lc₄(1/3, y) + 32 lc₄(1/2, y) - 32 lc₄(0, y)` (finite Fourier sums on `ℤ/6`).
5. **Regularised iterated integrals** of length `≤ 3` (split at `y = 1`, tangential base points at both ends,
   no logarithms since every weight is `≥ 2`), `M*`, the integral member `f_L(t)` (128 words), and Lemma N:
   `Q₀₀ = (π/2) f_L(1/6)`.
6. **Fay's identity** for the products of letters that the derivative formula needs, proved for the towers
   (where Kronecker's single-sum formula converges) and carried to the line by the σ-map.
7. **Theorem B**: `f_L' = Ψ_line' + ρ_int` on `(0, 1/3)`: the derivative formula (heat equation, integration by parts),
   the linearisations of step 6, the line Rogers–Zudilin formula (Lemma R) for the length-2 values, differentiation
   under `M*` (Lemma D), the antiderivative, and the remainder `ρ_int = (864/(5π))(1 - 4t) log(2 sin 3πt)`.
8. **Theorem A**: the constant term of `f_L - Ψ_line` at `t = 1/3 - s`, by the expansion by regions (Lemma A1) and the
   exact values of the regions (multiple zeta values of weight `≤ 7`, `L(χ₋₃, 2)`, the two hard pairs by Lemma R).
9. **The decomposition at `t = 1/6`**: `Σ_q d_q G G = (128/(7π²)) f₆,₆ + (Eisenstein)` in the quasi-modular forms of
   weight 6 on `Γ₀(6)`, the Eisenstein `L`-values, and the assembly `rungGram`.
