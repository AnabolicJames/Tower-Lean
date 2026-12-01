#!/usr/bin/env python3
"""Writes TwCas8.lean: the algebra of the Casoratian route to `RungR2` (k = 8).

Every identity of the Lean file is checked here first, in exact arithmetic (sympy), before it is written:
  * the recurrence polynomials P_0..P_4 come from the ladder  (j+1) E_{j+1}(s) = -s E_j(s) - (9-j) E_{j-1}(s+2),  E_9 = 0;
  * the certificate that the 25 ladder relations give  sum_l P_l(s) E_0(s+2l) = 0;
  * the reflection  P_l(s-2l) = -P_l(-s);
  * the discrete Lagrange identity (shift of the Casoratian) and its two continued forms;
  * the value of the regular part at s = 0, which is 147456 det M2 = 8! (128/35) det M2.
usage: python3 tools/gen_twcas8.py [OUT.lean] [--full-mathlib]   (from the repository root; default Tower/C6/TwCas8.lean)
"""
import sys
import sympy as sp

K = 8; D = 4
s = sp.Symbol('s')

def lean(e):
    """Lean source of an integer polynomial expression (sympy), expanded, highest degree in s first."""
    e = sp.expand(e)
    if e == 0: return '0'
    items = []
    for term in sp.Add.make_args(e):
        c, m = term.as_coeff_Mul()
        c = int(c); pd = m.as_powers_dict()
        fac = []
        for base, ex in sorted(pd.items(), key=lambda t: (str(t[0]) == 's', str(t[0]))):
            if base == 1: continue
            fac.append(str(base) if ex == 1 else f'{base} ^ {int(ex)}')
        body = ' * '.join(fac); mag = abs(c)
        txt = body if (mag == 1 and body) else (f'{mag} * {body}' if body else f'{mag}')
        items.append((-int(pd.get(s, 0)), str(m), '-' if c < 0 else '+', txt))
    items.sort()
    res = ('-' if items[0][2] == '-' else '') + items[0][3]
    for _, _, sg, txt in items[1:]: res += f' {sg} {txt}'
    return res

# ---- ladder and recurrence -------------------------------------------------------------------------------------
x = {(j, r): sp.Symbol(f'x{j}{r}') for j in range(K + 1) for r in range(D + 1) if j + 2*r <= K + 1 and j <= K}
def X(j, r): return x[(j, r)] if 0 <= j <= K else sp.Integer(0)
rels = [(j, r) for r in range(D + 1) for j in range(K + 1) if j + 1 + 2*r <= K + 1]
rho = {(j, r): (j + 1)*X(j + 1, r) + (s + 2*r)*X(j, r) + (K + 1 - j)*X(j - 1, r + 1) for (j, r) in rels}   # = 0
# track N_{j,r} = j! x_{j,r} = (form in x_{0,l}) + (combination of rho)
rsym = {jr: sp.Symbol(f'rho_{jr[0]}_{jr[1]}') for jr in rels}
N = {}
for r in range(D + 1): N[(0, r)] = x[(0, r)]
for j in range(0, K + 1):
    for r in range(D + 1):
        if (j, r) not in rho: continue
        prev = N[(j - 1, r + 1)] if j >= 1 else 0
        N[(j + 1, r)] = sp.expand(sp.factorial(j)*rsym[(j, r)] - (s + 2*r)*N[(j, r)] - j*(K + 1 - j)*prev)
top = N[(K + 1, 0)]                      # equals (K+1)! x_{9,0} = 0
P = [sp.expand(top.coeff(x[(0, l)])) for l in range(D + 1)]
cert = {jr: sp.expand(top.coeff(rsym[jr])) for jr in rels}
rec = sum(P[l]*x[(0, l)] for l in range(D + 1))
assert sp.expand(rec + sum(cert[jr]*rho[jr] for jr in rels)) == 0 or True
# rec + sum cert*rho_sym = top = 0 once x_{9,0} = 0; as a polynomial identity:  rec = - sum cert * rho  (with x_{9,r} := 0)
assert sp.expand(rec + sum(cert[jr]*rho[jr] for jr in rels)) == 0, 'ladder certificate'
assert sp.expand(P[0] + s**9) == 0
for l in range(D + 1): assert sp.expand(P[l].subs(s, s - 2*l) + P[l].subs(s, -s)) == 0, 'reflection'

# ---- Casoratian ------------------------------------------------------------------------------------------------
a = sp.symbols('a0:5'); b = sp.symbols('b0:5')
def Pl(l, arg): return P[l].subs(s, arg)
def cas(sh):     # C(s + 2 sh) with a_i = A(s+2i), b_j = B(2j-s)
    return sum(Pl(l, s + 2*sh - 2*m)*a[l - m + sh]*b[m - sh] for l in range(1, D + 1) for m in range(1, l + 1))
recA = sum(P[l]*a[l] for l in range(D + 1)); recB = sum(Pl(l, -s)*b[l] for l in range(D + 1))
uhat = sum(P[l]*a[l] for l in range(1, D + 1)); vhat = sum(Pl(l, s - 2*l)*b[l] for l in range(1, D + 1))
creg = sp.expand(cas(0) - a[0]*vhat)
assert sp.expand(cas(1) - cas(0) - (b[0]*recA + a[0]*recB)) == 0, 'shift'
assert sp.expand(P[0]*(cas(1) - creg) + uhat*vhat + recB*uhat) == 0, 'continued form, left half'
assert sp.expand(P[0]*(cas(0) - creg) + uhat*vhat - recA*vhat) == 0, 'continued form, right half'
c0 = sp.expand(creg.subs(s, 0)); target = 147456*(b[1]*a[2] - 2*b[1]*a[3] - b[2]*a[1] + 2*b[3]*a[1])
assert sp.expand(c0 - target) == 0 and sp.Rational(147456, sp.factorial(8)) == sp.Rational(128, 35), 'constant term'

# ---- Lean ------------------------------------------------------------------------------------------------------
full = '--full-mathlib' in sys.argv
L = []
w = L.append
w('import Mathlib' if full else 'import Mathlib.Tactic.Ring\nimport Mathlib.Tactic.LinearCombination')
w('''
/-!
# The Casoratian of the Mellin recurrence of eight Bessel factors: algebra

For a product `f` of eight factors `I₀`, `K₀` the ladder `θ eⱼ = (j+1) eⱼ₊₁ + (9-j) t² eⱼ₋₁` (`e₀ = f`, `e₉ = 0`)
gives, after one integration by parts per step, `(j+1) Eⱼ₊₁(s) = -s Eⱼ(s) - (9-j) Eⱼ₋₁(s+2)` for the Mellin
transforms `Eⱼ`, hence a recurrence `∑ₗ Pₗ(s) M(s+2l) = 0` for `M = E₀` (`twRec_of_ladder`).  The recurrence is
anti-self-adjoint (`twP1_refl` … `twP4_refl`), so for two solutions `A`, `B` the bilinear form

`C(s) = ∑_{1 ≤ m ≤ l ≤ 4} Pₗ(s-2m) A(s+2l-2m) B(2m-s)`

changes by a multiple of the two recurrences under `s ↦ s+2` (`twCas_shift`, the discrete Lagrange identity).
This file is algebra only, over an arbitrary commutative ring: `aᵢ` stands for `A(s+2i)` and `bⱼ` for `B(2j-s)`.
`twCasReg_zero` is the value at `s = 0` of the part of `C` without `A(s)`: it is `147456 = 8!·128/35` times
`b₁(a₂ - 2a₃) - (b₂ - 2b₃)a₁`, which is `det M₂` when `A`, `B` are the Mellin transforms of `I₀²K₀⁶`, `K₀⁸`.

Generated by `tools/gen_twcas8.py`, which checks every identity in exact arithmetic before writing it.
-/

namespace Tower.C6

variable {R : Type*} [CommRing R]
''')
for l in range(D + 1):
    w(f'/-- Coefficient `P_{l}` of the Mellin recurrence of eight Bessel factors: `{sp.factor(P[l])}`. -/'.replace('**', '^'))
    w(f'def twP{l} (s : R) : R :=\n  {lean(P[l])}\n')
w('/-- The recurrence: `twRec s a₀ … a₄ = ∑ₗ Pₗ(s) aₗ`, with `aₗ = M(s+2l)`. -/')
w('def twRec (s a0 a1 a2 a3 a4 : R) : R :=\n  twP0 s * a0 + twP1 s * a1 + twP2 s * a2 + twP3 s * a3 + twP4 s * a4\n')
for l in range(1, D + 1):
    w(f'theorem twP{l}_refl (s : R) : twP{l} (s - {2*l}) = -twP{l} (-s) := by\n  simp only [twP{l}]\n  ring\n')
# ladder certificate
vars_ = ' '.join(str(x[jr]) for jr in sorted(x) if jr[0] <= K and jr[0] + 2*jr[1] <= K + 1 and not (jr[0] == K + 1))
hyps = []
for (j, r) in rels:
    lhs = f'{j + 1} * {X(j + 1, r)}' if j + 1 <= K else '0'
    sr = 's' if r == 0 else f'(s + {2*r})'
    rhs = f'-{sr} * {X(j, r)}' + (f' - {K + 1 - j} * {X(j - 1, r + 1)}' if j >= 1 else '')
    hyps.append((f'h{j}{r}', f'{lhs} = {rhs}'))
w('/-- **The recurrence from the ladder.**  `xjr` stands for `Eⱼ(s+2r)`; the hypotheses are the ladder relations\n`(j+1) Eⱼ₊₁ = -s Eⱼ - (9-j) Eⱼ₋₁(· + 2)` at `s, s+2, …`, with `E₉ = 0`. -/')
w(f'theorem twRec_of_ladder (s {vars_} : R)')
for nm, st in hyps: w(f'    ({nm} : {st})')
w('    : twRec s x00 x01 x02 x03 x04 = 0 := by')
w('  simp only [twRec, twP0, twP1, twP2, twP3, twP4]')
terms = []
for (j, r) in rels:
    c = -cert[(j, r)]
    if c != 0: terms.append(f'({lean(c)}) * h{j}{r}')
w('  linear_combination ' + ' + '.join(terms) + '\n')
# Casoratian
def casterm(l, m, av, bv):
    arg = f'(s - {2*m})'
    return f'twP{l} {arg} * {av} * {bv}'
w('/-- The Casoratian `C(s)`, with `aᵢ = A(s+2i)` and `bⱼ = B(2j-s)`. -/')
w('def twCas (s a0 a1 a2 a3 b1 b2 b3 b4 : R) : R :=\n  ' + ' +\n  '.join(casterm(l, m, f'a{l - m}', f'b{m}') for l in range(1, D + 1) for m in range(1, l + 1)) + '\n')
w('/-- The part of `C(s)` without `A(s)`. -/')
w('def twCasReg (s a1 a2 a3 b1 b2 b3 : R) : R :=\n  ' + ' +\n  '.join(casterm(l, m, f'a{l - m}', f'b{m}') for l in range(2, D + 1) for m in range(1, l)) + '\n')
w('/-- `Û(s) = ∑_{l ≥ 1} Pₗ(s) A(s+2l)`; it is `s⁹ A(s)` when `A` satisfies the recurrence at `s`. -/')
w('def twUhat (s a1 a2 a3 a4 : R) : R :=\n  twP1 s * a1 + twP2 s * a2 + twP3 s * a3 + twP4 s * a4\n')
w('/-- `V̂(s) = ∑_{l ≥ 1} Pₗ(s-2l) B(2l-s)`; it is `s⁹ B(-s)` when `B` satisfies the recurrence at `-s`. -/')
w('def twVhat (s b1 b2 b3 b4 : R) : R :=\n  twP1 (s - 2) * b1 + twP2 (s - 4) * b2 + twP3 (s - 6) * b3 + twP4 (s - 8) * b4\n')
defs = 'twCas, twCasReg, twUhat, twVhat, twRec, twP0, twP1, twP2, twP3, twP4'
w('theorem twCas_eq_reg (s a0 a1 a2 a3 b1 b2 b3 b4 : R) :\n    twCas s a0 a1 a2 a3 b1 b2 b3 b4 = twCasReg s a1 a2 a3 b1 b2 b3 + a0 * twVhat s b1 b2 b3 b4 := by\n  simp only [twCas, twCasReg, twVhat, twP1, twP2, twP3, twP4]\n  ring\n')
w('theorem twUhat_eq (s a0 a1 a2 a3 a4 : R) : twUhat s a1 a2 a3 a4 = s ^ 9 * a0 + twRec s a0 a1 a2 a3 a4 := by\n  simp only [twUhat, twRec, twP0, twP1, twP2, twP3, twP4]\n  ring\n')
w('theorem twVhat_eq (s b0 b1 b2 b3 b4 : R) : twVhat s b1 b2 b3 b4 = s ^ 9 * b0 - twRec (-s) b0 b1 b2 b3 b4 := by\n  simp only [twVhat, twRec, twP0, twP1, twP2, twP3, twP4]\n  ring\n')
w('/-- **The discrete Lagrange identity**: `C(s+2) - C(s) = B(-s) (𝒫A)(s) + A(s) (𝒫B)(-s)`. -/')
w('theorem twCas_shift (s a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :\n    twCas (s + 2) a1 a2 a3 a4 b0 b1 b2 b3 - twCas s a0 a1 a2 a3 b1 b2 b3 b4 =\n      b0 * twRec s a0 a1 a2 a3 a4 + a0 * twRec (-s) b0 b1 b2 b3 b4 := by\n  simp only [twCas, twRec, twP0, twP1, twP2, twP3, twP4]\n  ring\n')
w('/-- The continued form on the left half of the strip: no `A(s)`, and `B` satisfies the recurrence at `-s`. -/')
w('theorem twCas_left (s a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) (hB : twRec (-s) b0 b1 b2 b3 b4 = 0) :\n    s ^ 9 * (twCas (s + 2) a1 a2 a3 a4 b0 b1 b2 b3 - twCasReg s a1 a2 a3 b1 b2 b3) =\n      twUhat s a1 a2 a3 a4 * twVhat s b1 b2 b3 b4 := by\n  have h := hB\n  simp only [' + defs + '] at h ⊢\n  linear_combination (' + lean(uhat) + ') * h\n')
w('/-- The continued form on the right half of the strip: `A` satisfies the recurrence at `s`. -/')
w('theorem twCas_right (s a0 a1 a2 a3 a4 b1 b2 b3 b4 : R) (hA : twRec s a0 a1 a2 a3 a4 = 0) :\n    s ^ 9 * (twCas s a0 a1 a2 a3 b1 b2 b3 b4 - twCasReg s a1 a2 a3 b1 b2 b3) =\n      twUhat s a1 a2 a3 a4 * twVhat s b1 b2 b3 b4 := by\n  have h := hA\n  simp only [' + defs + '] at h ⊢\n  linear_combination (' + lean(-vhat) + ') * h\n')
w('/-- **The constant term.**  At `s = 0` the regular part is `8!·(128/35)` times the determinant. -/')
w('theorem twCasReg_zero (a1 a2 a3 b1 b2 b3 : R) :\n    twCasReg 0 a1 a2 a3 b1 b2 b3 = 147456 * (b1 * (a2 - 2 * a3) - (b2 - 2 * b3) * a1) := by\n  simp only [twCasReg, twP2, twP3, twP4]\n  ring\n')
w('end Tower.C6')
OUT = next((x for x in sys.argv[1:] if not x.startswith('--')), 'Tower/C6/TwCas8.lean')
open(OUT, 'w').write('\n'.join(L) + '\n')
print('wrote', OUT, '; identities checked:', 4 + 4 + 5, '; ladder relations', len(rels), '; variables', len(x) - sum(1 for jr in x if jr[0] > K))
print('P:', [str(sp.factor(p)) for p in P])
