"""Generator of Tower/C6/C3Ring.lean (wave C6-L94): the product parts of Psi~_H(1/6) in the ring of Level6.lean.

Letters (scaled): LT2 y = 24 Ht_2(y), LF4 y = 240 Ht_4(y) as integer combinations of e2_d resp. e4_d (d | 6).  PW_n = the products of W_n
(level-1 terms of PsiS and the products of R_nx).  Q_n := D_n PW_n with integer coefficients.  The right sides are found by exact linear
algebra in Q[x1, x2, x3, x6] / (Rf9) after eliminating theta, PsiS, TAs, TBs, e6_d, e4_d by Ram6, PsiS_Gamf, TAs_e2, TBs_e2, Rf5-Rf8, Rf1-Rf4;
the same elimination gives the multipliers of linear_combination.
"""
import os, sys
from fractions import Fraction as Fr
from functools import reduce
from math import lcm
import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))
import gen_product as GP
import gen_c3reduce as GC

OUT = os.path.join(os.path.dirname(__file__), '..', 'Tower', 'C6', 'C3Ring.lean')
DS = (1, 2, 3, 6)
x = {d: sp.Symbol('x%d' % d) for d in DS}
u = {d: sp.Symbol('u%d' % d) for d in DS}
v = {d: sp.Symbol('v%d' % d) for d in DS}
tx = {d: sp.Symbol('tx%d' % d) for d in DS}
tu = {d: sp.Symbol('tu%d' % d) for d in DS}
P, A, B = sp.symbols('P A B')
YN = {Fr(0): 'zero', Fr(1, 6): 'sixth', Fr(1, 3): 'third', Fr(1, 2): 'half'}
# 24 Ht_2(y), 240 Ht_4(y) as combinations of E(q^d)
L2 = {Fr(0): {1: -2}, Fr(1, 2): {1: 2, 2: -8}, Fr(1, 3): {1: 1, 3: -9}, Fr(1, 6): {1: -1, 2: 4, 3: 9, 6: -36}}
L4 = {Fr(0): {1: 2}, Fr(1, 2): {1: -2, 2: 32}, Fr(1, 3): {1: -1, 3: 81}, Fr(1, 6): {1: 1, 2: -16, 3: -81, 6: 1296}}
SCALE = {2: 24, 4: 240}

# the relations (lhs - rhs), as in Lean
RF = {
    1: -17 * x[1] * x[2] + 24 * x[1] * x[3] + 3 * x[1] * x[6] + 7 * x[2] ** 2 - 3 * x[2] * x[3] + 66 * x[2] * x[6] + 27 * x[3] ** 2
       - 243 * x[3] * x[6] + 135 * x[6] ** 2 + u[1],
    2: -3 * x[1] * x[2] + 6 * x[1] * x[3] - 3 * x[1] * x[6] - 7 * x[2] ** 2 + 3 * x[2] * x[3] + 54 * x[2] * x[6] + 18 * x[3] ** 2
       - 117 * x[3] * x[6] + 45 * x[6] ** 2 + 4 * u[2],
    3: -x[1] * x[2] + 2 * x[1] * x[3] - x[1] * x[6] + x[2] ** 2 + x[2] * x[3] - 2 * x[2] * x[6] - 9 * x[3] ** 2 + 21 * x[3] * x[6]
       - 15 * x[6] ** 2 + 3 * u[3],
    4: x[1] * x[2] - 2 * x[1] * x[3] + x[1] * x[6] - x[2] ** 2 - x[2] * x[3] + 2 * x[2] * x[6] - 6 * x[3] ** 2 + 39 * x[3] * x[6]
       - 45 * x[6] ** 2 + 12 * u[6],
    5: -189 * x[1] * x[2] ** 2 + 489 * x[1] * x[2] * x[3] + 156 * x[1] * x[2] * x[6] - 243 * x[1] * x[3] ** 2 - 495 * x[1] * x[3] * x[6]
       + 261 * x[1] * x[6] ** 2 + 98 * x[2] ** 3 - 174 * x[2] ** 2 * x[3] + 600 * x[2] ** 2 * x[6] + 225 * x[2] * x[3] ** 2
       - 2790 * x[2] * x[3] * x[6] + 522 * x[2] * x[6] ** 2 - 432 * x[3] ** 3 + 3375 * x[3] ** 2 * x[6] - 1080 * x[3] * x[6] ** 2
       - 324 * x[6] ** 3 + v[1],
    6: -21 * x[1] * x[2] ** 2 + 69 * x[1] * x[2] * x[3] - 12 * x[1] * x[2] * x[6] - 54 * x[1] * x[3] ** 2 + 9 * x[1] * x[3] * x[6]
       + 9 * x[1] * x[6] ** 2 - 14 * x[2] ** 3 - 6 * x[2] ** 2 * x[3] + 264 * x[2] ** 2 * x[6] + 99 * x[2] * x[3] ** 2
       - 774 * x[2] * x[3] * x[6] + 18 * x[2] * x[6] ** 2 - 54 * x[3] ** 3 + 351 * x[3] ** 2 * x[6] + 432 * x[3] * x[6] ** 2
       - 324 * x[6] ** 3 + 8 * v[2],
    7: -x[1] * x[2] * x[3] + 2 * x[1] * x[2] * x[6] + 2 * x[1] * x[3] ** 2 - 5 * x[1] * x[3] * x[6] + 2 * x[1] * x[6] ** 2
       + x[2] ** 2 * x[3] - 2 * x[2] ** 2 * x[6] + x[2] * x[3] ** 2 - 4 * x[2] * x[3] * x[6] + 4 * x[2] * x[6] ** 2 - 5 * x[3] ** 3
       + 15 * x[3] ** 2 * x[6] - 9 * x[3] * x[6] ** 2 - 2 * x[6] ** 3 + v[3],
    8: -x[1] * x[2] * x[3] + 2 * x[1] * x[2] * x[6] + 2 * x[1] * x[3] ** 2 - 5 * x[1] * x[3] * x[6] + 2 * x[1] * x[6] ** 2
       + x[2] ** 2 * x[3] - 2 * x[2] ** 2 * x[6] + x[2] * x[3] ** 2 - 4 * x[2] * x[3] * x[6] + 4 * x[2] * x[6] ** 2 + 2 * x[3] ** 3
       - 27 * x[3] ** 2 * x[6] + 75 * x[3] * x[6] ** 2 - 58 * x[6] ** 3 + 8 * v[6],
    9: x[1] ** 2 - 8 * x[1] * x[2] + 6 * x[1] * x[3] + 4 * x[2] ** 2 + 24 * x[2] * x[6] + 9 * x[3] ** 2 - 72 * x[3] * x[6]
       + 36 * x[6] ** 2,
}
GAMF = (-25 * x[1] ** 2 + 100 * x[1] * x[2] + 1350 * x[1] * x[3] - 2700 * x[1] * x[6] - 100 * x[2] ** 2 - 2700 * x[2] * x[3]
        + 5400 * x[2] * x[6] - 18225 * x[3] ** 2 + 72900 * x[3] * x[6] - 72900 * x[6] ** 2 - 22 * u[1] - 88 * u[2] + 3402 * u[3]
        + 13608 * u[6])
HYP = {}   # name -> (lhs - rhs)
for d in DS:
    HYP['ht%d' % d] = 12 * tx[d] - d * (x[d] ** 2 - u[d])
    HYP['hu%d' % d] = 3 * tu[d] - d * (x[d] * u[d] - v[d])
for i in range(1, 10):
    HYP['r%d' % i] = RF[i]
HYP['hP'] = 25920 * P - GAMF
HYP['hA'] = 24 * A - (-5 * x[1] + 2 * x[2] - 3 * x[3] + 30 * x[6])
HYP['hB'] = 24 * B - (-x[1] + 10 * x[2] - 15 * x[3] + 6 * x[6])
ELIM = ([('ht%d' % d, tx[d]) for d in DS] + [('hu%d' % d, tu[d]) for d in DS] + [('hP', P), ('hA', A), ('hB', B)]
        + [('r%d' % (4 + i), v[d]) for i, d in enumerate(DS, 1)] + [('r%d' % i, u[d]) for i, d in enumerate(DS, 1)])


def letter(K, y):
    co = L2[y] if K == 2 else L4[y]
    sym = x if K == 2 else u
    return sum(c * sym[d] for d, c in co.items())


def products(n):
    sterms = [(Fr(str(c)), k) for c, k in GP.compute()['Sterms']]
    prods = []
    for c, (A_, a, B_, b, nn) in sterms:
        if nn == n and (a == 0 or b == 0):
            prods.append((c, (A_, Fr(a, 6)), (B_, Fr(b, 6))))
    W, lam, R = GC.reduce(n, sterms)
    for k, c in R.items():
        if k[0] == 'P':
            prods.append((c, (k[1], k[2]), (k[3], k[4])))
    return prods


def eliminate(E):
    """E = sum mu_i hyp_i + remainder in Q[x]; returns (mu, remainder) after division by Rf9"""
    mu = {}
    E = sp.expand(E)
    for name, var in ELIM:
        h = sp.expand(HYP[name])
        ch = sp.Poly(h, var).coeff_monomial(var)   # coefficient of var in the hypothesis (a constant)
        while True:
            pe = sp.Poly(E, var)
            if pe.degree() <= 0:
                break
            deg = pe.degree()
            lc = pe.coeff_monomial(var ** deg)
            m = sp.expand(lc * var ** (deg - 1) / ch)
            mu[name] = sp.expand(mu.get(name, 0) + m)
            E = sp.expand(E - m * h)
    q, r = sp.reduced(E, [HYP['r9']], x[1], x[2], x[3], x[6], order='lex')
    mu['r9'] = sp.expand(mu.get('r9', 0) + q[0])
    return mu, sp.expand(r)


def solve(n):
    prods = products(n)
    D = reduce(lcm, [c.denominator for c, _, _ in prods], 1)
    S = SCALE[prods[0][1][0]] * SCALE[prods[0][2][0]]
    lhs = 0
    terms = []
    for c, a, b in prods:
        cc = c * D
        assert cc.denominator == 1
        if a[0] > b[0]:
            a, b = b, a
        terms.append((int(cc), a, b))
        lhs += int(cc) * letter(*a) * letter(*b)
    # lhs = D * S * PW_n
    unk = {}
    if n == 4:
        basis = [('e4_%d' % d, u[d]) for d in DS] + [('theta e2_%d' % d, tx[d]) for d in DS] + [('1', sp.Integer(1))]
    else:
        basis = [('PsiS * (TAs + TBs)', P * (A + B))] + [('e6_%d' % d, v[d]) for d in DS] + [('theta e4_%d' % d, tu[d]) for d in DS] \
            + [('1', sp.Integer(1))]
    cs = sp.symbols('c0:%d' % len(basis))
    E = lhs - sum(ci * b for ci, (_, b) in zip(cs, basis))
    mu, r = eliminate(E)
    eqs = sp.Poly(r, x[1], x[2], x[3], x[6]).coeffs()
    sol = sp.solve(eqs, cs, dict=True)
    assert len(sol) == 1 and len(sol[0]) == len(cs), sol
    sol = sol[0]
    coef = [sp.Rational(sol[ci]) for ci in cs]
    E2 = lhs - sum(c * b for c, (_, b) in zip(coef, basis))
    mu, r = eliminate(E2)
    assert r == 0
    N = reduce(lcm, [int(sp.Rational(c).q) for c in coef], 1)
    dens = [1]
    for m in mu.values():
        for c in sp.Poly(sp.expand(m * N), *sorted(sp.expand(m * N).free_symbols, key=str) or [x[1]]).coeffs():
            dens.append(int(sp.Rational(c).q))
    N = N * reduce(lcm, dens, 1)
    return D, S, N, terms, basis, coef, mu


def lnum(c):
    c = sp.Rational(c)
    assert c.q == 1
    return '(%d : PowerSeries ℝ)' % int(c.p) if c < 0 else '%d' % int(c.p)


def ltext(K, y):
    return '%s%s' % ('LT2' if K == 2 else 'LF4', YN[y])


def poly_lean(e):
    """a sympy polynomial in the symbols as Lean text over PowerSeries ℝ"""
    e = sp.expand(e)
    if e == 0:
        return '0'
    names = {}
    for d in DS:
        names[x[d]] = 'e2_%d' % d
        names[u[d]] = 'e4_%d' % d
        names[v[d]] = 'e6_%d' % d
        names[tx[d]] = 'theta e2_%d' % d
        names[tu[d]] = 'theta e4_%d' % d
    names[P] = 'Tower.RV6.PsiS'
    names[A] = 'TAs'
    names[B] = 'TBs'
    gens = sorted(e.free_symbols, key=str)
    if not gens:
        return '(%s : PowerSeries ℝ)' % sp.Rational(e)
    pol = sp.Poly(e, *gens)
    out = []
    for mon, c in pol.terms():
        c = sp.Rational(c)
        fs = []
        for g, k in zip(gens, mon):
            fs += ['(%s)' % names[g]] * k
        cs = ('(%d : PowerSeries ℝ)' % c.p) if c.q == 1 else ('((%d : PowerSeries ℝ) / %d)' % (c.p, c.q))
        out.append(' * '.join([cs] + fs))
    return ' + '.join(out)


def letter_defs():
    s = ''
    names = []
    for K, tab in ((2, L2), (4, L4)):
        for y, co in tab.items():
            nm = ltext(K, y)
            body = ' + '.join('(%d : PowerSeries ℝ) * %s_%d' % (c, 'e2' if K == 2 else 'e4', d) for d, c in co.items())
            s += '/-- `%d Ht_%d(%s)` as a power series. -/\nnoncomputable def %s : PowerSeries ℝ := %s\n\n' % (SCALE[K], K, y, nm, body)
            names.append(nm)
    return s, names


def theorem(n, data):
    D, S, N, terms, basis, coef, mu = data
    s = '/-- `%d · %d · PW%d` (the products of `W%d`, scaled to integer coefficients). -/\n' % (D, S, n, n)
    s += 'noncomputable def Q%d : PowerSeries ℝ :=\n  ' % n
    s += '\n    + '.join('(%d : PowerSeries ℝ) * (%s * %s)' % (c, ltext(*a), ltext(*b)) for c, a, b in terms) + '\n\n'
    rhs = ' + '.join('(%d : PowerSeries ℝ) * %s' % (int(c * N), nm.replace('PsiS', 'Tower.RV6.PsiS')) if nm != '1' else '(%d : PowerSeries ℝ)' % int(c * N)
                     for c, (nm, _) in zip(coef, basis) if c != 0)
    s += 'set_option maxHeartbeats 4000000 in\n'
    s += '/-- **The product part of weight %d in the level-6 ring.** -/\n' % n
    s += 'theorem Q%d_eq : (%d : PowerSeries ℝ) * Q%d = %s := by\n' % (n, N, n, rhs)
    s += '  have h := ram6\n'
    for i in range(1, 10):
        s += '  have r%d := Rf%d_eq_zero h\n' % (i, i)
    s += '  simp only [Rf1, Rf2, Rf3, Rf4, Rf5, Rf6, Rf7, Rf8, Rf9] at r1 r2 r3 r4 r5 r6 r7 r8 r9\n'
    s += '  have hP := PsiS_Gamf\n  simp only [Gamf] at hP\n  have hA := TAs_e2\n  have hB := TBs_e2\n'
    s += '  unfold Ram6 at h\n  obtain ⟨ht1, ht2, ht3, ht6, hu1, hu2, hu3, hu6, -, -, -, -⟩ := h\n'
    s += '  unfold Q%d %s\n' % (n, ' '.join(sorted({ltext(*a) for _, a, _ in terms} | {ltext(*b) for _, _, b in terms})))
    parts = []
    for name, m in mu.items():
        m = sp.expand(m * N)
        if m == 0:
            continue
        parts.append('(%s) * %s' % (poly_lean(m), name))
    s += '  linear_combination %s\n\n' % '\n    + '.join(parts)
    return s


HEAD = r'''import Mathlib
import Tower.C6.C3Letters

/-!
# The Gram rung, C3 step 4: the product parts of `Ψ̃_H(1/6)` in the level-6 ring

Written by `tools/gen_c3ring.py`.  The even letters are pure combinations of Eisenstein series: `24 H̃₂(y)` and `240 H̃₄(y)`
(`y = 0, 1/6, 1/3, 1/2`) are `LT2y`, `LF4y`, integer combinations of `E₂(q^d)`, `E₄(q^d)` (`d ∣ 6`).  The products of `W4`, `W6`
(the level-1 terms of `Ψ̃_H` and the products of `R4x`, `R6x`) are `Q4`, `Q6`, and in the ring of `Level6.lean`
(**`Q4_eq`**, **`Q6_eq`**): `Q4` is a combination of `E₄(q^d)` and `θE₂(q^d)`, and `Q6` a multiple of the newform
`f₆₆ = Ψ^W (T_A + T_B)` plus a combination of `E₆(q^d)` and `θE₄(q^d)`.  The proofs are `linear_combination`s over Ramanujan's
identities `Ram6`, the nine relations `Rf1`–`Rf9`, `PsiS_Gamf`, `TAs_e2`, `TBs_e2`, with multipliers from an exact reduction.
-/

namespace Tower.C6

open Tower.RV6

'''


def main():
    out = HEAD
    ld, names = letter_defs()
    out += ld
    for n in (4, 6):
        data = solve(n)
        out += theorem(n, data)
        names += ['Q%d' % n, 'Q%d_eq' % n]
        D, S, N, terms, basis, coef, mu = data
        print('-- n=%d D=%d S=%d N=%d coef=%s' % (n, D, S, N, [(nm, str(c)) for (nm, _), c in zip(basis, coef)]), file=sys.stderr)
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))


if __name__ == '__main__':
    main()
