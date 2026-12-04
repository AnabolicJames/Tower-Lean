"""Writes Tower/C6/AnchorRing.lean (wave C6-L105): the even products of the anchor's flat integrand at the thirds in the level-6 ring.

The flat integrand at t = 1/3 has letters at 1/3, 2/3 and level 1 (soft points read as level 1, odd letters there drop).  Parity moves
2/3 to 1/3; the odd x odd products at 1/3 reduce by dfay_2, dfay_4, deg4 (H1H3 = -qc21 - H2^2/2, H3^2 = 4H2H4 - H6/3 + 2qc41,
H1H5 = -8H2H4 + H6/2 - 4qc41).  The even products W_n left are fitted in Q[x1, x2, x3, x6]/(Rf9) exactly as in gen_c3ring.
"""
import os
import sys
from fractions import Fraction as Fr
from functools import reduce
from math import lcm
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_c3ring as R
import gen_anchorpsi as ga

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Tower', 'C6', 'AnchorRing.lean')
PTF = {1: Fr(1, 3), 2: Fr(2, 3), 3: Fr(0), 0: Fr(0)}


def canon(K, x):
    s = 1
    if x == Fr(2, 3):
        x = Fr(1, 3)
        s = (-1) ** K
    if x == 0 and K % 2 == 1:
        return 0, None
    return s, x


def flat():
    """W[n]: ('P', K1, y1, K2, y2) even products and ('Q', name) single letters, with rational coefficients"""
    pq = ga.decompose()[0]
    W = {4: {}, 6: {}}

    def add(d, k, c):
        d[k] = d.get(k, 0) + c
    for (c, A, B, a, b, n) in pq:
        s1, x1 = canon(A, PTF[a])
        s2, x2 = canon(B, PTF[b])
        if s1 == 0 or s2 == 0:
            continue
        cc = sp.Rational(c) * s1 * s2
        (K1, y1), (K2, y2) = sorted([(A, x1), (B, x2)])
        if K1 % 2 == 1:
            if (K1, K2) == (1, 3):
                add(W[n], ('Q', 'qc21'), -cc)
                add(W[n], ('P', 2, Fr(1, 3), 2, Fr(1, 3)), -cc / 2)
            elif (K1, K2) == (3, 3):
                add(W[n], ('P', 2, Fr(1, 3), 4, Fr(1, 3)), 4 * cc)
                add(W[n], ('Q', 'Ht6'), -cc / 3)
                add(W[n], ('Q', 'qc41'), 2 * cc)
            elif (K1, K2) == (1, 5):
                add(W[n], ('P', 2, Fr(1, 3), 4, Fr(1, 3)), -8 * cc)
                add(W[n], ('Q', 'Ht6'), cc / 2)
                add(W[n], ('Q', 'qc41'), -4 * cc)
            else:
                raise ValueError((K1, K2))
        else:
            add(W[n], ('P', K1, y1, K2, y2), cc)
    return {n: {k: v for k, v in W[n].items() if v != 0} for n in W}


def solve(n, Wn):
    prods = [(Fr(int(sp.Rational(v).p), int(sp.Rational(v).q)), (k[1], k[2]), (k[3], k[4])) for k, v in Wn.items() if k[0] == 'P']
    D = reduce(lcm, [c.denominator for c, _, _ in prods], 1)
    S = R.SCALE[prods[0][1][0]] * R.SCALE[prods[0][2][0]]
    lhs = 0
    terms = []
    for c, a, b in prods:
        cc = c * D
        assert cc.denominator == 1
        terms.append((int(cc), a, b))
        lhs += int(cc) * R.letter(*a) * R.letter(*b)
    x, u, v, tx, tu = R.x, R.u, R.v, R.tx, R.tu
    if n == 4:
        basis = [('e4_%d' % d, u[d]) for d in R.DS] + [('theta e2_%d' % d, tx[d]) for d in R.DS] + [('1', sp.Integer(1))]
    else:
        basis = [('PsiS * (TAs + TBs)', R.P * (R.A + R.B))] + [('e6_%d' % d, v[d]) for d in R.DS] \
            + [('theta e4_%d' % d, tu[d]) for d in R.DS] + [('1', sp.Integer(1))]
    cs = sp.symbols('c0:%d' % len(basis))
    E = lhs - sum(ci * b for ci, (_, b) in zip(cs, basis))
    mu, r = R.eliminate(E)
    sol = sp.solve(sp.Poly(r, x[1], x[2], x[3], x[6]).coeffs(), cs, dict=True)
    assert len(sol) == 1 and len(sol[0]) == len(cs), sol
    coef = [sp.Rational(sol[0][ci]) for ci in cs]
    E2 = lhs - sum(c * b for c, (_, b) in zip(coef, basis))
    mu, r = R.eliminate(E2)
    assert r == 0
    N = reduce(lcm, [int(sp.Rational(c).q) for c in coef], 1)
    dens = [1]
    for m in mu.values():
        mm = sp.expand(m * N)
        for c in sp.Poly(mm, *sorted(mm.free_symbols, key=str) or [x[1]]).coeffs():
            dens.append(int(sp.Rational(c).q))
    N = N * reduce(lcm, dens, 1)
    return D, S, N, terms, basis, coef, mu


def theorem(n, data):
    D, S, N, terms, basis, coef, mu = data
    s = '/-- `%d · %d · W%d` of the anchor (the even products of the flat integrand, scaled to integers). -/\n' % (D, S, n)
    s += 'noncomputable def QA%d : PowerSeries ℝ :=\n  ' % n
    s += '\n    + '.join('(%d : PowerSeries ℝ) * (%s * %s)' % (c, R.ltext(*a), R.ltext(*b)) for c, a, b in terms) + '\n\n'
    rhs = ' + '.join('(%d : PowerSeries ℝ) * %s' % (int(c * N), nm.replace('PsiS', 'Tower.RV6.PsiS')) if nm != '1'
                     else '(%d : PowerSeries ℝ)' % int(c * N) for c, (nm, _) in zip(coef, basis) if c != 0)
    s += 'set_option maxHeartbeats 4000000 in\n'
    s += '/-- **The even products of the anchor, weight %d, in the level-6 ring.** -/\n' % n
    s += 'theorem QA%d_eq : (%d : PowerSeries ℝ) * QA%d = %s := by\n' % (n, N, n, rhs)
    s += '  have h := ram6\n'
    for i in range(1, 10):
        s += '  have r%d := Rf%d_eq_zero h\n' % (i, i)
    s += '  simp only [Rf1, Rf2, Rf3, Rf4, Rf5, Rf6, Rf7, Rf8, Rf9] at r1 r2 r3 r4 r5 r6 r7 r8 r9\n'
    s += '  have hP := PsiS_Gamf\n  simp only [Gamf] at hP\n  have hA := TAs_e2\n  have hB := TBs_e2\n'
    s += '  unfold Ram6 at h\n  obtain ⟨ht1, ht2, ht3, ht6, hu1, hu2, hu3, hu6, -, -, -, -⟩ := h\n'
    s += '  unfold QA%d %s\n' % (n, ' '.join(sorted({R.ltext(*a) for _, a, _ in terms} | {R.ltext(*b) for _, _, b in terms})))
    parts = []
    for name, m in mu.items():
        m = sp.expand(m * N)
        if m == 0:
            continue
        parts.append('(%s) * %s' % (R.poly_lean(m), name))
    s += '  linear_combination %s\n\n' % '\n    + '.join(parts)
    return s


HEAD = r'''import Mathlib
import Tower.C6.C3Ring

/-!
# The anchor, Ψ-side constant step 1: the even products at the thirds in the level-6 ring

Written by `tools/gen_anchorring.py`.  The flat integrand of the anchor (the `Pq` part of `Ψ^S(1/3 - s)` at `s = 0`, completed: soft points
read as level 1) has letters at `1/3`, `2/3` and `0`.  After parity and the Fay reduction of the odd products at `1/3`, the even products
left are `H̃₂(⅓)²`, `H̃₂(0)H̃₂(⅓)` (weight 4) and `H̃₂H̃₄` at `(⅓,⅓), (0,⅓), (⅓,0), (0,0)` (weight 6).  In the ring of `Level6.lean`
(**`QA4_eq`**, **`QA6_eq`**) they are combinations of `E_k(q), E_k(q³)` and `θE_{k-2}(q), θE_{k-2}(q³)` only: no cusp form, level 3.
-/

namespace Tower.C6

open Tower.RV6

'''


def main():
    W = flat()
    out = HEAD
    names = []
    res = {}
    for n in (4, 6):
        data = solve(n, W[n])
        res[n] = data
        out += theorem(n, data)
        names += ['QA%d' % n, 'QA%d_eq' % n]
        D, S, N, terms, basis, coef, mu = data
        print('-- n=%d D=%d S=%d N=%d coef=%s' % (n, D, S, N, [(nm, str(c)) for (nm, _), c in zip(basis, coef)]), file=sys.stderr)
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))
    return W, res


if __name__ == '__main__':
    main()
