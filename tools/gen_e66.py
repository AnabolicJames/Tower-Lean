#!/usr/bin/env python3
"""Certificates for Tower/C6/E66.lean (rung E66).

The two weight-two eta quotients of level six

    TA = eta(2t)^7 eta(3t)^7 / (eta(t)^5 eta(6t)^5),   TB = eta(t)^7 eta(6t)^7 / (eta(2t)^5 eta(3t)^5)

have logarithmic theta-derivatives sum_d r_d d E2(d t) / 24.  E66.lean proves that the divisor-sum series

    24 TA = -5 x1 + 2 x2 - 3 x3 + 30 x6,        24 TB = -x1 + 10 x2 - 15 x3 + 6 x6       (x_d = E2(q^d))

satisfy the same first-order equations,

    576 theta(TA) = (24 TA) (-5 x1 + 14 x2 + 21 x3 - 30 x6),
    576 theta(TB) = (24 TB) ( 7 x1 - 10 x2 - 15 x3 + 42 x6),

from Ramanujan's identities  h_d : 12 theta(x_d) = d (x_d^2 - u_d)  (u_d = E4(q^d)) and the level-6 relations
Rf1, Rf2, Rf3, Rf4, Rf9 of Tower/RV6/Level6.lean.  After theta(24 T) = sum_d c_d theta(x_d) each identity reads

    goal.lhs - goal.rhs = sum_d m_d (h_d.lhs - h_d.rhs) + sum_i lam_i Rf_i

with rational constants m_d, lam_i.  This script reads Rf1..Rf4, Rf9 from Level6.lean, finds the constants by two
independent exact solves (sympy linsolve; Gaussian elimination over Fraction), checks each identity by expansion, and
prints the `linear_combination` lines used in E66.lean.

Run from the repository root:  python3 tools/gen_e66.py
"""

import re
import sys
from fractions import Fraction

import sympy as sp

x1, x2, x3, x6, u1, u2, u3, u6, v1, v2, v3, v6 = sp.symbols('x1 x2 x3 x6 u1 u2 u3 u6 v1 v2 v3 v6')
t1, t2, t3, t6 = sp.symbols('t1 t2 t3 t6')
XS = {'x1': x1, 'x2': x2, 'x3': x3, 'x6': x6, 'u1': u1, 'u2': u2, 'u3': u3, 'u6': u6,
      'v1': v1, 'v2': v2, 'v3': v3, 'v6': v6}


def read_relations(path='Tower/RV6/Level6.lean'):
    """Parse `noncomputable def RfK (...) : PowerSeries ℝ := <expr>` bodies into sympy expressions."""
    src = open(path, encoding='utf-8').read()
    out = {}
    for k in (1, 2, 3, 4, 9):
        m = re.search(r'noncomputable def Rf%d \([^)]*\) : PowerSeries ℝ :=\n(.*?)\n\n' % k, src, re.S)
        if m is None:
            sys.exit('Rf%d not found' % k)
        body = ' '.join(m.group(1).split())
        out[k] = sp.sympify(body, locals=XS)
    return out


def solve_sympy(target, rels):
    lam = sp.symbols('l1 l2 l3 l4 l9')
    expr = sp.expand(target - sum(l * rels[k] for l, k in zip(lam, (1, 2, 3, 4, 9))))
    poly = sp.Poly(expr, x1, x2, x3, x6, u1, u2, u3, u6)
    sol = sp.linsolve(poly.coeffs(), list(lam))
    sol = list(sol)
    if len(sol) != 1:
        sys.exit('no unique solution (sympy)')
    return dict(zip((1, 2, 3, 4, 9), sol[0]))


def solve_fraction(target, rels):
    """Independent solve: Gaussian elimination over Fraction on the monomial coefficient table."""
    keys = (1, 2, 3, 4, 9)
    gens = (x1, x2, x3, x6, u1, u2, u3, u6)
    monos = set()
    tabs = {}
    for k in keys:
        d = sp.Poly(sp.expand(rels[k]), *gens).as_dict()
        tabs[k] = {m: Fraction(int(sp.numer(c)), int(sp.denom(c))) for m, c in d.items()}
        monos |= set(d)
    dt = sp.Poly(sp.expand(target), *gens).as_dict()
    tt = {m: Fraction(int(sp.numer(c)), int(sp.denom(c))) for m, c in dt.items()}
    monos |= set(dt)
    monos = sorted(monos)
    rows = [[tabs[k].get(m, Fraction(0)) for k in keys] + [tt.get(m, Fraction(0))] for m in monos]
    ncol = len(keys)
    r = 0
    piv = []
    for c in range(ncol):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        inv = 1 / rows[r][c]
        rows[r] = [v * inv for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    for i in range(r, len(rows)):
        if rows[i][-1] != 0:
            sys.exit('inconsistent system (Fraction)')
    if len(piv) != ncol:
        sys.exit('underdetermined (Fraction)')
    return {keys[c]: rows[i][-1] for i, c in enumerate(piv)}


def lean_num(q):
    q = sp.Rational(q)
    if q.q == 1:
        return '(%d)' % q.p
    return '(%d / %d)' % (q.p, q.q)


def certificate(name, c, other, rels):
    """goal: 24 * (sum_d c_d t_d) = (sum_d c_d x_d) * other."""
    xs = (x1, x2, x3, x6)
    ts = (t1, t2, t3, t6)
    ds = (1, 2, 3, 6)
    lhs = 24 * sum(ci * ti for ci, ti in zip(c, ts))
    rhs = sp.expand(sum(ci * xi for ci, xi in zip(c, xs)) * other)
    m = [2 * ci for ci in c]                       # 24 c_d t_d = m_d * 12 t_d
    hs = [12 * ti - d * (xi ** 2 - ui) for ti, d, xi, ui in zip(ts, ds, xs, (u1, u2, u3, u6))]
    rest = sp.expand(lhs - rhs - sum(mi * hi for mi, hi in zip(m, hs)))
    assert not rest.has(t1, t2, t3, t6)
    lam_a = solve_sympy(rest, rels)
    lam_b = solve_fraction(rest, rels)
    agree = all(sp.Rational(lam_a[k]) == sp.Rational(lam_b[k].numerator, lam_b[k].denominator) for k in lam_a)
    check = sp.expand(lhs - rhs - sum(mi * hi for mi, hi in zip(m, hs))
                      - sum(lam_a[k] * rels[k] for k in (1, 2, 3, 4, 9)))
    print('%s: m = %s' % (name, m))
    print('%s: lam (sympy)    = %s' % (name, {k: str(v) for k, v in lam_a.items()}))
    print('%s: lam (Fraction) = %s' % (name, {k: str(v) for k, v in lam_b.items()}))
    print('%s: two solves agree: %s;  identity expands to zero: %s' % (name, agree, check == 0))
    # PowerSeries ℝ has no division, so the goal is scaled by the lcm L of the denominators and every
    # multiplier becomes an integer: L * goal.lhs = L * goal.rhs.
    allq = [sp.Rational(v) for v in m] + [sp.Rational(lam_a[k]) for k in (1, 2, 3, 4, 9)]
    L = sp.ilcm(*[q.q for q in allq]) if allq else 1
    print('%s: scale L = %d' % (name, L))
    terms = ['%s * h%d' % (lean_num(L * mi), i + 1) for i, mi in enumerate(m)]
    terms += ['%s * r%d' % (lean_num(L * sp.Rational(lam_a[k])), k) for k in (1, 2, 3, 4, 9)]
    print('%s: linear_combination %s' % (name, ' + '.join(terms)))
    return agree and check == 0


def main():
    rels = read_relations()
    for k in (1, 2, 3, 4, 9):
        print('Rf%d =' % k, rels[k])
    ok_a = certificate('TA', (-5, 2, -3, 30), -5 * x1 + 14 * x2 + 21 * x3 - 30 * x6, rels)
    ok_b = certificate('TB', (-1, 10, -15, 6), 7 * x1 - 10 * x2 - 15 * x3 + 42 * x6, rels)
    print('ALL OK' if ok_a and ok_b else 'FAILED')
    return 0 if ok_a and ok_b else 1


if __name__ == '__main__':
    sys.exit(main())
