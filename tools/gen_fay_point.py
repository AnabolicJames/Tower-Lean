#!/usr/bin/env python3
"""Writes Tower/C6/FayPoint.lean (step 9, part 1 of the Gram rung): the pointwise form of Fay's identity.

For a pair (i, j), w = i + j + 2, the coefficient identity of Fay's identity for the Kronecker series reads, for all
integers m, n,

    c_(i+1)(m) c_(j+1)(m+n) = g0 [n = 0] c_w(m) + g1 [m = 0] c_w(n) + g2 [m + n = 0] c_w(m)
        + sum_(a=0..i) (-1)^(i-a) C(i,a) c_(a+1)(m) c_(w-1-a)(n) + sum_(b=0..j) (-1)^(j-b) C(j,b) c_(b+1)(m+n) c_(w-1-b)(-n),

g0 = i! j!/(i+j+1)!, g1 = (-1)^i/(i+1), g2 = (-1)^j/(j+1), with c_k = Tower.C6.cF k q.  Off the three lines it is a
polynomial identity in u1 = u(m), u2 = u(m+n), u3 = u(n) modulo the relation u1 u3 = u2 (u1 + u3 - 1) (uq_mul), with
u(-n) = 1 - u(n) (uq_neg); the cofactor is computed here by exact division (sympy) and checked.  On the lines n = 0, m = 0,
m + n = 0 and at the origin it is a polynomial identity in one variable (checked here as well).

usage: python3 tools/gen_fay_point.py  (from the repository root; needs sympy)
"""
from fractions import Fraction
from math import comb, factorial

import sympy as sp

OUT = 'Tower/C6/FayPoint.lean'
PAIRS = [(0, 2), (1, 1), (0, 3), (1, 2), (0, 4), (1, 3), (2, 2)]
KMAX = 6

u, u1, u2, u3 = sp.symbols('u u1 u2 u3')
P = {1: u}
for _k in range(1, KMAX):
    P[_k + 1] = sp.expand((u ** 2 - u) * sp.diff(P[_k], u))
C0 = {1: sp.Rational(1, 2)}
for _k in range(2, KMAX + 1):
    C0[_k] = -sp.bernoulli(_k) / _k
RHO = u1 * u3 - u2 * (u1 + u3 - 1)


def p(k, x):
    return P[k].subs(u, x)


def gammas(i, j):
    return (Fraction(factorial(i) * factorial(j), factorial(i + j + 1)), Fraction((-1) ** i, i + 1),
            Fraction((-1) ** j, j + 1))


def identity(i, j, cm, cn, cmn, cneg, d0, d1, d2):
    """LHS - RHS for the coefficient evaluators cm = c(m), cn = c(n), cmn = c(m+n), cneg = c(-n) and the line flags"""
    w = i + j + 2
    g0, g1, g2 = [sp.Rational(g.numerator, g.denominator) for g in gammas(i, j)]
    e = cm(i + 1) * cmn(j + 1) - d0 * g0 * cm(w) - d1 * g1 * cn(w) - d2 * g2 * cm(w)
    for a in range(i + 1):
        e -= (-1) ** (i - a) * comb(i, a) * cm(a + 1) * cn(w - 1 - a)
    for b in range(j + 1):
        e -= (-1) ** (j - b) * comb(j, b) * cmn(b + 1) * cneg(w - 1 - b)
    return sp.expand(e)


def cofactor(i, j):
    gen = identity(i, j, lambda k: p(k, u1), lambda k: p(k, u3), lambda k: p(k, u2), lambda k: p(k, 1 - u3), 0, 0, 0)
    quo, rem = sp.reduced(gen, [RHO], u2, u1, u3, order='lex')
    cof = sp.expand(quo[0])
    assert rem == 0 and sp.expand(gen - cof * RHO) == 0
    # the four special cases are polynomial identities
    assert identity(i, j, lambda k: p(k, u1), lambda k: C0[k], lambda k: p(k, u1), lambda k: C0[k], 1, 0, 0) == 0
    assert identity(i, j, lambda k: C0[k], lambda k: p(k, u3), lambda k: p(k, u3), lambda k: p(k, 1 - u3), 0, 1, 0) == 0
    assert identity(i, j, lambda k: p(k, u1), lambda k: p(k, 1 - u1), lambda k: C0[k], lambda k: p(k, u1), 0, 0, 1) == 0
    assert identity(i, j, lambda k: C0[k], lambda k: C0[k], lambda k: C0[k], lambda k: C0[k], 1, 1, 1) == 0
    return cof


def lean_num(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator) if f.numerator >= 0 else '(%d)' % f.numerator
    if f.numerator > 0:
        return '(%d / %d)' % (f.numerator, f.denominator)
    return '(-(%d / %d))' % (-f.numerator, f.denominator)


def lean_poly(expr):
    """a polynomial in u1, u2, u3 with integer coefficients as a Lean term in uq q m, uq q (m + n), uq q n"""
    names = ['uq q m', 'uq q (m + n)', 'uq q n']
    poly = sp.Poly(expr, u1, u2, u3)
    out = []
    for (exps, c) in poly.terms():
        c = sp.Rational(c)
        assert c.q == 1
        fac = [str(abs(int(c)))]
        for nm, e in zip(names, exps):
            if e == 1:
                fac.append(nm)
            elif e > 1:
                fac.append('%s ^ %d' % (nm, e))
        out.append(('-' if c < 0 else '+', ' * '.join(fac)))
    s = ''
    for k, (sg, t) in enumerate(out):
        if k == 0:
            s = ('-' if sg == '-' else '') + t
        else:
            s += ' %s %s' % (sg, t)
    return s


HEADER = '''import Mathlib
import Tower.C6.FayCoef

/-!
# The Gram rung, step 9 (part 1): the pointwise form of Fay's identity

Written by `tools/gen_fay_point.py`.  For the pairs `(i, j)` used by the Gram rung (`w = i + j + 2 ∈ {4, 5, 6}`) the
coefficient identity of Fay's identity, for all integers `m`, `n`:

`c_{i+1}(m) c_{j+1}(m+n) = g₀ [n = 0] c_w(m) + g₁ [m = 0] c_w(n) + g₂ [m + n = 0] c_w(m)
   + Σ_a (-1)^{i-a} C(i,a) c_{a+1}(m) c_{w-1-a}(n) + Σ_b (-1)^{j-b} C(j,b) c_{b+1}(m+n) c_{w-1-b}(-n)`,

with `c_k = cF k q`.  Off the lines `n = 0`, `m = 0`, `m + n = 0` it is a polynomial identity in `u(m)`, `u(m+n)`, `u(n)`
modulo `uq_mul` (the cofactor is written out), with `uq_neg`; on the lines and at the origin it is a polynomial identity
in one variable with the constants `c0`.
-/

namespace Tower.C6

open Real

'''

SIMP_P = 'pk_one, pk_two, pk_three, pk_four, pk_five, pk_six'
SIMP_C = 'c0_one, c0_two, c0_three, c0_four, c0_five, c0_six'


def theorem_text(i, j):
    w = i + j + 2
    g0, g1, g2 = gammas(i, j)
    cof = cofactor(i, j)
    suma = ' + '.join('%s * (cF %d q m * cF %d q n)' % (lean_num((-1) ** (i - a) * comb(i, a)), a + 1, w - 1 - a)
                      for a in range(i + 1))
    sumb = ' + '.join('%s * (cF %d q (m + n) * cF %d q (-n))' % (lean_num((-1) ** (j - b) * comb(j, b)), b + 1, w - 1 - b)
                      for b in range(j + 1))
    t = '/-- The pointwise form of `FAY_{%d,%d}` (weight %d). -/\n' % (i, j, w)
    t += 'theorem fayPt_%d_%d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m n : ℤ) :\n' % (i, j)
    t += '    cF %d q m * cF %d q (m + n)\n' % (i + 1, j + 1)
    t += '      = %s * (if n = 0 then cF %d q m else 0) + %s * (if m = 0 then cF %d q n else 0)\n' % (
        lean_num(g0), w, lean_num(g1), w)
    t += '        + %s * (if m + n = 0 then cF %d q m else 0)\n' % (lean_num(g2), w)
    t += '        + (%s)\n' % suma
    t += '        + (%s) := by\n' % sumb
    t += '''  by_cases hm : m = 0
  · by_cases hn : n = 0
    · have hmn : m + n = 0 := by omega
      have hn' : -n = 0 := by omega
      simp only [if_pos hn, if_pos hm, if_pos hmn, cF_eq_c0 hm, cF_eq_c0 hn, cF_eq_c0 hmn, cF_eq_c0 hn',
        SIMPC]
      norm_num
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n ≠ 0 := by omega
      have e : uq q (m + n) = uq q n := by rw [hm, zero_add]
      simp only [if_neg hn, if_pos hm, if_neg hmn, cF_eq_c0 hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn', e,
        uq_neg hq0 hq1 hn, SIMPP,
        SIMPC]
      ring
  · by_cases hn : n = 0
    · have hmn : m + n ≠ 0 := by omega
      have hn' : -n = 0 := by omega
      have e : uq q (m + n) = uq q m := by rw [hn, add_zero]
      simp only [if_pos hn, if_neg hm, if_neg hmn, cF_eq_c0 hn, cF_eq_c0 hn', cF_of_ne hm, cF_of_ne hmn, e,
        SIMPP,
        SIMPC]
      ring
    · by_cases hmn : m + n = 0
      · have hn' : -n ≠ 0 := by omega
        have e1 : -n = m := by omega
        have e2 : uq q (-n) = uq q m := by rw [e1]
        have e3 : uq q n = 1 - uq q m := by
          have h : n = -m := by omega
          rw [h]
          exact uq_neg hq0 hq1 hm
        simp only [if_neg hn, if_neg hm, if_pos hmn, cF_eq_c0 hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hn', e2, e3,
          SIMPP,
          SIMPC]
        ring
      · have hn' : -n ≠ 0 := by omega
        have hrel := uq_mul hq0 hq1 hm hn hmn
        simp only [if_neg hn, if_neg hm, if_neg hmn, cF_of_ne hm, cF_of_ne hn, cF_of_ne hmn, cF_of_ne hn',
          uq_neg hq0 hq1 hn, SIMPP]
        linear_combination (COF) * hrel
'''.replace('SIMPP', SIMP_P).replace('SIMPC', SIMP_C).replace('COF', lean_poly(cof))
    return t


def main():
    out = HEADER
    out += '\n'.join(theorem_text(i, j) for (i, j) in PAIRS)
    out += '\nend Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes; pairs %s' % (OUT, out.count('\n'), len(out.encode()), PAIRS))


if __name__ == '__main__':
    main()
