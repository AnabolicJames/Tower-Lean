#!/usr/bin/env python3
"""Writes Tower/C6/FayLam.lean (step 9, part 5 of the Gram rung): Fay's identity for the limits LamC.

For a pair (i, j), w = i + j + 2, FAY_(i,j) reads

    L_(i+1)(x1) L_(j+1)(x2) = g0 L_w(x1+x2) + g1 L_w(x2) + g2 L_w(x1)
        + sum_(a=0..i) (-1)^(i-a) C(i,a) L_(a+1)(x1+x2) L_(w-1-a)(x2) + sum_(b=0..j) (-1)^(j-b) C(j,b) L_(b+1)(x1+x2) L_(w-1-b)(x1),

g0 = i! j!/(i+j+1)!, g1 = (-1)^i/(i+1), g2 = (-1)^j/(j+1), with L_k = LamC k q.  Each identity is an instance of
Tower.C6.fay_real with the pointwise identity fayPt_i_j (Tower/C6/FayPoint.lean).  A regular combination is the sum of two
identities FAY_(i,j) + FAY_(i+1,j-1), in which the terms with L_1(x1+x2) cancel; it holds without the hypothesis e(x1+x2) != 1.

usage: python3 tools/gen_fay_lam.py  (from the repository root)
"""
from fractions import Fraction
from math import comb, factorial

OUT = 'Tower/C6/FayLam.lean'
PAIRS = [(0, 2), (1, 1), (0, 3), (1, 2), (0, 4), (1, 3), (2, 2)]
REGULAR = [((0, 2), (1, 1)), ((0, 3), (1, 2)), ((0, 4), (1, 3)), ((1, 3), (2, 2))]


def fay_data(i, j):
    """(A, (g0, g1, g2), w, B, C): terms (coefficient, k, l) of the three families"""
    w = i + j + 2
    g = (Fraction(factorial(i) * factorial(j), factorial(i + j + 1)), Fraction((-1) ** i, i + 1),
         Fraction((-1) ** j, j + 1))
    a_terms = [(Fraction(1), i + 1, j + 1)]
    b_terms = [(Fraction((-1) ** (i - a) * comb(i, a)), a + 1, w - 1 - a) for a in range(i + 1)]
    c_terms = [(Fraction((-1) ** (j - b) * comb(j, b)), b + 1, w - 1 - b) for b in range(j + 1)]
    return a_terms, g, w, b_terms, c_terms


def merge(terms):
    acc = {}
    order = []
    for (c, k, l) in terms:
        if (k, l) not in acc:
            acc[(k, l)] = Fraction(0)
            order.append((k, l))
        acc[(k, l)] += c
    return [(acc[kl], kl[0], kl[1]) for kl in order if acc[kl] != 0]


def reg_data(p1, p2):
    a1, g1, w1, b1, c1 = fay_data(*p1)
    a2, g2, w2, b2, c2 = fay_data(*p2)
    assert w1 == w2
    b = merge(b1 + b2)
    c = merge(c1 + c2)
    assert all(k != 1 for (_, k, _) in b) and all(k != 1 for (_, k, _) in c)
    return a1 + a2, tuple(x + y for x, y in zip(g1, g2)), w1, b, c


def num(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator) if f.numerator >= 0 else '(%d)' % f.numerator
    if f.numerator > 0:
        return '(%d / %d)' % (f.numerator, f.denominator)
    return '(-(%d / %d))' % (-f.numerator, f.denominator)


def vec(items):
    return '![' + ', '.join(str(x) for x in items) + ']'


def vecc(items):
    out = []
    for f in items:
        f = Fraction(f)
        if f.denominator == 1:
            out.append(str(f.numerator))
        else:
            out.append('%d / %d' % (f.numerator, f.denominator))
    return '![' + ', '.join(out) + ']'


def fam_sum(terms, arg1, arg2):
    if not terms:
        return '0'
    return ' + '.join('%s * (LamC %d q %s * LamC %d q %s)' % (num(c), k, arg1, l, arg2) for (c, k, l) in terms)


SIMP = 'Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ'

HEADER = '''import Mathlib
import Tower.C6.FayReal

/-!
# The Gram rung, step 9 (part 5): Fay's identity for the limits `LamC`

Written by `tools/gen_fay_lam.py`.  `fayL_i_j`: the identity `FAY_{i,j}(x₁, x₂)` for `L_k = LamC k q`, for the seven pairs
`(i, j)` of weights 4, 5, 6, under `e(x₁), e(x₂), e(x₁+x₂) ≠ 1`.  `fayLreg_i_j`: the regular combination
`FAY_{i,j} + FAY_{i+1,j-1}`, in which the terms with `L_1(x₁+x₂)` cancel; it needs only `e(x₁), e(x₂) ≠ 1` and so holds
at `x₂ = -x₁`.  All are instances of `fay_real` with the pointwise identities `fayPt_i_j`.
-/

namespace Tower.C6

open Real

'''


def statement(a_terms, g, w, b_terms, c_terms):
    lhs = ' + '.join(('LamC %d q x1 * LamC %d q x2' % (k, l)) if c == 1 else
                     ('%s * (LamC %d q x1 * LamC %d q x2)' % (num(c), k, l)) for (c, k, l) in a_terms)
    s = '    %s\n' % lhs
    s += '      = %s * LamC %d q (x1 + x2) + %s * LamC %d q x2 + %s * LamC %d q x1\n' % (
        num(g[0]), w, num(g[1]), w, num(g[2]), w)
    s += '        + (%s)\n' % fam_sum(b_terms, '(x1 + x2)', 'x2')
    s += '        + (%s) := by\n' % fam_sum(c_terms, '(x1 + x2)', 'x1')
    return s


def call(a_terms, g, w, b_terms, c_terms, point, last):
    s = '  have h := fay_real hq0 hq1 %s %s %s\n' % (
        vecc([c for (c, _, _) in a_terms]), vec([k for (_, k, _) in a_terms]), vec([l for (_, _, l) in a_terms]))
    s += '    %s %s %s\n' % (
        vecc([c for (c, _, _) in b_terms]), vec([k for (_, k, _) in b_terms]), vec([l for (_, _, l) in b_terms]))
    s += '    %s %s %s\n' % (
        vecc([c for (c, _, _) in c_terms]), vec([k for (_, k, _) in c_terms]), vec([l for (_, _, l) in c_terms]))
    s += '    %s %s %s %d\n' % (num(g[0]), num(g[1]), num(g[2]), w)
    s += '    (fun m n => by\n'
    s += '      simp only [%s]\n' % SIMP
    s += '      linear_combination %s)\n' % point
    s += '    hx1 hx2 %s\n' % last
    s += '  simp only [%s] at h\n' % SIMP
    s += '  push_cast at h\n'
    s += '  linear_combination h\n'
    return s


def main():
    out = HEADER
    for (i, j) in PAIRS:
        d = fay_data(i, j)
        out += '/-- `FAY_{%d,%d}` for the limits `LamC` (weight %d). -/\n' % (i, j, i + j + 2)
        out += 'theorem fayL_%d_%d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1)\n' % (i, j)
        out += '    (hx12 : eC (x1 + x2) ≠ 1) :\n'
        out += statement(*d)
        out += call(*d, 'fayPt_%d_%d hq0 hq1 m n' % (i, j), '(Or.inl hx12)')
        out += '\n'
    for (p1, p2) in REGULAR:
        d = reg_data(p1, p2)
        out += '/-- The regular combination `FAY_{%d,%d} + FAY_{%d,%d}` (weight %d): no hypothesis on `x₁ + x₂`. -/\n' % (
            p1[0], p1[1], p2[0], p2[1], d[2])
        out += 'theorem fayLreg_%d_%d {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x1 x2 : ℝ} (hx1 : eC x1 ≠ 1) (hx2 : eC x2 ≠ 1) :\n' % p1
        out += statement(*d)
        side = ('(Or.inr ⟨by first | decide | simp [Fin.forall_fin_succ], '
                'by first | decide | simp [Fin.forall_fin_succ], by norm_num⟩)')
        out += call(*d, 'fayPt_%d_%d hq0 hq1 m n + fayPt_%d_%d hq0 hq1 m n' % (p1[0], p1[1], p2[0], p2[1]), side)
        out += '\n'
    out += 'end Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes; %d generic, %d regular' % (OUT, out.count('\n'), len(out.encode()), len(PAIRS),
                                                                    len(REGULAR)))


if __name__ == '__main__':
    main()
