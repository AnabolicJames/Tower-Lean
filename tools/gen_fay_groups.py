#!/usr/bin/env python3
"""Writes Tower/C6/FayGroups.lean (step 9, part 8 of the Gram rung): the product identities of the groups of fLd.

The derivative of a word (Tower.C6.word_hasDerivAt) is
    c1 RI2(u1 F2, F3) + c2 (RI2(F1, u2 F3) - RI2(F1 u2, F3)) + c3 (b3 RI2(F1, F2) - RI2(F1, F2 u3)),
so the products of a primitive u with a letter F collect, over the 71 words of fL (table of tools/gen_lemma_nb.py), into
15 groups: 'pf' (product first, last letter F3 fixed) and 'lf' (first letter F1 fixed).  With
    X_1(p) = lO 1 (p t) y - cone (p t),   X_k(p) = lE k (p t) y (k even),   X_k(p) = lO k (p t) y (k odd >= 3)
the primitives are u = X_1, -X_2, X_3, -X_4 for the slots of weight 2, 3, 4, 5.  Five groups vanish identically and the
other ten fall into five classes up to a factor.  Each class is a product identity  sum c X_a(p) X_b(p') = sum c' X_w(m),
a Q-combination of instances of Fay's identity for the limits LamC (Tower/C6/FayLam.lean: fayL_i_j at (p1 t, p2 t),
fayLreg_i_j at (p t, -p t)), with LamC_k = -X_k (k even), -i X_k (k odd) and the parity of the letters.

The script recomputes the groups, finds the certificates by exact elimination, checks with sympy that the defect is
cof (I^2 + 1) for the cofactor it writes, and writes the Lean file.

usage: python3 tools/gen_fay_groups.py  (from the repository root; needs sympy)
"""
import contextlib
import importlib.util
import io
import os
from fractions import Fraction
from functools import reduce
from math import gcd

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = 'Tower/C6/FayGroups.lean'


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


NB = load('gen_lemma_nb')
FL = load('gen_fay_lam')
CN = {'a': 1, 'b': 2, 'c': 3, '0': 0}


# ---------------- real symbols: X-monomials ----------------
def ladd(acc, other, c=1):
    for k, v in other.items():
        w = acc.get(k, 0) + c * v
        if w == 0:
            acc.pop(k, None)
        else:
            acc[k] = w
    return acc


def xprod(k1, p1, k2, p2):
    return ('p',) + tuple(sorted([(k1, p1), (k2, p2)]))


def sigma(k, p):
    """LamC_k(p t) = sigma(k, p) * phi_k * X_k(|p|),  phi_k = 1 (k even), I (k odd)"""
    if p > 0:
        return -1
    if p < 0:
        return -((-1) ** k)
    assert k != 1
    return -1 if k % 2 == 0 else 0


def eps(a, b):
    return -1 if (a % 2 == 1 and b % 2 == 1) else 1


def inst_vector(data, p1, p2):
    """real X-form of an instance (LHS - RHS) of fay_real data at (p1 t, p2 t)"""
    a_terms, g, w, b_terms, c_terms = data
    p12 = p1 + p2
    vec = {}

    def addp(c, k, pk_, l, pl):
        s = sigma(k, pk_) * sigma(l, pl) * eps(k, l)
        if s:
            ladd(vec, {xprod(k, abs(pk_), l, abs(pl)): Fraction(c) * s})

    def adds(c, k, pk_):
        s = sigma(k, pk_)
        if s:
            ladd(vec, {('s', k, abs(pk_)): Fraction(c) * s})

    for (c, k, l) in a_terms:
        addp(c, k, p1, l, p2)
    adds(-g[0], w, p12)
    adds(-g[1], w, p2)
    adds(-g[2], w, p1)
    for (c, k, l) in b_terms:
        addp(-c, k, p12, l, p2)
    for (c, k, l) in c_terms:
        addp(-c, k, p12, l, p1)
    return vec


def groups():
    with contextlib.redirect_stdout(io.StringIO()):
        words = NB.check()
    grp = {}
    usign = {2: 1, 4: 1, 3: -1, 5: -1}

    def put(key, coef, ku, cu, kl, cl):
        ladd(grp.setdefault(key, {}), {xprod(ku - 1, cu, kl, cl): Fraction(coef * usign[ku])})

    for (w, c) in words:
        (k1, l1), (k2, l2), (k3, l3) = w
        c1, c2, c3 = CN[l1], CN[l2], CN[l3]
        for key in [('pf', (k3, c3)), ('lf', (k1, c1))]:
            grp.setdefault(key, {})
        if c1:
            put(('pf', (k3, c3)), c * c1, k1, c1, k2, c2)
        if c2:
            put(('lf', (k1, c1)), c * c2, k2, c2, k3, c3)
            put(('pf', (k3, c3)), -c * c2, k2, c2, k1, c1)
        if c3:
            put(('lf', (k1, c1)), -c * c3, k3, c3, k2, c2)
    return grp


class Span:
    def __init__(self):
        self.rows = {}

    def reduce(self, v, prov=None):
        v = dict(v)
        prov = dict(prov or {})
        changed = True
        while changed:
            changed = False
            for k in list(v.keys()):
                if k in self.rows and v.get(k, 0) != 0:
                    r, pr = self.rows[k]
                    c = v[k] / r[k]
                    ladd(v, r, -c)
                    ladd(prov, pr, -c)
                    changed = True
                    break
        return v, prov

    def add(self, v, gen):
        v, prov = self.reduce(v, {gen: Fraction(1)})
        if not v:
            return False
        piv = min(v.keys(), key=str)
        self.rows[piv] = (v, prov)
        return True


def products(v):
    return {k: c for k, c in v.items() if k[0] == 'p'}


def instances(wt):
    """the available instances of weight wt: name -> (kind, pair(s), p1, p2, vector)"""
    out = []
    ps = [p for p in range(-3, 4) if p != 0]
    for (i, j) in FL.PAIRS:
        if i + j + 2 != wt:
            continue
        for p1 in ps:
            for p2 in ps:
                if p1 + p2 == 0 or abs(p1 + p2) > 3:
                    continue
                out.append((abs(p1) + abs(p2) + abs(p1 + p2), ('gen', (i, j), p1, p2), inst_vector(FL.fay_data(i, j), p1, p2)))
    for (q1, q2) in FL.REGULAR:
        if q1[0] + q1[1] + 2 != wt:
            continue
        for p in ps:
            out.append((2 * abs(p), ('reg', q1, p, -p), inst_vector(FL.reg_data(q1, q2), p, -p)))
    out.sort(key=lambda r: (r[0], str(r[1])))
    return [(name, vec) for (_, name, vec) in out]


def classes():
    grp = groups()
    cls = []
    for g in sorted(grp, key=str):
        vec = grp[g]
        if not vec:
            continue
        wt = next(iter(vec))[1][0] + next(iter(vec))[2][0]
        sp_ = Span()
        gens = {}
        for name, v in instances(wt):
            gens[name] = v
            sp_.add(products(v), name)
        r, prov = sp_.reduce(vec, {})
        assert not r, ('no certificate', g)
        cert = {k: -c for k, c in prov.items()}
        tot = {}
        for name, c in cert.items():
            ladd(tot, gens[name], c)
        assert products(tot) == vec
        singles = {k: -c for k, c in tot.items() if k[0] == 's'}      # sum cert*inst = P - S
        # normalise to coprime integers
        allc = list(vec.values()) + list(singles.values())
        den = reduce(lambda a, b: a * b // gcd(a, b), [c.denominator for c in allc], 1)
        num = reduce(gcd, [abs(int(c * den)) for c in allc])
        scale = Fraction(den, num)
        if min(vec.items(), key=lambda kv: str(kv[0]))[1] * scale < 0:
            scale = -scale
        nvec = {k: c * scale for k, c in vec.items()}
        nsing = {k: c * scale for k, c in singles.items()}
        ncert = {k: c * scale for k, c in cert.items()}
        for cl in cls:
            if cl['P'] == nvec and cl['S'] == nsing:
                cl['members'].append((g, 1 / scale))
                break
        else:
            cls.append({'wt': wt, 'P': nvec, 'S': nsing, 'cert': ncert, 'gens': gens, 'members': [(g, 1 / scale)]})
    return cls


# ---------------- Lean text ----------------
TT = {0: '0', 1: 't', 2: '(2 * t)', 3: '(3 * t)', -1: '(-t)', -2: '(-(2 * t))', -3: '(-(3 * t))'}
TS = {1: 't', 2: '2 * t', 3: '3 * t', -1: '-t', -2: '-(2 * t)', -3: '-(3 * t)', 0: '0'}
EH = {1: 'ep1', 2: 'ep2', 3: 'ep3', -1: 'en1', -2: 'en2', -3: 'en3'}


def xlean(k, p):
    if k == 1:
        return '(lO 1 %s y - cone %s)' % (TT[p], TT[p])
    return ('lE %d %s y' if k % 2 == 0 else 'lO %d %s y') % (k, TT[p])


def num(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator) if f.numerator >= 0 else '(%d)' % f.numerator
    if f.numerator > 0:
        return '(%d / %d)' % (f.numerator, f.denominator)
    return '(-(%d / %d))' % (-f.numerator, f.denominator)


def side_p(vec):
    return ' + '.join('%s * (%s * %s)' % (num(c), xlean(*k[1]), xlean(*k[2])) for k, c in sorted(vec.items(), key=str))


def side_s(vec):
    if not vec:
        return '0'
    return ' + '.join('%s * %s' % (num(c), xlean(k[1], k[2])) for k, c in sorted(vec.items(), key=str))


# complex atoms (sympy symbols and their Lean names)
II = sp.Symbol('II')
ATOM = {}


def atom(kind, k, p):
    key = (kind, k, p)
    if key not in ATOM:
        if kind == 'E':
            lean = '((lE %d %s y : ℝ) : ℂ)' % (k, TT[p])
        elif kind == 'O':
            lean = '((lO %d %s y : ℝ) : ℂ)' % (k, TT[p])
        else:
            lean = '((Real.cot (π * %s) : ℝ) : ℂ)' % TT[p]
        ATOM[key] = (sp.Symbol('%s%d_%d' % (kind, k, p)), lean)
    return ATOM[key][0]


def xsym(k, p):
    """the real letter X_k(p), p >= 0, as a polynomial in the atoms"""
    if k == 1:
        return atom('O', 1, p) - atom('C', 1, p) / 2
    if k % 2 == 0:
        return atom('E', k, p)
    if p == 0:
        return sp.Integer(0)
    return atom('O', k, p)


def lam_sym(k, p):
    """LamC k q (p t) after the conversion to letters and the parity of the letters"""
    phi = 1 if k % 2 == 0 else II
    if p > 0:
        return -phi * xsym(k, p)
    if p < 0:
        return -((-1) ** k) * phi * xsym(k, -p)
    return -phi * xsym(k, 0)


def inst_sym(data, p1, p2):
    a_terms, g, w, b_terms, c_terms = data
    p12 = p1 + p2
    fr = lambda c: sp.Rational(Fraction(c).numerator, Fraction(c).denominator)
    lhs = sum(fr(c) * lam_sym(k, p1) * lam_sym(l, p2) for (c, k, l) in a_terms)
    rhs = fr(g[0]) * lam_sym(w, p12) + fr(g[1]) * lam_sym(w, p2) + fr(g[2]) * lam_sym(w, p1)
    rhs += sum(fr(c) * lam_sym(k, p12) * lam_sym(l, p2) for (c, k, l) in b_terms)
    rhs += sum(fr(c) * lam_sym(k, p12) * lam_sym(l, p1) for (c, k, l) in c_terms)
    return sp.expand(lhs - rhs)


def lean_poly(expr):
    """a polynomial in the atoms with rational coefficients as a Lean term over ℂ"""
    expr = sp.expand(expr)
    if expr == 0:
        return '0'
    syms = sorted(expr.free_symbols, key=str)
    names = {v[0]: v[1] for v in ATOM.values()}
    poly = sp.Poly(expr, *syms)
    terms = []
    for exps, c in poly.terms():
        c = sp.Rational(c)
        fac = []
        for s_, e in zip(syms, exps):
            if e == 1:
                fac.append(names[s_])
            elif e > 1:
                fac.append('%s ^ %d' % (names[s_], e))
        coef = '(%d / %d)' % (abs(c.p), c.q) if c.q != 1 else str(abs(c.p))
        terms.append(('-' if c < 0 else '+', ' * '.join([coef] + fac)))
    s = ''
    for n, (sg, t) in enumerate(terms):
        s += (('-' if sg == '-' else '') + t) if n == 0 else ' %s %s' % (sg, t)
    return s


CASTS = ('Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,\n'
         '    Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero')
CONV = ('LamC_two hy, LamC_three hy, LamC_four hy, LamC_five hy, LamC_six hy, LamC_one_eq hy ep1,\n'
        '    LamC_one_eq hy ep2, LamC_one_eq hy ep3, LamC_one_eq hy en1, LamC_one_eq hy en2, LamC_one_eq hy en3,\n'
        '    lE_neg, lO_neg, cot_pi_neg, lO_zero')

HEADER = '''import Mathlib
import Tower.C6.LetterParity

/-!
# The Gram rung, step 9 (part 8): the product identities of the groups of `fLd`

Written by `tools/gen_fay_groups.py`.  The products of a primitive with a letter in the derivative of `fL`
(`Tower/C6/FLDeriv.lean`) collect into fifteen groups; five vanish identically and the other ten fall into five classes
up to a factor.  With `X_1(p) = lO 1 (p t) y - cone (p t)`, `X_k(p) = lE k (p t) y` (`k` even), `X_k(p) = lO k (p t) y`
(`k` odd), each class is an identity `Σ c X_a(p) X_b(p') = Σ c' X_w(m)` for `0 < t < 1/3`, `y > 0`:
the products of two line letters of total weight `w` are a combination of single letters of weight `w` at `0, t, 2t, 3t`.
Each is a combination of instances of Fay's identity (`fayL_i_j`, `fayLreg_i_j`) with the limits identified with the
letters (`LamC_two`, …, `LamC_one_eq`).
-/

namespace Tower.C6

open Real

'''

NAMES = {}


def class_name(cl):
    w = cl['wt']
    base = 'fayGroup_w%d' % w
    n = sum(1 for v in NAMES.values() if v.startswith(base))
    multi = sum(1 for c in ALL if c['wt'] == w) > 1
    name = base + ('abcdefgh'[n] if multi else '')
    NAMES[id(cl)] = name
    return name


def theorem_text(cl):
    name = class_name(cl)
    wt = cl['wt']
    odd = wt % 2 == 1
    cert = sorted(cl['cert'].items(), key=lambda kv: str(kv[0]))
    # exact check of the defect
    fr = lambda c: sp.Rational(Fraction(c).numerator, Fraction(c).denominator)
    P = sum(fr(c) * xsym(*k[1]) * xsym(*k[2]) for k, c in cl['P'].items())
    S = sum(fr(c) * xsym(k[1], k[2]) for k, c in cl['S'].items())
    phi = II if odd else 1
    D = sp.expand((P - S) * phi)
    for (kind, pair, p1, p2), c in cert:
        data = FL.fay_data(*pair) if kind == 'gen' else FL.reg_data(pair, dict(FL.REGULAR)[pair])
        D -= fr(c) * inst_sym(data, p1, p2)
    D = sp.expand(D)
    cof, rem = sp.div(sp.Poly(D, II), sp.Poly(II ** 2 + 1, II))
    assert rem.as_expr() == 0, (name, rem)
    cof = sp.expand(cof.as_expr())
    assert II not in cof.free_symbols
    assert sp.expand(D - cof * (II ** 2 + 1)) == 0
    doc = ', '.join('%s (%s, %s)' % (g[0], g[1][0], {0: '0', 1: 'a', 2: 'b', 3: 'c'}[g[1][1]]) for g, _ in cl['members'])
    facs = ', '.join(str(f) for _, f in cl['members'])
    t = '/-- The product identity of the groups %s of `fLd` (factors %s), weight %d. -/\n' % (doc, facs, wt)
    t += 'theorem %s {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) (hy : 0 < y) :\n' % name
    t += '    %s\n' % side_p(cl['P'])
    t += '      = %s := by\n' % side_s(cl['S'])
    t += '''  have hq0 : 0 < Real.exp (-(2 * π * y)) := Real.exp_pos _
  have hq1 := exp_neg_two_pi_lt_one hy
  have ep1 : eC t ≠ 1 := eC_ne_one ht0 (by linarith)
  have ep2 : eC (2 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have ep3 : eC (3 * t) ≠ 1 := eC_ne_one (by linarith) (by linarith)
  have en1 : eC (-t) ≠ 1 := eC_neg_ne_one ht0 (by linarith)
  have en2 : eC (-(2 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
  have en3 : eC (-(3 * t)) ≠ 1 := eC_neg_ne_one (by linarith) (by linarith)
'''
    hs = []
    for n, ((kind, pair, p1, p2), c) in enumerate(cert):
        h = 'h%d' % (n + 1)
        hs.append((h, c))
        s12 = p1 + p2
        eq = '(show %s + %s = %s from by ring)' % (TS[p1], TS[p2], TS[s12])
        if kind == 'gen':
            t += '  have %s := fayL_%d_%d hq0 hq1 (x1 := %s) (x2 := %s) %s %s\n' % (h, pair[0], pair[1], TS[p1], TS[p2], EH[p1], EH[p2])
            t += '    (by rw [%s]; exact %s)\n' % (eq, EH[s12])
        else:
            t += '  have %s := fayLreg_%d_%d hq0 hq1 (x1 := %s) (x2 := %s) %s %s\n' % (h, pair[0], pair[1], TS[p1], TS[p2], EH[p1], EH[p2])
        t += '  rw [%s] at %s\n' % (eq, h)
    allh = ' '.join(h for h, _ in hs)
    t += '  simp only [%s] at %s\n' % (CONV, allh)
    t += '  simp only [%s] at %s\n' % (CASTS, allh)
    diff = '(%s) - (%s)' % (side_p(cl['P']), side_s(cl['S']))
    cones = sorted(set(p for k in cl['P'] for (kk, p) in k[1:] if kk == 1))
    t += '  have key : (((%s : ℝ)) : ℂ)%s = 0 := by\n' % (diff, ' * Complex.I' if odd else '')
    if cones:
        bounds = {1: 'cone_eq ht0 (by linarith)', 2: 'cone_eq (x := 2 * t) (by linarith) (by linarith)',
                  3: 'cone_eq (x := 3 * t) (by linarith) (by linarith)'}
        t += '    rw [%s]\n' % ', '.join(bounds[p] for p in cones)
    t += '    simp only [%s]\n' % CASTS
    combo = ' + '.join('%s * %s' % (num(c), h) for h, c in hs)
    t += '    linear_combination %s\n' % combo
    t += '      + (%s) * Complex.I_mul_I\n' % lean_poly(cof)
    if odd:
        t += '''  rcases mul_eq_zero.mp key with h | h
  · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
  · exact absurd h Complex.I_ne_zero
'''
    else:
        t += '  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp key)\n'
    return t


ALL = []


def main():
    global ALL
    ALL = classes()
    out = HEADER
    out += '\n'.join(theorem_text(cl) for cl in ALL)
    out += '\nend Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes; %d classes: %s' % (
        OUT, out.count('\n'), len(out.encode()), len(ALL),
        ', '.join('%s (%d instances)' % (NAMES[id(c)], len(c['cert'])) for c in ALL)))


if __name__ == '__main__':
    main()
