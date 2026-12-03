#!/usr/bin/env python3
"""Writes Tower/C6/FLRegroup.lean (step 9, part 9 of the Gram rung): the derivative of f_L as two-letter words in line
letters.

`fLd` (Tower/C6/FLDeriv.lean) is the sum over the 71 words of
    c1 RI2(u1 L2, L3) + c2 (RI2(L1, u2 L3) - RI2(L1 u2, L3)) + c3 (b3 RI2(L1, L2) - RI2(L1, L2 u3)).
The two-letter words with a product in the first place are collected by their last letter (groups 'pf'), those with a
product in the second place by their first letter (groups 'lf').  In each group the combination of products is, pointwise
in y, a combination of single letters (fayGroup_w4, ..., fayGroup_w6c of Tower/C6/FayGroups.lean; five groups vanish
identically), and RI2 is linear in each place (RI2_relation_left, RI2_relation_right).  The result is `fL2`, a
combination of words RI2(letter, letter).

The script recomputes the groups from the table of tools/gen_lemma_nb.py, takes the classes and factors from
tools/gen_fay_groups.py, checks the bookkeeping exactly and writes the Lean file.

usage: python3 tools/gen_fl_regroup.py  (from the repository root; needs sympy)
"""
import contextlib
import importlib.util
import io
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = 'Tower/C6/FLRegroup.lean'


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


NB = load('gen_lemma_nb')
FG = load('gen_fay_groups')
CN = {'a': 1, 'b': 2, 'c': 3, '0': 0}
TT = {0: '0', 1: 't', 2: '(2 * t)', 3: '(3 * t)'}
B3 = {3: Fraction(-1, 12), 5: Fraction(1, 120), 4: Fraction(0), 2: None}


# ---------------- Lean text of letters, primitives, products ----------------
def letter(k, p):
    return ('lE %d %s' if k % 2 == 0 else 'lO %d %s') % (k, TT[p])


def prim_app(k, p):
    """the primitive of the slot (k, p), p != 0, applied to y (as in fLd)"""
    x = TT[p]
    return {2: '(lO 1 %s y - cone %s)' % (x, x), 4: 'lO 3 %s y' % x, 3: '(-lE 2 %s y)' % x, 5: '(-lE 4 %s y)' % x}[k]


def prod_fun(kind, s1, s2):
    """'UL': fun y => u(s1) y * L(s2) y;  'LU': fun y => L(s1) y * u(s2) y"""
    if kind == 'UL':
        return '(fun y => %s * %s y)' % (prim_app(*s1), letter(*s2))
    return '(fun y => %s y * %s)' % (letter(*s1), prim_app(*s2))


def is_letter(k, p):
    """a proof of IsLetter (letter k p), given ht0 ht1"""
    if p == 0:
        return {4: 'isLetter_lE_four_zero', 6: 'isLetter_lE_six_zero'}[k]
    b = '(by linarith) (by linarith)'
    if k % 2 == 0:
        return '(isLetter_lE (k := %d) (x := %s) (by norm_num) (by decide) %s)' % (k, TT[p].strip('()'), b)
    return '(isLetter_lO (k := %d) (x := %s) (by norm_num) (by decide) %s)' % (k, TT[p].strip('()'), b)


def has_pp(k, p):
    """a proof of HasPP (primitive of the slot (k, p))"""
    name = {2: 'hasPP_prim_two', 4: 'hasPP_prim_four', 3: 'hasPP_prim_three', 5: 'hasPP_prim_five'}[k]
    return '(%s (x := %s) (by linarith) (by linarith))' % (name, TT[p].strip('()'))


def prod_letter(kind, s1, s2):
    if kind == 'UL':
        return '(%s.prim_mul %s)' % (is_letter(*s2), has_pp(*s1))
    return '(%s.mul_prim %s)' % (is_letter(*s1), has_pp(*s2))


def vec_letters(proofs):
    """the proof that every entry of a vector ![f1, ..., fn] is a letter"""
    t = 'isLetter_vecEmpty _'
    for p in reversed(proofs):
        t = 'isLetter_vecCons %s\n      (%s)' % (p, t)
    return t


def num(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator) if f.numerator >= 0 else '(%d)' % f.numerator
    if f.numerator > 0:
        return '(%d / %d)' % (f.numerator, f.denominator)
    return '(-(%d / %d))' % (-f.numerator, f.denominator)


# ---------------- the terms of fLd ----------------
def terms():
    """groups[key] = list of (coef, kind, s1, s2) (products with multiplicity merged); boundary[(s1, s2)] = coef"""
    with contextlib.redirect_stdout(io.StringIO()):
        M = NB.check()
    groups, boundary = {}, {}

    def put(key, coef, kind, s1, s2):
        d = groups.setdefault(key, {})
        d[(kind, s1, s2)] = d.get((kind, s1, s2), 0) + coef

    for (w, c) in M:
        s = [(k, CN[l]) for (k, l) in w]
        c1, c2, c3 = s[0][1], s[1][1], s[2][1]
        groups.setdefault(('pf', s[2]), {})
        groups.setdefault(('lf', s[0]), {})
        if c1:
            put(('pf', s[2]), c * c1, 'UL', s[0], s[1])
        if c2:
            put(('lf', s[0]), c * c2, 'UL', s[1], s[2])
            put(('pf', s[2]), -c * c2, 'LU', s[0], s[1])
        if c3:
            put(('lf', s[0]), -c * c3, 'LU', s[1], s[2])
            b3 = B3[s[2][0]]
            if b3:
                boundary[(s[0], s[1])] = boundary.get((s[0], s[1]), 0) + c * c3 * b3
    return M, groups, boundary


def xkey(kind, s1, s2):
    """the X-monomial of gen_fay_groups for a product, with its sign"""
    u, l = (s1, s2) if kind == 'UL' else (s2, s1)
    usign = {2: 1, 4: 1, 3: -1, 5: -1}[u[0]]
    return FG.xprod(u[0] - 1, u[1], l[0], l[1]), usign


def singles_of(key, vec, classes):
    """(class name, factor, singles {(k, p): coef}) for a group; vec = its X-vector"""
    if not vec:
        return None, None, {}
    for cl in classes:
        for (g, f) in cl['members']:
            if g == key:
                assert {k: f * v for k, v in cl['P'].items()} == vec, key
                return FG.NAMES[id(cl)], f, {(k[1], k[2]): f * v for k, v in cl['S'].items()}
    raise AssertionError(key)


HEADER = '''import Mathlib
import Tower.C6.FLDeriv
import Tower.C6.FayGroups
import Tower.C6.RegLin2
import Tower.C6.LetterSixZero

/-!
# The Gram rung, step 9 (part 9): the derivative of `f_L` as two-letter words in line letters

Written by `tools/gen_fl_regroup.py`.  In `fLd` the two-letter words with a product (primitive times letter) in the first
place are collected by their last letter, those with a product in the second place by their first letter: fifteen groups.
In each group the combination of products is, pointwise in `y`, a combination of single letters (`fayGroup_w4`, …,
`fayGroup_w6c`; five groups vanish identically), and `RI₂` is linear in each place (`RI2_relation_left`,
`RI2_relation_right`).  **`fLd_eq_fL2`**: `fLd t = fL2 t` on `(0, 1/3)`, and **`hasDerivAt_fL2`**: `fL` has derivative
`fL2 t`, a combination of words `RI₂(letter, letter)` of total weight `9` (from the groups), `7` and `5` (boundary terms).
-/

namespace Tower.C6

open Real

'''


def group_name(key):
    return 'fLd_%s_%d_%d' % (key[0], key[1][0], key[1][1])


def main():
    M, groups, boundary = terms()
    FG.ALL = FG.classes()
    for cl in FG.ALL:
        FG.class_name(cl)
    out = HEADER
    total_rhs = {}          # (s1, s2) -> coef : the two-letter words of fL2
    lemmas = []
    nprod = 0
    for key in sorted(groups, key=str):
        prods = sorted(groups[key].items(), key=str)
        prods = [(c, kd, s1, s2) for ((kd, s1, s2), c) in prods if c != 0]
        vec = {}
        for (c, kd, s1, s2) in prods:
            xk, sg = xkey(kd, s1, s2)
            FG.ladd(vec, {xk: Fraction(c * sg)})
        cname, fac, sing = singles_of(key, vec, FG.ALL)
        sing = sorted(sing.items())
        g = key[1]
        side = key[0]
        nprod += len(prods)
        if not prods:
            continue

        def word(fn):
            return 'RI2 %s (%s)' % (fn, letter(*g)) if side == 'pf' else 'RI2 (%s) %s' % (letter(*g), fn)

        lhs = ' + '.join('%s * %s' % (num(c), word(prod_fun(kd, s1, s2))) for (c, kd, s1, s2) in prods)
        rhs = ' + '.join('%s * %s' % (num(c), word('(%s)' % letter(*s))) for (s, c) in sing) if sing else '0'
        for (s, c) in sing:
            pair = (s, g) if side == 'pf' else (g, s)
            total_rhs[pair] = total_rhs.get(pair, 0) + c
        name = group_name(key)
        lemmas.append(name)
        lab = {0: '0', 1: 't', 2: '2t', 3: '3t'}[g[1]]
        t = '/-- The group of `fLd` with %s letter `%s` at `%s`: %d products%s. -/\n' % (
            'last' if side == 'pf' else 'first', 'lE %d' % g[0] if g[0] % 2 == 0 else 'lO %d' % g[0], lab, len(prods),
            ' (`%s`, factor %s)' % (cname, fac) if cname else ', vanishing identically')
        t += 'theorem %s {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :\n' % name
        t += '    %s\n      = %s := by\n' % (lhs, rhs)
        rel = 'RI2_relation_left' if side == 'pf' else 'RI2_relation_right'
        t += '  have h := %s\n' % rel
        t += '    ![%s]\n' % ', '.join(num(c) for (c, kd, s1, s2) in prods)
        t += '    ![%s]\n' % ',\n      '.join(prod_fun(kd, s1, s2) for (c, kd, s1, s2) in prods)
        if sing:
            t += '    ![%s]\n' % ', '.join(num(c) for (s, c) in sing)
            t += '    ![%s]\n' % ', '.join('(%s)' % letter(*s) for (s, c) in sing)
        else:
            t += '    (![] : Fin 0 → ℝ)\n    (![] : Fin 0 → ℝ → ℝ)\n'
        t += '    (g := %s)\n' % letter(*g)
        t += '    (%s)\n' % vec_letters([prod_letter(kd, s1, s2) for (c, kd, s1, s2) in prods])
        t += '    (%s)\n' % vec_letters([is_letter(*s) for (s, c) in sing])
        t += '    %s\n' % is_letter(*g)
        t += '    (fun y hy => by\n'
        t += '      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]\n'
        if cname:
            t += '      linear_combination %s * %s ht0 ht1 hy)\n' % (num(fac), cname)
        else:
            t += '      ring)\n'
        t += '  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] at h\n'
        t += '  linear_combination h\n'
        out += t + '\n'
    # the two-letter words of fL2
    for pair, c in boundary.items():
        total_rhs[pair] = total_rhs.get(pair, 0) + c
    words = sorted(((p, c) for p, c in total_rhs.items() if c != 0), key=lambda pc: (pc[0][0][0] + pc[0][1][0], pc[0]))
    out += '/-- The derivative of `f_L` as a combination of two-letter words in line letters. -/\n'
    out += 'noncomputable def fL2 (t : ℝ) : ℝ :=\n'
    lines = []
    for n, ((s1, s2), c) in enumerate(words):
        body = '%s * RI2 (%s) (%s)' % (num(abs(c)), letter(*s1), letter(*s2))
        lines.append('  ' + (('- ' if c < 0 else '+ ') if n else ('-' if c < 0 else '')) + body)
    out += '\n'.join(lines) + '\n\n'
    out += 'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 1600000 in\n'
    out += '/-- **The derivative of `f_L` is a combination of two-letter words in line letters.** -/\n'
    out += 'theorem fLd_eq_fL2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : fLd t = fL2 t := by\n'
    for n, name in enumerate(lemmas):
        out += '  have e%d := %s ht0 ht1\n' % (n + 1, name)
    out += '  unfold fLd fL2 dW\n'
    out += '  linear_combination %s\n\n' % ' + '.join('e%d' % (n + 1) for n in range(len(lemmas)))
    out += '/-- **`f_L` is differentiable on `(0, 1/3)`, with derivative `fL2`.** -/\n'
    out += 'theorem hasDerivAt_fL2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (fL2 t) t := by\n'
    out += '  rw [← fLd_eq_fL2 ht0 ht1]\n  exact hasDerivAt_fL ht0 ht1\n'
    out += '\nend Tower.C6\n'
    open(OUT, 'w').write(out)
    wts = {}
    for (s1, s2), c in words:
        wts[s1[0] + s2[0]] = wts.get(s1[0] + s2[0], 0) + 1
    print('wrote %s: %d lines, %d bytes; %d group lemmas, %d product atoms, %d boundary words, fL2: %d words %s' % (
        OUT, out.count('\n'), len(out.encode()), len(lemmas), nprod, len(boundary), len(words), sorted(wts.items())))
    return M, groups, boundary, words


if __name__ == '__main__':
    main()
