#!/usr/bin/env python3
"""Writes Tower/C6/ProductPart.lean (step 13, part 4 of the Gram rung): the antiderivative Psi~_H of the product part of f_L'.

The 37 two-letter words of fL2 (tools/gen_fl_regroup.py), RI2(L_k(a t), L_l(b t)) with coefficient e, have (Lemma R', waves
L72-L74) the product part e (eps_k/pi) c_L (1/2) Pi~(K, b t; L, a t), K = k - 1, L = l - 1, so the product part of fL2 is W(t)/(2 pi),

    W(t) = sum_words e eps_k c_L Pi~(K, b t; L, a t)                         (Pi~ = PiT, or PiT0 at a level-1 letter b = 0).

The matching (exact linear algebra over the product symbols H~_K(p t) H~_L(q t), recomputed here): 2 W = SD - 4 gamma5 I5 - 4 gamma7 I7,

    SD(t) = sum_q d_q (a s_A Pi~(A+1, a t; B, b t) + b s_B Pi~(A, a t; B+1, b t))     (the derivative columns, Lemma D'),
    I_j(t) = int Z^(j+1) 2 (qs j 1 (3t) + qs j 1 (2t)) dZ                              (the Fay columns dFAY_(0,j)(-t,-2t), intfay_j),

so with PsiS(t) = sum_q d_q Pi~(A, a t; B, b t) (d/dt PsiS = 2 pi SD) and PsiH = PsiS/(8 pi^2):

    W(t)/(2 pi) = PsiH'(t) - (gamma5/pi) I5(t) - (gamma7/pi) I7(t).

usage: python3 tools/gen_product.py  (from the repository root; needs sympy)
"""
import contextlib
import importlib.util
import io
import os
from fractions import Fraction
from math import comb

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = 'Tower/C6/ProductPart.lean'
CLs = {1: 1, 2: -1, 3: -1, 4: 1, 5: 1, 6: -1}


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def eps(k):
    return (-1) ** (k // 2) if k % 2 == 0 else (-1) ** ((k - 1) // 2)


def sK(K):
    return -1 if K % 2 == 0 else 1


def load_words():
    R = load('gen_fl_regroup')
    with contextlib.redirect_stdout(io.StringIO()):
        MEM, groups, boundary, words = R.main()
    return [((k, a), (l, b), Fraction(c)) for ((k, a), (l, b)), c in words]


# ---------------- the matching (symbols: sorted pairs ((K, p), (L, q)), p, q >= 0) ----------------
def hsym(K, p):
    if p == 0:
        return (1, (K, 0)) if K % 2 == 0 else None
    if p > 0:
        return (1, (K, p))
    return ((1 if K % 2 == 0 else -1), (K, -p))


def prod(K, p, L, pp):
    a = hsym(K, p)
    b = hsym(L, pp)
    if a is None or b is None:
        return None
    return a[0] * b[0], tuple(sorted([a[1], b[1]]))


def add(v, key, c):
    if key is None or c == 0:
        return
    s, k = key
    v[k] = v.get(k, 0) + s * c
    if v[k] == 0:
        del v[k]


def target(words):
    T = {}
    for (k, a), (l, b), e in words:
        add(T, prod(k - 1, b, l - 1, a), e * 2 * eps(k) * CLs[l - 1])
    return T


def dcol(A, a, B, b):
    v = {}
    if a:
        add(v, prod(A + 1, a, B, b), a * sK(A))
    if b:
        add(v, prod(A, a, B + 1, b), b * sK(B))
    return v


def fay_pp(i, j, p1, p2):
    v = {}
    p12 = p1 + p2
    add(v, prod(i + 1, p1, j + 1, p2), Fraction(4))
    for bb in range(j + 1):
        add(v, prod(i + j - bb + 1, p12, bb + 1, p2), Fraction(-4 * comb(j, bb)))
    for aa in range(i + 1):
        add(v, prod(i + j - aa + 1, p12, aa + 1, p1), Fraction(-4 * comb(i, aa)))
    return v


class Span:
    def __init__(self):
        self.rows = {}

    def reduce(self, v, prov=None):
        v = dict(v)
        prov = dict(prov or {})
        while True:
            hit = next((k for k in v if k in self.rows), None)
            if hit is None:
                break
            r, pr = self.rows[hit]
            c = v[hit] / r[hit]
            for kk, vv in r.items():
                w = v.get(kk, 0) - c * vv
                if w == 0:
                    v.pop(kk, None)
                else:
                    v[kk] = w
            for kk, vv in pr.items():
                w = prov.get(kk, 0) - c * vv
                if w == 0:
                    prov.pop(kk, None)
                else:
                    prov[kk] = w
        return v, prov

    def add(self, v, gen):
        v, prov = self.reduce(v, {gen: Fraction(1)})
        if not v:
            return False
        piv = min(v.keys(), key=str)
        self.rows[piv] = (v, prov)
        return True


def solve(words, pmax=3):
    T = target(words)
    out = {}
    for W in (3, 5, 7):
        Tw = {k: v for k, v in T.items() if k[0][0] + k[1][0] == W}
        span = Span()
        gens = {}
        cand = []
        for A in range(1, W - 1):
            B = W - 1 - A
            for a in range(0, 4):
                for b in range(0, 4):
                    if A > B or (A == B and a > b):
                        continue
                    if (a == 0 and A % 2 == 1) or (b == 0 and B % 2 == 1):
                        continue
                    if a == 0 and b == 0:
                        continue
                    v = dcol(A, a, B, b)
                    if v:
                        cand.append((0, ('d', A, a, B, b), v))
        ps = [p for p in range(-pmax, pmax + 1) if p != 0]
        for i in range(0, W - 1):
            j = W - 2 - i
            for p1 in ps:
                for p2 in ps:
                    if p1 + p2 == 0 or abs(p1 + p2) > pmax:
                        continue
                    v = fay_pp(i, j, p1, p2)
                    if v:
                        cand.append((1 + abs(p1) + abs(p2) + abs(p1 + p2), ('f', i, j, p1, p2), v))
        cand.sort(key=lambda r: (r[0], str(r[1])))
        for _, name, v in cand:
            gens[name] = v
            span.add(v, name)
        r, prov = span.reduce(Tw, {})
        assert not r, 'weight %d: no solution' % W
        sol = {k: -c for k, c in prov.items()}
        chk = dict(Tw)
        for name, c in sol.items():
            for k, vv in gens[name].items():
                w = chk.get(k, 0) - c * vv
                if w == 0:
                    chk.pop(k, None)
                else:
                    chk[k] = w
        assert not chk
        out[W] = sol
    return out


# ---------------- Lean atoms ----------------
def tt(p, mul1=False):
    if p == 1 and not mul1:
        return 't'
    return '(%d * t)' % p


def atom(A, x, B, y, n, mul1=False):
    """the completed product Pi~(A, x t; B, y t), Z-power n; a level-1 factor goes first in PiT0"""
    if x == 0:
        return 'PiT0 %d %d %s %d' % (A, B, tt(y, mul1), n)
    if y == 0:
        return 'PiT0 %d %d %s %d' % (B, A, tt(x, mul1), n)
    return 'PiT %d %d %s %s %d' % (A, B, tt(x, mul1), tt(y, mul1), n)


def canon(A, x, B, y):
    """canonical order: level-1 first (PiT0), else sorted pairs (K, p)"""
    if x == 0:
        return (A, x, B, y)
    if y == 0:
        return (B, y, A, x)
    if (A, x) <= (B, y):
        return (A, x, B, y)
    return (B, y, A, x)


def fnum(f):
    f = Fraction(f)
    if f.denominator == 1:
        return '(%d : ℝ)' % f.numerator
    return '((%d : ℝ) / %d)' % (f.numerator, f.denominator)


def sym_atom(A, x, B, y, n):
    return sp.Symbol(atom(A, x, B, y, n))


def compute():
    """words, derivative columns, gammas and the three term lists (without writing anything)"""
    words = load_words()
    sol = solve(words)
    assert not sol[3]
    dcols = []
    gam = {}
    for W in (5, 7):
        for name, c in sorted(sol[W].items(), key=lambda kv: str(kv[0])):
            if name[0] == 'd':
                dcols.append((name[1:], c))
            else:
                gam[name[2]] = c
    Wterms = [(e * eps(k) * CLs[l - 1], (k - 1, b, l - 1, a, k + l - 3)) for (k, a), (l, b), e in words]
    Sterms = [(d, (A, a, B, b, A + B)) for (A, a, B, b), d in dcols]
    SDterms = []
    for (A, a, B, b), d in dcols:
        if a:
            SDterms.append((d * a * sK(A), (A + 1, a, B, b, A + B)))
        if b:
            SDterms.append((d * b * sK(B), (A, a, B + 1, b, A + B)))
    return dict(words=words, dcols=dcols, gam=gam, Wterms=Wterms, Sterms=Sterms, SDterms=SDterms)


def main():
    words = load_words()
    sol = solve(words)
    assert not sol[3]
    dcols = []
    gam = {}
    for W in (5, 7):
        for name, c in sorted(sol[W].items(), key=lambda kv: str(kv[0])):
            if name[0] == 'd':
                dcols.append((name[1:], c))
            else:
                assert name[1] == 0 and name[3:] == (-1, -2), name
                gam[name[2]] = c
    assert set(gam) == {3, 5}
    # W(t): the words' product parts, as the per-word lemmas write them (Pi~(K, b t; L, a t))
    Wterms = []
    for (k, a), (l, b), e in words:
        K, L = k - 1, l - 1
        Wterms.append((e * eps(k) * CLs[L], (K, b, L, a, K + L - 1)))
    # PsiS, SD
    Sterms = []
    SDterms = []
    for (A, a, B, b), d in dcols:
        n = A + B
        Sterms.append((d, (A, a, B, b, n)))
        if a:
            SDterms.append((d * a * sK(A), (A + 1, a, B, b, n)))
        if b:
            SDterms.append((d * b * sK(B), (A, a, B + 1, b, n)))
    # the intfay identities at (t, 2t): sum c atoms = I_j
    def intfay_terms(j):
        n = j + 1
        out = [(1, (1, 1, j + 1, 2, n))]
        out += [(-comb(j, b), (j - b + 1, 3, b + 1, 2, n)) for b in range(j + 1)]
        out += [(-1, (j + 1, 3, 1, 1, n))]
        return out
    F = {j: intfay_terms(j) for j in (3, 5)}
    # exact check: E = W - SD/2 + 2 g5 S5 + 2 g7 S7 vanishes after canonicalising the atoms
    E = {}
    def acc(c, key):
        A, x, B, y, n = key
        if y == 0:
            key = (B, 0, A, x, n)
        E[key] = E.get(key, 0) + Fraction(c)
    for c, key in Wterms:
        acc(c, key)
    for c, key in SDterms:
        acc(-Fraction(c) / 2, key)
    for j in (3, 5):
        for c, key in F[j]:
            acc(2 * gam[j] * c, key)
    canonE = {}
    for (A, x, B, y, n), c in E.items():
        ck = canon(A, x, B, y) + (n,)
        canonE[ck] = canonE.get(ck, 0) + c
    bad = {k: v for k, v in canonE.items() if v != 0}
    assert not bad, bad
    comm = [((A, x, B, y, n), c) for (A, x, B, y, n), c in E.items() if c != 0 and x != 0 and y != 0 and canon(A, x, B, y) != (A, x, B, y)]
    print('d-columns: %d; gamma: %s; words: %d; symmetry facts: %d' % (len(dcols), gam, len(words), len(comm)))

    # ---------------- Lean ----------------
    out = HEADER
    out += '/-- The words\' product combination: the product part of `fL2 t` is `Wprod t / (2π)`. -/\n'
    out += 'noncomputable def Wprod (t : ℝ) : ℝ :=\n  '
    out += '\n  + '.join('%s * %s' % (fnum(c), atom(*key)) for c, key in Wterms) + '\n\n'
    out += '/-- `Σ_q d_q Π̃(A, a t; B, b t)` over the derivative columns of the matching. -/\n'
    out += 'noncomputable def PsiS (t : ℝ) : ℝ :=\n  '
    out += '\n  + '.join('%s * %s' % (fnum(c), atom(*key, mul1=True)) for c, key in Sterms) + '\n\n'
    out += '/-- `d/dt PsiS = 2π PsiSD`. -/\n'
    out += 'noncomputable def PsiSD (t : ℝ) : ℝ :=\n  '
    out += '\n  + '.join('%s * %s' % (fnum(c), atom(*key, mul1=True)) for c, key in SDterms) + '\n\n'
    out += '/-- **The antiderivative of the product part**: `Ψ̃_H = PsiS / (8π²)`. -/\n'
    out += 'noncomputable def PsiH (t : ℝ) : ℝ := PsiS t / (8 * π ^ 2)\n\n'
    for j, n in ((3, 4), (5, 6)):
        out += '/-- The Fay column `I_%d(t) = ∫ Z^%d · 2 (qs_{%d,1}(3t) + qs_{%d,1}(2t)) dZ`. -/\n' % (j, n, j, j)
        out += 'noncomputable def Ifay%d (t : ℝ) : ℝ :=\n' % j
        out += '  ∫ Z in Ioi (0 : ℝ), Z ^ %d * (2 * (qs %d 1 (3 * t) Z + qs %d 1 (2 * t) Z))\n\n' % (n, j, j)
    # derivative
    out += 'set_option maxHeartbeats 1600000 in\n'
    out += '/-- `d/dt PsiS = 2π PsiSD` on `(0, 1/3)` (Lemma D′, `hD_PiT`, `hD_PiT0`). -/\n'
    out += 'theorem hasDerivAt_PsiS {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt PsiS (2 * π * PsiSD t) t := by\n'
    for idx, (c, (A, a, B, b, n)) in enumerate(Sterms):
        nm = 'w%d' % (idx + 1)
        if a and b:
            out += '  have %s := hD_PiT (A := %d) (B := %d) (A\' := %d) (B\' := %d) (n := %d) (by norm_num) (by norm_num) (by norm_num)\n' % (
                nm, A, B, A + 1, B + 1, n)
            out += '    rfl rfl sK_%s sK_%s (a := %d) (b := %d) (t0 := t) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)\n' % (
                SKN[A], SKN[B], a, b)
            out += '    (by linarith)\n'
        else:
            # the moving factor: (M, m), the level-1 factor: L1
            if a == 0:
                L1, M, m = A, B, b
            else:
                L1, M, m = B, A, a
            out += '  have %s := hD_PiT0 (A := %d) (B := %d) (B\' := %d) (n := %d) (by norm_num) (by norm_num) (by norm_num)\n' % (
                nm, L1, M, M + 1, n)
            out += '    rfl sK_%s (b := %d) (t0 := t) (by norm_num) (by linarith) (by linarith)\n' % (SKN[M], m)
    out += '  have h : HasDerivAt PsiS\n      (%s) t := by\n' % ' + '.join(
        '%s * (2 * π * %s)' % (fnum(c), '(%s)' % dterm(A, a, B, b, n)) for c, (A, a, B, b, n) in Sterms)
    out += '    unfold PsiS\n'
    for idx in range(len(Sterms) - 1, 0, -1):
        out += '    refine HasDerivAt.fun_add ?_ (w%d.const_mul _)\n' % (idx + 1)
    out += '    exact w1.const_mul _\n'
    out += '  refine h.congr_deriv ?_\n'
    out += '  unfold PsiSD\n'
    out += '  ring\n\n'
    out += '''/-- `Ψ̃_H' = PsiSD / (4π)`. -/
theorem hasDerivAt_PsiH {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt PsiH (PsiSD t / (4 * π)) t := by
  have h := (hasDerivAt_PsiS ht0 ht1).div_const (8 * π ^ 2)
  refine h.congr_deriv ?_
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

'''
    # the matching
    out += 'set_option maxHeartbeats 1600000 in\n'
    out += '/-- **The matching** (exact): `2 Wprod = PsiSD - 4 γ₅ I₃ - 4 γ₇ I₅` on `(0, 1/3)`. -/\n'
    out += 'theorem product_match {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :\n'
    out += '    2 * Wprod t = PsiSD t - 4 * %s * Ifay3 t - 4 * %s * Ifay5 t := by\n' % (fnum(gam[3]), fnum(gam[5]))
    for j, n in ((3, 4), (5, 6)):
        out += '  have h%d := intfay_%d_%d (x1 := t) (x2 := 2 * t) ht0 (by linarith) (by linarith)\n' % (j, j, n)
        out += '  rw [show t + 2 * t = 3 * t by ring] at h%d\n' % j
        out += '  simp only [one_mul] at h%d\n' % j
    out += '  unfold Wprod PsiSD Ifay3 Ifay5\n'
    out += '  simp only [one_mul]\n'
    lc = ['%s * h3' % lcnum(-4 * gam[3]), '%s * h5' % lcnum(-4 * gam[5])]
    for (A, x, B, y, n), c in comm:
        lc.append('%s * PiT_comm %d %d %s %s %d' % (lcnum(2 * c), A, B, tt(x), tt(y), n))
    out += '  linear_combination ' + '\n    + '.join(lc) + '\n\n'
    out += '/-- **The product part of `f_L\'`**: `Wprod t / (2π) = Ψ̃_H\'(t) - (γ₅/π) I₃(t) - (γ₇/π) I₅(t)`. -/\n'
    out += 'theorem product_part {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :\n'
    out += '    Wprod t / (2 * π) = PsiSD t / (4 * π) - %s / π * Ifay3 t - %s / π * Ifay5 t := by\n' % (fnum(gam[3]), fnum(gam[5]))
    out += '  have h := product_match ht0 ht1\n'
    out += '  have hπ : π ≠ 0 := Real.pi_ne_zero\n'
    out += '  rw [show Wprod t = (PsiSD t - 4 * %s * Ifay3 t - 4 * %s * Ifay5 t) / 2 by linarith [h]]\n' % (fnum(gam[3]), fnum(gam[5]))
    out += '  field_simp\n'
    out += '  ring\n\n'
    out += 'end Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes' % (OUT, out.count('\n'), len(out.encode())))
    return dict(words=words, dcols=dcols, gam=gam, Wterms=Wterms, Sterms=Sterms, SDterms=SDterms)


SKN = {1: 'one', 2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six'}


def lcnum(f):
    f = Fraction(f)
    if f.denominator == 1:
        return '(%d : ℝ)' % f.numerator
    return '((%d : ℝ) / %d)' % (f.numerator, f.denominator)


def dterm(A, a, B, b, n):
    """the derivative of the column (A, a, B, b) divided by 2 pi, as the wrappers state it (numerals, 1 * t kept)"""
    if a and b:
        return '%d * %s * %s + %d * %s * %s' % (a, num1(sK(A)), atom(A + 1, a, B, b, n, True), b, num1(sK(B)),
                                                atom(A, a, B + 1, b, n, True))
    if a == 0:
        return '%d * %s * %s' % (b, num1(sK(B)), atom(A, 0, B + 1, b, n, True))
    return '%d * %s * %s' % (a, num1(sK(A)), atom(A + 1, a, B, 0, n, True))


def num1(c):
    return str(c) if c >= 0 else '(%d)' % c


HEADER = '''import Mathlib
import Tower.C6.DFayInt

/-!
# The Gram rung, step 13 (part 4): the antiderivative `Ψ̃_H` of the product part of `f_L'`

Written by `tools/gen_product.py`.  By Lemma R′ (waves C6-L72 to L74) each word `e RI2(L_k(a t), L_l(b t))` of `fL2` has the product
part `e (ε_k/π) c_L (1/2) Π̃(K, b t; L, a t)` (`K = k - 1`, `L = l - 1`; `Π̃₀` at the level-1 letters), so the product part of `fL2 t` is
`Wprod t / (2π)`.  The matching (exact linear algebra over the product symbols, recomputed by the generator) is
**`product_match`**: `2 Wprod = PsiSD - 4 γ₅ I₃ - 4 γ₇ I₅`, where `PsiSD` collects the derivative columns (Lemma D′: `d/dt PsiS = 2π PsiSD`,
`hasDerivAt_PsiS`) and `I_j` the Fay columns `dFAY_{0,j}(-t, -2t)` (`intfay_j`, read at `(t, 2t)`).  Hence **`product_part`**:
`Wprod t / (2π) = Ψ̃_H'(t) - (γ₅/π) I₃(t) - (γ₇/π) I₅(t)` with `Ψ̃_H = PsiS / (8π²)` (`hasDerivAt_PsiH`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- Lemma D′ with clean numerals. -/
theorem hD_PiT {A B A' B' n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : 2 ≤ n) (hA' : A' = A + 1) (hB' : B' = B + 1)
    {sA sB : ℝ} (hsA : sK A = sA) (hsB : sK B = sB) {a b t0 : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha0 : 0 < a * t0) (ha1 : a * t0 < 1) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT A B (a * t) (b * t) n)
      (2 * π * (a * sA * PiT A' B (a * t0) (b * t0) n + b * sB * PiT A B' (a * t0) (b * t0) n)) t0 := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hA' hB' hsA hsB
  exact hasDerivAt_PiT i j m ha hb ha0 ha1 hb0 hb1

/-- Lemma D′ at level 1 with clean numerals. -/
theorem hD_PiT0 {A B B' n : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + 2 ≤ n) (hB' : B' = B + 1) {sB : ℝ}
    (hsB : sK B = sB) {b t0 : ℝ} (hb : 0 < b) (hb0 : 0 < b * t0) (hb1 : b * t0 < 1) :
    HasDerivAt (fun t => PiT0 A B (b * t) n) (2 * π * (b * sB * PiT0 A B' (b * t0) n)) t0 := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  subst hB' hsB
  exact hasDerivAt_PiT0 i j n (by omega) hb hb0 hb1

'''

if __name__ == '__main__':
    main()
