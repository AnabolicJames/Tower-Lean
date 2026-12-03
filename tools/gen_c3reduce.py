"""Generator of Tower/C6/C3Reduce.lean (wave C6-L92): Fay reduction of the odd x odd products of Psi~_H at t = 1/6.

W_n = sum over the Sterms of PsiS (gen_product) with n = A + B of c Ht_A(a/6) Ht_B(b/6), points in {1/6, 1/3, 1/2} (level-1 terms are
not touched).  With the instances dfay_2 (n = 4), dfay_4 and deg4 at 1/3 (n = 6) as relations (LHS - RHS, no constant terms), the
coefficients lam solve "W + sum lam_i rel_i has no odd x odd product"; R := W + sum lam_i rel_i, canonicalised by parity
(Ht_K(1 - x) = (-1)^K Ht_K(x), qc(1 - x) = qc(x), qs(1 - x) = -qs(x), odd letters and qs vanish at 1/2).
"""
import os, sys
from fractions import Fraction as Fr
import sympy as sp

sys.path.insert(0, os.path.dirname(__file__))
import gen_product as GP
import gen_dfay as GD
import gen_degfay as GDF

OUT = os.path.join(os.path.dirname(__file__), '..', 'Tower', 'C6', 'C3Reduce.lean')
PT = {Fr(1, 6): '(1 / 6)', Fr(1, 3): '(1 / 3)', Fr(1, 2): '(1 / 2)', Fr(2, 3): '(2 / 3)', Fr(5, 6): '(5 / 6)'}
PTN = {Fr(1, 6): 'sixth', Fr(1, 3): 'third', Fr(1, 2): 'half', Fr(2, 3): 'twothirds', Fr(5, 6): 'fivesixths'}


def canon(K, x, kind='H'):
    """sign, point in (0, 1/2] of a letter (or q_j with parity of weight j) at x in (0, 1); sign 0 if it vanishes"""
    s = 1
    if x > Fr(1, 2):
        x = 1 - x
        s = (-1) ** K
    if K % 2 == 1 and x == Fr(1, 2):
        return 0, None
    return s, x


def add(d, k, c):
    d[k] = d.get(k, Fr(0)) + c
    if d[k] == 0:
        del d[k]


def prod(d, K1, x1, K2, x2, c):
    s1, y1 = canon(K1, x1)
    s2, y2 = canon(K2, x2)
    if s1 == 0 or s2 == 0:
        return
    a, b = (K1, y1), (K2, y2)
    if b < a:
        a, b = b, a
    add(d, ('P',) + a + b, c * s1 * s2)


def single(d, K, x, c):
    s, y = canon(K, x)
    if s:
        add(d, ('L', K, y), c * s)


def qterm(d, j, x, c):
    s, y = canon(j, x)
    if s:
        add(d, ('Q', j, y), c * s)


def dfay_rel(j, x1, x2):
    cs, r, kind = GD.stage(j)
    x12 = x1 + x2
    d = {}
    prod(d, 1, x1, j + 1, x2, Fr(1))
    for b, c in enumerate(cs):
        prod(d, j - b + 1, x12, b + 1, x2, Fr(-c))
    prod(d, j + 1, x12, 1, x1, Fr(-1))
    qterm(d, j, x12, Fr(-r))
    qterm(d, j, x2, Fr(-r))
    return d


def deg_rel(r, a):
    d = {}
    for c, fs in GDF.family()[r]:
        hs = [f for f in fs if f[0] == 'H']
        qs = [f for f in fs if f[0] in ('qc', 'qs')]
        if len(hs) == 2:
            prod(d, hs[0][1], a, hs[1][1], a, c)
        elif len(hs) == 1 and not qs:
            single(d, hs[0][1], a, c)
        elif len(qs) == 1 and not hs:
            qterm(d, qs[0][1], a, c)
        else:
            raise ValueError(fs)
    return d


def W_rel(n, sterms):
    d = {}
    for c, (A, a, B, b, nn) in sterms:
        if nn != n or a == 0 or b == 0:
            continue
        prod(d, A, Fr(a, 6), B, Fr(b, 6), Fr(c))
    return d


INST = {4: [('dfay', 2, Fr(1, 6), Fr(1, 6)), ('dfay', 2, Fr(1, 6), Fr(1, 3))],
        6: [('dfay', 4, Fr(1, 6), Fr(1, 6)), ('dfay', 4, Fr(1, 6), Fr(1, 3)), ('dfay', 4, Fr(1, 3), Fr(1, 6)),
            ('dfay', 4, Fr(1, 3), Fr(1, 3)), ('dfay', 4, Fr(1, 2), Fr(1, 6)), ('dfay', 4, Fr(2, 3), Fr(1, 6)),
            ('deg', 4, Fr(1, 3))]}


def rel_of(lab):
    if lab[0] == 'dfay':
        return dfay_rel(lab[1], lab[2], lab[3])
    return deg_rel(lab[1], lab[2])


def odd(k):
    return k[0] == 'P' and k[1] % 2 == 1


def reduce(n, sterms):
    W = W_rel(n, sterms)
    rels = [rel_of(lab) for lab in INST[n]]
    keys = sorted({k for r in rels for k in r if odd(k)} | {k for k in W if odd(k)}, key=str)
    M = sp.Matrix([[sp.Rational(r.get(k, 0).numerator, r.get(k, 0).denominator) for r in rels] for k in keys])
    v = sp.Matrix([-sp.Rational(W.get(k, 0).numerator, W.get(k, 0).denominator) for k in keys])
    sol, params = M.gauss_jordan_solve(v)
    assert params.shape[0] == 0
    lam = [Fr(str(sp.Rational(x))) for x in sol]
    R = dict(W)
    for r, l in zip(rels, lam):
        for k, c in r.items():
            add(R, k, l * c)
    assert not any(odd(k) for k in R)
    return W, lam, R


def fnum(c):
    c = Fr(c)
    if c.denominator == 1:
        return '(%d : ℝ)' % c.numerator
    return '((%d : ℝ) / %d)' % (c.numerator, c.denominator)


def stext(k):
    if k[0] == 'P':
        return 'Ht %d %s Z * Ht %d %s Z' % (k[1], PT[k[2]], k[3], PT[k[4]])
    if k[0] == 'L':
        return 'Ht %d %s Z' % (k[1], PT[k[2]])
    if k[0] == 'Q':
        return '%s %d 1 %s Z' % ('qc' if k[1] % 2 == 0 else 'qs', k[1], PT[k[2]])


def etext(d):
    items = sorted(d.items(), key=lambda kv: str(kv[0]))
    return '\n    + '.join('%s * (%s)' % (fnum(c), stext(k)) for k, c in items)


def point_lemmas():
    s = '/-! ### Values at `2/3`, `5/6` and `1/2` by parity -/\n\n'
    names = []
    for (x, y) in ((Fr(5, 6), Fr(1, 6)), (Fr(2, 3), Fr(1, 3))):
        for K in range(1, 7):
            nm = 'Ht_%d_%s' % (K, PTN[x])
            sgn = '' if K % 2 == 0 else '-'
            s += 'theorem %s {Z : ℝ} (hZ : 0 < Z) : Ht %d %s Z = %sHt %d %s Z := by\n' % (nm, K, PT[x], sgn, K, PT[y])
            s += '  have h : Ht %d (1 - %s) Z = (-1) ^ (%d + 1) * Ht %d %s Z := Ht_one_sub %d (by norm_num) (by norm_num) hZ\n' % (
                K, PT[y], K - 1, K, PT[y], K - 1)
            s += '  rw [show (1 : ℝ) - %s = %s by norm_num] at h\n  rw [h]\n  ring\n\n' % (PT[y], PT[x])
            names.append(nm)
        for a in range(0, 6):
            nm = 'qc_%d_%s' % (a, PTN[x])
            s += 'theorem %s (Z : ℝ) : qc %d 1 %s Z = qc %d 1 %s Z := by\n' % (nm, a, PT[x], a, PT[y])
            s += '  have h := qc_one_sub %d 1 %s Z\n  rw [show (1 : ℝ) - %s = %s by norm_num] at h\n  exact h\n\n' % (a, PT[y], PT[y], PT[x])
            names.append(nm)
            nm = 'qs_%d_%s' % (a, PTN[x])
            s += 'theorem %s (Z : ℝ) : qs %d 1 %s Z = -qs %d 1 %s Z := by\n' % (nm, a, PT[x], a, PT[y])
            s += '  have h := qs_one_sub %d 1 %s Z\n  rw [show (1 : ℝ) - %s = %s by norm_num] at h\n  exact h\n\n' % (a, PT[y], PT[y], PT[x])
            names.append(nm)
    for K in (1, 3, 5):
        nm = 'Ht_%d_half' % K
        s += 'theorem %s {Z : ℝ} (hZ : 0 < Z) : Ht %d (1 / 2) Z = 0 := by\n' % (nm, K)
        s += '  have h : Ht %d (1 - 1 / 2) Z = (-1) ^ (%d + 1) * Ht %d (1 / 2) Z := Ht_one_sub %d (by norm_num) (by norm_num) hZ\n' % (
            K, K - 1, K, K - 1)
        s += '  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h\n  norm_num at h\n  linarith\n\n'
        names.append(nm)
    for a in range(0, 6):
        nm = 'qs_%d_half' % a
        s += 'theorem %s (Z : ℝ) : qs %d 1 (1 / 2) Z = 0 := by\n' % (nm, a)
        s += '  have h := qs_one_sub %d 1 (1 / 2) Z\n  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h\n  linarith\n\n' % a
        names.append(nm)
    return s, names


def sum_rw(x1, x2):
    x12 = x1 + x2
    return 'rw [show (%s : ℝ) + %s = %s by norm_num] at h' % (PT[x1][1:-1], PT[x2][1:-1], PT[x12])


def inst_have(i, lab):
    if lab[0] == 'deg':
        return '  have h%d := deg%d (a := %s) (by norm_num) (by norm_num) hZ\n' % (i, lab[1], PT[lab[2]])
    j, x1, x2 = lab[1], lab[2], lab[3]
    s = '  have h%d := dfay_%d (x1 := %s) (x2 := %s) (by norm_num) (by norm_num) (by norm_num) hZ\n' % (i, j, PT[x1], PT[x2])
    s += '  %s\n' % sum_rw(x1, x2).replace('at h', 'at h%d' % i)
    s += '  try simp only [PSIMP] at h%d\n' % i
    return s


def theorem(n, lam, R):
    s = 'set_option maxHeartbeats 1600000 in\n'
    s += '/-- **The Fay reduction of `W%d`** (`Z > 0`). -/\n' % n
    s += 'theorem W%dx_eq {Z : ℝ} (hZ : 0 < Z) : W%dx Z = R%dx Z := by\n' % (n, n, n)
    for i, lab in enumerate(INST[n]):
        s += inst_have(i, lab)
    s += '  unfold W%dx R%dx\n' % (n, n)
    s += '  linear_combination %s\n\n' % ' + '.join('%s * h%d' % (fnum(-l), i) for i, l in enumerate(lam))
    return s


HEAD = r'''import Mathlib
import Tower.C6.DegFay

/-!
# The Gram rung, C3 step 2: the Fay reduction of the odd products at `t = 1/6`

Written by `tools/gen_c3reduce.py`.  At `t = 1/6` the product part `Ψ̃_H(1/6)` contains products of two odd letters (`H̃₁ H̃₃`, `H̃₁ H̃₅`,
`H̃₃ H̃₃` at `1/6`, `1/3`).  Two instances of `dfay_2` (weight 4) and six instances of `dfay_4` with `deg4` at `1/3` (weight 6) rewrite
the sums `W4x`, `W6x` of the products at points in `{1/6, 1/3, 1/2}` as `R4x`, `R6x`: products of even letters, `H̃₆(1/3)` and the
derivative letters `qc_{2,1}`, `qc_{4,1}` (**`W4x_eq`**, **`W6x_eq`**).  Points `2/3`, `5/6` are moved to `1/3`, `1/6` by parity, and the
odd letters vanish at `1/2`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

'''


def main():
    sterms = [(Fr(str(c)), k) for c, k in GP.compute()['Sterms']]
    out = HEAD
    pl, pnames = point_lemmas()
    out += pl
    psimp = ', '.join(('%s hZ' % nm) if nm.startswith('Ht') else nm for nm in pnames)
    names = list(pnames)
    for n in (4, 6):
        W, lam, R = reduce(n, sterms)
        out += '/-- The products of `Ψ̃_H(1/6)` of weight %d at points in `{1/6, 1/3, 1/2}` (odd letters at `1/2` omitted). -/\n' % n
        out += 'noncomputable def W%dx (Z : ℝ) : ℝ :=\n  %s\n\n' % (n, etext(W))
        out += '/-- The reduced form of `W%dx`: no product of two odd letters. -/\n' % n
        out += 'noncomputable def R%dx (Z : ℝ) : ℝ :=\n  %s\n\n' % (n, etext(R))
        out += theorem(n, lam, R).replace('PSIMP', psimp)
        names += ['W%dx' % n, 'R%dx' % n, 'W%dx_eq' % n]
        print('-- n=%d lam=%s' % (n, [str(l) for l in lam]), file=sys.stderr)
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    print('\n'.join(names))


if __name__ == '__main__':
    main()
