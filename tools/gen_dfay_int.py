#!/usr/bin/env python3
"""Writes Tower/C6/DFayInt.lean (step 13, part 3 of the Gram rung): the integrated identities dFAY_(0,j).

For odd j and n = j + 1 (the Z-power of the products of weight j + 2), with x12 = x1 + x2, 0 < x1, 0 < x2, x12 < 1:

    PiT 1 (j+1) x1 x2 n - sum_b C(j,b) PiT (j-b+1) (b+1) x12 x2 n - PiT (j+1) 1 x12 x1 n = int_0^inf Z^n 2 (qs j 1 x12 Z + qs j 1 x2 Z) dZ.

Pointwise this is Z^n (dfay_j - dfayK_j) (the kappa-kappa parts of the completed products cancel); the integral of the left side is
split by int_lin (integrableOn_PiF, n >= 2).  The coefficients are those of tools/gen_dfay.py.

usage: python3 tools/gen_dfay_int.py  (from the repository root)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_dfay  # noqa: E402

OUT = 'Tower/C6/DFayInt.lean'
CASES = [(1, 2), (3, 4), (5, 6)]


def num(c):
    return str(c) if c >= 0 else '(%d)' % c


def terms(j, n):
    """[(coefficient, A, B, x, y)] of the left side"""
    cs, r, kind = gen_dfay.stage(j)
    assert kind == 's' and r == 2
    out = [(1, 1, j + 1, 'x1', 'x2')]
    out += [(-c, j - b + 1, b + 1, '(x1 + x2)', 'x2') for b, c in enumerate(cs)]
    out += [(-1, j + 1, 1, '(x1 + x2)', 'x1')]
    return out


def theorem(j, n):
    T = terms(j, n)
    lhs = ' + '.join('%s * PiT %d %d %s %s %d' % (num(c), A, B, x, y, n) for (c, A, B, x, y) in T)
    rhs = '∫ Z in Ioi (0 : ℝ), Z ^ %d * (2 * (qs %d 1 (x1 + x2) Z + qs %d 1 x2 Z))' % (n, j, j)
    s = '/-- **The integrated dFAY_(0,%d)** (`Z`-power %d). -/\n' % (j, n)
    s += 'theorem intfay_%d_%d {x1 x2 : ℝ} (hx1 : 0 < x1) (hx2 : 0 < x2) (h12 : x1 + x2 < 1) :\n' % (j, n)
    s += '    %s\n      = %s := by\n' % (lhs, rhs)
    s += '  have hx1\' : x1 < 1 := by linarith\n'
    s += '  have hx2\' : x2 < 1 := by linarith\n'
    s += '  have h12\' : 0 < x1 + x2 := by linarith\n'
    hyp = {'x1': ('hx1', "hx1'"), 'x2': ('hx2', "hx2'"), '(x1 + x2)': ("h12'", 'h12')}
    for k, (c, A, B, x, y) in enumerate(T):
        s += '  have I%d : IntegrableOn (PiF %d %d %s %s %d) (Ioi 0) :=\n' % (k + 1, A, B, x, y, n)
        s += '    integrableOn_PiF %d %d %d %s %s %s %s\n' % (A - 1, B - 1, n - 2, hyp[x][0], hyp[x][1], hyp[y][0], hyp[y][1])
    chain = '%s * PiF %d %d %s %s %d Z' % (num(T[0][0]), T[0][1], T[0][2], T[0][3], T[0][4], n)
    s += '  have J1 : IntegrableOn (fun Z => %s) (Ioi 0) := Integrable.const_mul I1 %s\n' % (chain, num(T[0][0]))
    for k in range(1, len(T)):
        c, A, B, x, y = T[k]
        chain = '%s + %s * PiF %d %d %s %s %d Z' % (chain, num(c), A, B, x, y, n)
        s += '  have J%d : IntegrableOn (fun Z => %s) (Ioi 0) :=\n    int_lin_on %s J%d I%d\n' % (k + 1, chain, num(c), k, k + 1)
    s += '  have hL : ∫ Z in Ioi (0 : ℝ), (%s)\n      = %s := by\n' % (chain, lhs)
    rws = ', '.join('int_lin %s J%d I%d' % (num(T[k][0]), k, k + 1) for k in range(len(T) - 1, 0, -1))
    s += '    rw [%s, integral_const_mul]\n' % rws
    s += '    rfl\n'
    s += '  have hP : ∫ Z in Ioi (0 : ℝ), (%s) = %s := by\n' % (chain, rhs)
    s += '    refine setIntegral_congr_fun measurableSet_Ioi (fun Z hZ => ?_)\n'
    s += '    have d := dfay_%d hx1 hx2 h12 hZ\n' % j
    s += '    have k := dfayK_%d hx1 hx2 h12\n' % j
    s += '    beta_reduce\n'
    s += '    unfold PiF\n'
    s += '    linear_combination Z ^ %d * d - Z ^ %d * k\n' % (n, n)
    s += '  rw [← hL]\n'
    s += '  exact hP\n'
    return s


HEADER = '''import Mathlib
import Tower.C6.PiDeriv0

/-!
# The Gram rung, step 13 (part 3): the integrated `dFAY_{0,j}`

Written by `tools/gen_dfay_int.py`.  For odd `j` and `n = j + 1`, `x₁₂ = x₁ + x₂`, `0 < x₁, x₂`, `x₁₂ < 1`:

`Π̃(1, x₁; j+1, x₂) - Σ_b C(j,b) Π̃(j-b+1, x₁₂; b+1, x₂) - Π̃(j+1, x₁₂; 1, x₁) = ∫₀^∞ Z^n · 2 (qs_{j,1}(x₁₂) + qs_{j,1}(x₂)) dZ`

(`intfay_j_n`): pointwise `Z^n (dfay_j - dfayK_j)`, the `κκ` parts of the completed products cancelling; the left side is split
with `int_lin` (each completed product is integrable, `integrableOn_PiF`).  These are the Fay columns `dFAY_{0,3}`, `dFAY_{0,5}` of
the matching (and `dFAY_{0,1}`).
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem int_lin {f g : ℝ → ℝ} (c : ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ Z in Ioi (0 : ℝ), (f Z + c * g Z) = (∫ Z in Ioi (0 : ℝ), f Z) + c * ∫ Z in Ioi (0 : ℝ), g Z := by
  rw [integral_add hf (Integrable.const_mul hg c), integral_const_mul]

theorem int_lin_on {f g : ℝ → ℝ} (c : ℝ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun Z => f Z + c * g Z) (Ioi 0) :=
  Integrable.add (ε' := ℝ) hf (Integrable.const_mul hg c)

'''


def main():
    out = HEADER
    for (j, n) in CASES:
        out += theorem(j, n) + '\n'
    out += 'end Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes' % (OUT, out.count('\n'), len(out.encode())))


if __name__ == '__main__':
    main()
