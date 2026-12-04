"""Writes Tower/C6/AnchorBern.lean: Bernoulli polynomials B_3..B_7 and the M partners of Psi^S as polynomials (wave C6-L102)."""
import sympy as sp
import os

x = sp.symbols('x')
BQ = {2: '1 / 6', 3: '0', 4: '-1 / 30', 5: '0', 6: '1 / 42', 7: '0'}
NAME = {2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six', 7: 'seven'}
PAIRS = [(1, 4), (2, 4), (3, 4), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)]


def num(c):
    c = sp.Rational(c)
    return '(%d : ℝ)' % c.p if c.q == 1 else '((%d : ℝ) / %d)' % (c.p, c.q)


def poly(P):
    P = sp.Poly(sp.expand(P), x)
    out = []
    for (e,), c in sorted(zip(P.monoms(), P.coeffs()), reverse=True):
        out.append(num(c) if e == 0 else ('%s * x' % num(c) if e == 1 else '%s * x ^ %d' % (num(c), e)))
    return ' + '.join(out)


def bern_lemmas():
    out = []
    for k in range(2, 8):
        if k in (3, 5, 7):
            pf = '  exact bernoulli_eq_zero_of_odd (by decide) (by norm_num)'
        else:
            pf = "  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_%s]" % NAME[k]
        out.append('theorem bernoulli_%s_q : bernoulli %d = %s := by\n%s\n' % (NAME[k], k, BQ[k], pf))
    for k in range(3, 8):
        B = sp.expand(sp.bernoulli(k, x))
        chs = ['  have c%d : Nat.choose %d %d = %d := by decide' % (i, k, i, sp.binomial(k, i)) for i in range(k + 1)]
        simps = ', '.join(['bernoulliFun', 'Polynomial.bernoulli_def', 'Finset.sum_range_succ', 'Finset.sum_range_zero',
                           'bernoulli_zero', 'bernoulli_one'] + ['bernoulli_%s_q' % NAME[j] for j in range(2, k + 1)] +
                          ['c%d' % i for i in range(k + 1)])
        out.append(('theorem bernoulliFun_%s_poly (x : ℝ) : bernoulliFun %d x = %s := by\n%s\n'
                    '  first\n'
                    '    | (norm_num [%s]; ring1)\n'
                    '    | (norm_num [%s]; done)\n'
                    '    | (simp [%s]; push_cast; ring1)\n') % (NAME[k], k, poly(B), '\n'.join(chs), simps, simps, simps))
    return out


FCS = '''theorem fC_four {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 4 x = -((2 * π) ^ 4 / 48 * bernoulliFun 4 x) := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 4)
      ((-1) ^ (2 + 1) * (2 * π) ^ 4 / 2 / ((Nat.factorial 4 : ℕ) : ℝ) * bernoulliFun 4 x) :=
    hasSum_fC_even (i := 2) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fC_six {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fC 6 x = (2 * π) ^ 6 / 1440 * bernoulliFun 6 x := by
  have h : HasSum (fun m : ℕ => Real.cos (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 6)
      ((-1) ^ (3 + 1) * (2 * π) ^ 6 / 2 / ((Nat.factorial 6 : ℕ) : ℝ) * bernoulliFun 6 x) :=
    hasSum_fC_even (i := 3) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  unfold fC
  rw [h.tsum_eq, hf]
  ring

theorem fS_seven {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : fS 7 x = (2 * π) ^ 7 / 10080 * bernoulliFun 7 x := by
  have h : HasSum (fun m : ℕ => Real.sin (2 * π * ((m : ℝ) + 1) * x) / ((m : ℝ) + 1) ^ 7)
      ((-1) ^ (3 + 1) * (2 * π) ^ 7 / 2 / ((Nat.factorial 7 : ℕ) : ℝ) * bernoulliFun 7 x) :=
    hasSum_fS_odd (i := 3) (by norm_num) hx0 hx1
  have hf : ((Nat.factorial 7 : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  unfold fS
  rw [h.tsum_eq, hf]
  ring
'''

TLEM = {3: 'fS_three', 4: 'fC_four', 5: 'fS_five', 6: 'fC_six', 7: 'fS_seven'}


def mk_lemmas():
    out = []
    for K, n in PAIRS:
        k = n + 2 - K
        i = k // 2
        coef = sp.factorial(n) / (2 * sp.factorial(k)) * (-1) ** (i + 1) / 2 ** (K - 1)
        P = sp.expand(coef * sp.bernoulli(k, x))
        rhs = 'zr %d * (%s)' % (n + 1, poly(P)) + ('' if K == 1 else ' / π ^ %d' % (K - 1))
        even = K % 2 == 0
        mk = ('MK_even (K := %d) (n := %d) (by decide)' if even else 'MK_odd (K := %d) (n := %d) (by decide)') % (K, n)
        out.append(('theorem MK_poly_%d_%d {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :\n'
                    '    MK %d x %d = %s := by\n'
                    '  rw [%s (by norm_num) (by norm_num) x]\n'
                    '  rw [show (%d + 2 - %d : ℕ) = %d from rfl, show (%d + 1 : ℕ) = %d from rfl, %s hx0 hx1,\n'
                    '    bernoulliFun_%s_poly]\n'
                    '  have hf : ((Nat.factorial %d : ℕ) : ℝ) = %d := by norm_num [Nat.factorial]\n'
                    '  rw [hf]\n'
                    '  have hp : π ≠ 0 := Real.pi_ne_zero\n'
                    '  first\n'
                    '    | (field_simp; ring1)\n'
                    '    | (field_simp; done)\n'
                    '    | ring1\n') % (K, n, K, n, rhs, mk, n, K, k, n, n + 1, TLEM[k], NAME[k], n, sp.factorial(n)))
    return out


HEAD = '''import Mathlib
import Tower.C6.AnchorKap
import Tower.C6.WordClosed
import Tower.C6.GeomPow

/-!
# The anchor, Ψ-side step 5: the `M` partners of `Ψ^S` as polynomials

Written by `tools/gen_anchorbern.py`.  Every `M` of `Ψ^S` is `MK K y n` with `(K, n)` among `(1,4), (2,4), (3,4), (1,6), …, (5,6)`, and its
Clausen index `n + 2 - K` has Bernoulli parity, so on `[0, 1]` it is `ζ(n+1)/π^{K-1}` times a rational polynomial (**`MK_poly_K_n`**), from the
explicit Bernoulli polynomials **`bernoulliFun_k_poly`** (`k = 3..7`) and the Fourier series `fC_four`, `fC_six`, `fS_seven`.
-/

namespace Tower.C6

open Real
'''


def main():
    out = [HEAD] + bern_lemmas() + [FCS] + mk_lemmas() + ['end Tower.C6\n']
    open('Tower/C6/AnchorBern.lean', 'w').write('\n'.join(out))


if __name__ == '__main__':
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
    main()
