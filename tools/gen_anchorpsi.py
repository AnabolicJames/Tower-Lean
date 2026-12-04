"""Writes Tower/C6/AnchorPsiDec.lean: the exact decomposition of Psi^S(1/3 - s) (wave C6-L103)."""
import os
import sys
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_c3integrand as gi

S, PI, Z5, Z7 = sp.symbols('S PI Z5 Z7')
X = sp.symbols('X')
PT = {1: '(1 * (1 / 3 - s))', 2: '(2 * (1 / 3 - s))', 3: '(1 - 3 * s)', 0: '0'}
PTX = {1: sp.Rational(1, 3) - S, 2: 2 * (sp.Rational(1, 3) - S), 3: 1 - 3 * S, 0: sp.Integer(0)}
KAP0 = {2: sp.Rational(-1, 12), 4: sp.Rational(1, 120)}
PTH = {1: ('p1a.le', 'p1b.le'), 2: ('p2a.le', 'p2b.le'), 3: ('p3a.le', 'p3b.le'), 0: ('(le_refl (0 : ℝ))', 'zero_le_one')}
PTS = {1: ('p1a', 'p1b'), 2: ('p2a', 'p2b'), 3: ('p3a', 'p3b')}


def mkpoly(K, n, x):
    k = n + 2 - K
    i = k // 2
    coef = sp.factorial(n) / (2 * sp.factorial(k)) * (-1) ** (i + 1) / 2 ** (K - 1)
    P = coef * sp.bernoulli(k, X)
    zz = Z5 if n == 4 else Z7
    return sp.expand(zz * P.subs(X, x) / PI ** (K - 1))


def decompose():
    terms = gi.psis_terms()
    pq = []
    reg = {}
    soft = {K: sp.Integer(0) for K in range(1, 6)}
    cs = sp.Integer(0)
    splits = []
    mks = set()
    for (c, kind, A, B, a, b, n) in terms:
        c = sp.Rational(c)
        if kind == 'PiT':
            pq.append((c, A, B, a, b, n))
            splits.append(('PiT', A, B, a, b, n))
            for (K, p, M, q) in [(A, a, B, b), (B, b, A, a)]:
                contrib = 2 * c * mkpoly(M, n, PTX[q])
                mks.add((M, n, q))
                if p == 3:
                    soft[K] += contrib
                else:
                    reg[(K, p)] = reg.get((K, p), 0) + contrib
        else:
            pq.append((c, A, B, 0, b, n))
            splits.append(('PiT0', A, B, None, b, n))
            cs += 2 * c * KAP0[A] * mkpoly(B, n, PTX[b])
            mks.add((B, n, b))
            mks.add((A, n, 0))
            contrib = 2 * c * mkpoly(A, n, PTX[0])
            if b == 3:
                soft[B] += contrib
            else:
                reg[(B, b)] = reg.get((B, b), 0) + contrib
    reg = {k: sp.expand(v) for k, v in reg.items()}
    soft = {k: sp.expand(v) for k, v in soft.items()}
    return pq, reg, soft, sp.expand(cs), splits, mks


def lnum(c):
    c = sp.Rational(c)
    return '(%d : ℝ)' % c.p if c.q == 1 else '((%d : ℝ) / %d)' % (c.p, c.q)


def lpoly(expr):
    out = []
    keyed = []
    for t in sp.Add.make_args(sp.expand(expr)):
        if t == 0:
            continue
        c, rest = t.as_coeff_Mul()
        pw = rest.as_powers_dict() if rest != 1 else {}
        for bb in pw:
            assert bb in (S, PI, Z5, Z7), (bb, t)
        keyed.append(((int(pw.get(S, 0)), int(pw.get(Z5, 0)), int(pw.get(Z7, 0)), int(pw.get(PI, 0))), sp.Rational(c)))
    keyed.sort()
    for (es, e5, e7, ep), c in keyed:
        f = [lnum(c)]
        if es:
            f.append('s' if es == 1 else 's ^ %d' % es)
        if e5:
            f.append('zr 5' if e5 == 1 else 'zr 5 ^ %d' % e5)
        if e7:
            f.append('zr 7' if e7 == 1 else 'zr 7 ^ %d' % e7)
        if ep > 0:
            f.append('π' if ep == 1 else 'π ^ %d' % ep)
        txt = ' * '.join(f)
        if ep < 0:
            txt = '%s / π ^ %d' % (txt, -ep)
        out.append(txt)
    return '\n    + '.join(out) if out else '0'


HEAD = '''import Mathlib
import Tower.C6.AnchorBern

/-!
# The anchor, Ψ-side step 6: the exact decomposition of `Ψ^S(1/3 - s)`

Written by `tools/gen_anchorpsi.py`.  At `t = 1/3 - s` the points are `p₁ = 1·(1/3 - s)`, `p₂ = 2·(1/3 - s)`, `p₃ = 1 - 3s` (soft) and `0`
(level 1).  Splitting every `PiT`/`PiT0` (`PiT_split_gen`, `PiT0_split_gen`) and writing every `M` as its polynomial (`MK_poly_K_n`):

**`psiS_anchor_eq`**: `Ψ^S(1/3 - s) = 4·APqS s + ARegS s + Σ_{K=1}^{5} κ_K(1 - 3s)·AQ_K s + ACS s` for `0 < s < 1/3`,

where `APqS` is the `Pq` part, `ARegS` collects the letters `κ_K(p₁), κ_K(p₂)` with polynomial coefficients, `AQ_K` are the polynomial partners of
the soft letters and `ACS` the level-1 `κ⁰` part.
-/

namespace Tower.C6

open Real Filter Topology Set

theorem PiT_split_gen (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : 2 ≤ n) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    PiT A B x y n = 4 * Pq A B x y n + 2 * kap A x * MK B y n + 2 * kap B y * MK A x n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact PiT_split i j m hx0 hx1 hy0 hy1

theorem PiT0_split_gen (A B n : ℕ) (hA : Even A) (hA1 : 1 ≤ A) (hB : 1 ≤ B) (hn : A + 2 ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    PiT0 A B y n = 4 * Pq A B 0 y n + 2 * kap0 A * MK B y n + 2 * kap B y * MK A 0 n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact PiT0_split i j n hA (by omega) hy0 hy1

theorem continuous_Pq_gen (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + B ≤ n) :
    Continuous (fun p : ℝ × ℝ => Pq A B p.1 p.2 n) := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact continuous_Pq i j n (by omega)

theorem continuous_Pq_comp (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + B ≤ n) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun s => Pq A B (f s) (g s) n) := by
  have h := (continuous_Pq_gen A B n hA hB hn).comp (hf.prodMk hg)
  exact h
'''


def main():
    pq, reg, soft, cs, splits, mks = decompose()
    out = [HEAD]
    out.append('/-- The `Pq` part of `Ψ^S(1/3 - s)`. -/\nnoncomputable def APqS (s : ℝ) : ℝ :=\n  ' + '\n  + '.join(
        '%s * Pq %d %d %s %s %d' % (lnum(c), A, B, PT[a], PT[b], n) for (c, A, B, a, b, n) in pq) + '\n')
    keys = sorted(reg)
    out.append('/-- The interior letters `κ_K(p₁)`, `κ_K(p₂)` with their polynomial partners. -/\nnoncomputable def ARegS (s : ℝ) : ℝ :=\n  ' +
               '\n  + '.join('kap %d %s * (%s)' % (K, PT[p], lpoly(reg[(K, p)])) for (K, p) in keys) + '\n')
    for K in range(1, 6):
        out.append('/-- The partner of the soft letter `κ_%d(1 - 3s)`. -/\nnoncomputable def AQ%d (s : ℝ) : ℝ :=\n  %s\n' % (K, K, lpoly(soft[K])))
    out.append('/-- The level-1 `κ⁰` part. -/\nnoncomputable def ACS (s : ℝ) : ℝ :=\n  %s\n' % lpoly(cs))
    pf = ['set_option maxHeartbeats 1600000 in',
          'theorem psiS_anchor_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) :',
          '    PsiS (1 / 3 - s) = 4 * APqS s + ARegS s + kap 1 (1 - 3 * s) * AQ1 s + kap 2 (1 - 3 * s) * AQ2 s',
          '      + kap 3 (1 - 3 * s) * AQ3 s + kap 4 (1 - 3 * s) * AQ4 s + kap 5 (1 - 3 * s) * AQ5 s + ACS s := by',
          '  have p1a : 0 < 1 * (1 / 3 - s) := by linarith',
          '  have p1b : 1 * (1 / 3 - s) < 1 := by linarith',
          '  have p2a : 0 < 2 * (1 / 3 - s) := by linarith',
          '  have p2b : 2 * (1 / 3 - s) < 1 := by linarith',
          '  have p3a : 0 < 1 - 3 * s := by linarith',
          '  have p3b : 1 - 3 * s < 1 := by linarith',
          '  unfold PsiS',
          '  rw [show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring]']
    for (kind, A, B, a, b, n) in splits:
        if kind == 'PiT':
            pf.append('  rw [PiT_split_gen %d %d %d (by norm_num) (by norm_num) (by norm_num) %s %s %s %s]' % (
                A, B, n, PTS[a][0], PTS[a][1], PTS[b][0], PTS[b][1]))
        else:
            pf.append('  rw [PiT0_split_gen %d %d %d (by decide) (by norm_num) (by norm_num) (by norm_num) %s %s]' % (
                A, B, n, PTS[b][0], PTS[b][1]))
    for (M, n, q) in sorted(mks):
        pf.append('  rw [MK_poly_%d_%d %s %s]' % (M, n, PTH[q][0], PTH[q][1]))
    pf += ['  rw [kap0_two, kap0_four]',
           '  unfold APqS ARegS AQ1 AQ2 AQ3 AQ4 AQ5 ACS',
           '  ring']
    out.append('\n'.join(pf) + '\n')
    out.append('end Tower.C6\n')
    open('Tower/C6/AnchorPsiDec.lean', 'w').write('\n'.join(out))
    return pq, reg, soft, cs


if __name__ == '__main__':
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
    pq, reg, soft, cs = main()
    print(len(pq), 'Pq terms;', len(reg), 'interior letters')
    for K in soft:
        print('AQ%d' % K, soft[K])
    print('ACS', cs)
