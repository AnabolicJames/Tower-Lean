"""Writes Tower/C6/AnchorFlat.lean (wave C6-L106): the flat integrand of the anchor at the thirds."""
import os
import re
import sys
from fractions import Fraction as Fr
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_c3integrand as GI
import gen_c3axis as GA
import gen_anchorring as AR
import gen_anchorpsi as ga

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Tower', 'C6', 'AnchorFlat.lean')
Z = GI.Z
Ht, Ht0, kap, kap0, qc, qc0, QS, QN, LTs = GI.Ht, GI.Ht0, GI.kap, GI.kap0, GI.qc, GI.qc0, GI.QS, GI.QN, GI.LTs
XP = {1: '1 / 3', 2: '2 / 3'}
DS3 = (1, 3)


def flat_terms():
    """(coef, lean text, sympy expr) of the flat integrand; soft (3) and level-1 (0) points are level 1, odd letters there drop"""
    out = []
    for (c, A, B, a, b, n) in ga.decompose()[0]:
        c = sp.Rational(c)
        la, lb = a in (0, 3), b in (0, 3)
        if (la and A % 2 == 1) or (lb and B % 2 == 1):
            continue
        if not la and not lb:
            txt = 'PiF %d %d (%s) (%s) %d Z' % (A, B, XP[a], XP[b], n)
            e = Ht(A, XP[a]) * Ht(B, XP[b]) - kap(A, XP[a]) * kap(B, XP[b])
        elif la and not lb:
            txt = 'PiF0 %d %d (%s) %d Z' % (A, B, XP[b], n)
            e = Ht0(A) * Ht(B, XP[b]) - kap0(A) * kap(B, XP[b])
        elif lb and not la:
            txt = 'PiF0 %d %d (%s) %d Z' % (B, A, XP[a], n)
            e = Ht0(B) * Ht(A, XP[a]) - kap0(B) * kap(A, XP[a])
        else:
            txt = '(Z ^ %d * (Ht0 %d Z * Ht0 %d Z - kap0 %d * kap0 %d))' % (n, A, B, A, B)
            e = Ht0(A) * Ht0(B) - kap0(A) * kap0(B)
        out.append((c, txt, sp.expand(c * Z ** n * e), (A, B, a, b, n)))
    return out


def hyps(W, solved):
    H = []
    for K in range(1, 7):
        s = (-1) ** K
        H.append(('p%d' % K, None, 'Ht_%d_twothirds hZ' % K, Ht(K, '2 / 3') - s * Ht(K, '1 / 3'), 'lin', Ht(K, '2 / 3'), None))
    t13, t23 = '1 / 3', '1 / 3'
    H.append(('f13', None, 'fay_third_13 hZ', Ht(1, t13) * Ht(3, t13) + qc(2, 1, t13) + Ht(2, t13) ** 2 / 2, 'match', 'odd', None))
    H.append(('f33', None, 'fay_third_33 hZ', Ht(3, t13) ** 2 - 4 * Ht(2, t13) * Ht(4, t13) + Ht(6, t13) / 3 - 2 * qc(4, 1, t13),
              'match', 'odd', None))
    H.append(('f15', None, 'fay_third_15 hZ', Ht(1, t13) * Ht(5, t13) + 8 * Ht(2, t13) * Ht(4, t13) - Ht(6, t13) / 2 + 4 * qc(4, 1, t13),
              'match', 'odd', None))
    H.append(('hL2third', None, 'LT2third_eq hZ', 24 * Ht(2, t13) - LTs('LT2third'), 'lin', Ht(2, t13), None))
    H.append(('hL4third', None, 'LF4third_eq hZ', 240 * Ht(4, t13) - LTs('LF4third'), 'lin', Ht(4, t13), None))
    H.append(('hL2zero', None, 'LT2zero_eq hZ', 24 * Ht0(2) - LTs('LT2zero'), 'lin', Ht0(2), None))
    H.append(('hL4zero', None, 'LF4zero_eq hZ', 240 * Ht0(4) - LTs('LF4zero'), 'lin', Ht0(4), None))
    for n in (4, 6):
        D, Sc, N, terms, basis, coef, mu = solved[n]
        q = sum(c * LTs(AR.R.ltext(*a)) * LTs(AR.R.ltext(*b)) for c, a, b in terms)
        rhs = 0
        for c, (nm, _) in zip(coef, basis):
            if c == 0:
                continue
            cc = int(c * N)
            if nm.startswith('theta'):
                K, d = int(nm[7]), int(nm[9])
                rhs += cc * ((-24 * d) * QN(1, d) if K == 2 else (240 * d) * QN(3, d))
            else:
                K, d = int(nm[1]), int(nm[3])
                rhs += cc * (1 + {4: 240, 6: -504}[K] * QS({4: 3, 6: 5}[K], d))
        H.append(('hQA%d' % n, None, 'QA%d_axis hZ' % n, sp.expand(N * q - rhs), 'match', 'LT', 'QA%dR' % n))
    H.append(('hH6', 'Ht 6 (1 / 3) Z = 2 * qc 5 0 (1 / 3) Z + kap 6 (1 / 3)', 'Ht6_third_eq Z',
              Ht(6, t13) - 2 * qc(5, 0, t13) - kap(6, t13), 'lin', Ht(6, t13), None))
    for a, b in ((2, 1), (4, 1), (5, 0)):
        H.append(('hq%d%d' % (a, b), None, 'qc_third %d %d hZ' % (a, b),
                  qc(a, b, t13) - (3 ** (a + 1) * qc0(a, b, 3) - qc0(a, b, 1)) / 2, 'lin', qc(a, b, t13), None))
    for d in DS3:
        pos = 'hZ' if d == 1 else '(by linarith : (0 : ℝ) < %d * Z)' % d
        H.append(('c21_%d' % d, '%s = %s' % (GI.LEAN[qc0(2, 1, d)], GI.LEAN[QN(1, d)]), 'qc_one_zero 1 %s' % pos,
                  qc0(2, 1, d) - QN(1, d), 'lin', qc0(2, 1, d), None))
        H.append(('c41_%d' % d, '%s = %s' % (GI.LEAN[qc0(4, 1, d)], GI.LEAN[QN(3, d)]), 'qc_one_zero 3 %s' % pos,
                  qc0(4, 1, d) - QN(3, d), 'lin', qc0(4, 1, d), None))
        H.append(('c50_%d' % d, None, 'qc_zero_sig 5 %s' % pos, qc0(5, 0, d) - QS(5, d), 'lin', qc0(5, 0, d), None))
    for x, tag in (('2 / 3', 'w'), ('1 / 3', 't')):
        k1 = kap(1, x)
        k = {K: kap(K, x) for K in range(1, 7)}
        rel = {2: -sp.Rational(1, 4) - k1 * k1, 3: 2 * k1 * k[2], 4: 2 * k[2] * k[2] - 2 * k1 * k[3],
               5: 6 * k[2] * k[3] + 2 * k1 * k[4], 6: -6 * k[3] * k[3] + 8 * k[2] * k[4] - 2 * k1 * k[5]}
        for K in (6, 5, 4, 3, 2):
            H.append(('k%d%s' % (K, tag), None, None, k[K] - rel[K], 'lin', k[K], None))
        if tag == 'w':
            H.append(('k23', None, 'kap_one_twothirds', kap(1, '2 / 3') + kap(1, '1 / 3'), 'lin', kap(1, '2 / 3'), None))
    H.append(('k3sq', None, 'kap1_third_sq', kap(1, '1 / 3') ** 2 - sp.Rational(1, 12), 'quad', kap(1, '1 / 3'), None))
    H.append(('k02', None, 'kap0_two', kap0(2) + sp.Rational(1, 12), 'lin', kap0(2), None))
    H.append(('k04', None, 'kap0_four', kap0(4) - sp.Rational(1, 120), 'lin', kap0(4), None))
    return H


HEAD = r'''import Mathlib
import Tower.C6.AnchorRing
import Tower.C6.C3Integrand
import Tower.C6.AnchorCot

/-!
# The anchor, Ψ-side constant step 2: the flat integrand at the thirds

Written by `tools/gen_anchorflat.py`.  The flat integrand `AFlat` is the completed integrand of the `Pq` part of `Ψ^S(1/3 - s)` at `s = 0`:
the `PiF` at the points `1/3, 2/3`, the `PiF0` (level-1 letter first) where one point is soft, `Z^n (H̃⁰H̃⁰ - κ⁰κ⁰)` where both are, and
the soft odd letters dropped.  Parity moves `2/3` to `1/3`; **`fay_third_13`**, **`fay_third_33`**, **`fay_third_15`** remove the odd
products at `1/3`; the even products are `QA4`, `QA6` on the axis (**`QA4_axis`**, **`QA6_axis`**).  **`aflat_integrand`**:
`AFlat Z = Z⁴ JA4 Z + Z⁶ JA6 Z`, `JA4` in `Σσ₃(n)e^{-2πndZ}, Σnσ₁(n)e^{-2πndZ}`, `JA6` in `Σσ₅, Σnσ₃` (`d = 1, 3`): no constants, no cusp form.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

/-- **`H̃₁H̃₃` at `1/3`** (`dfay_2` at `(1/3, 1/3)`). -/
theorem fay_third_13 {Z : ℝ} (hZ : 0 < Z) :
    Ht 1 (1 / 3) Z * Ht 3 (1 / 3) Z = -qc 2 1 (1 / 3) Z - Ht 2 (1 / 3) Z ^ 2 / 2 := by
  have h := dfay_2 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    qc_2_twothirds] at h
  linear_combination (1 / 4 : ℝ) * h

/-- **`H̃₃²` at `1/3`** (`dfay_4` at `(1/3, 1/3)` and `deg4`). -/
theorem fay_third_33 {Z : ℝ} (hZ : 0 < Z) :
    Ht 3 (1 / 3) Z ^ 2 = 4 * (Ht 2 (1 / 3) Z * Ht 4 (1 / 3) Z) - Ht 6 (1 / 3) Z / 3 + 2 * qc 4 1 (1 / 3) Z := by
  have h4 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    Ht_4_twothirds hZ, Ht_5_twothirds hZ, qc_4_twothirds] at h4
  have hd := deg4 (a := (1 / 3)) (by norm_num) (by norm_num) hZ
  linear_combination (-1 / 6 : ℝ) * h4 + (1 / 3 : ℝ) * hd

/-- **`H̃₁H̃₅` at `1/3`** (`dfay_4` at `(1/3, 1/3)` and `deg4`). -/
theorem fay_third_15 {Z : ℝ} (hZ : 0 < Z) :
    Ht 1 (1 / 3) Z * Ht 5 (1 / 3) Z = -8 * (Ht 2 (1 / 3) Z * Ht 4 (1 / 3) Z) + Ht 6 (1 / 3) Z / 2 - 4 * qc 4 1 (1 / 3) Z := by
  have h4 := dfay_4 (x1 := (1 / 3)) (x2 := (1 / 3)) (by norm_num) (by norm_num) (by norm_num) hZ
  rw [show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num, Ht_1_twothirds hZ, Ht_2_twothirds hZ, Ht_3_twothirds hZ,
    Ht_4_twothirds hZ, Ht_5_twothirds hZ, qc_4_twothirds] at h4
  have hd := deg4 (a := (1 / 3)) (by norm_num) (by norm_num) hZ
  linear_combination (1 / 2 : ℝ) * h4 + (-1 / 2 : ℝ) * hd

theorem kap_one_twothirds : kap 1 (2 / 3) = -kap 1 (1 / 3) := by
  have h := kap_one_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  exact h

'''


def axis_part(solved):
    out = '/-! ## `QA4`, `QA6` on the axis -/\n\n'
    for n in (4, 6):
        D, S, N, terms, basis, coef, mu = solved[n]
        qt = GA.q_tree(terms)
        ser, mir, pf = GA.render(qt)
        out += '/-- `QA%d` at `q = e^{-2πy}`. -/\nnoncomputable def QA%dR (y : ℝ) : ℝ :=\n  %s\n\n' % (n, n, mir)
        out += 'open Tower.RV6 in\ntheorem ev_QA%d {y : ℝ} (hy : 0 < y) : Ev y QA%d (QA%dR y) := by\n  unfold QA%d QA%dR\n  exact %s\n\n' % (n, n, n, n, n, pf)
        rt = GA.rhs_tree(N, basis, coef)
        rser, rmir, rpf = GA.render(rt)
        out += 'set_option maxHeartbeats 1000000 in\nopen Tower.RV6 in\n'
        out += '/-- **`QA%d_eq` on the axis.** -/\n' % n
        out += 'theorem QA%d_axis {y : ℝ} (hy : 0 < y) :\n    %d * QA%dR y = %s := by\n' % (n, N, n, rmir)
        out += '  have h1 : Ev y ((%d : PowerSeries ℝ) * QA%d) (%d * QA%dR y) := Ev.cmul %d (by simp only [map_ofNat]) (ev_QA%d hy)\n' % (
            N, n, N, n, N, n)
        out += '  have h2 : Ev y (%s) (%s) :=\n    %s\n' % (rser, rmir, rpf)
        out += '  rw [QA%d_eq] at h1\n  exact h1.2.symm.trans h2.2\n\n' % n
        lean = open(os.path.join(os.path.dirname(OUT), 'AnchorRing.lean')).read()
        m = re.search(r'theorem QA%d_eq : \(%d : PowerSeries ℝ\) \* QA%d = (.*?) := by' % (n, N, n), lean)
        GA.check_roundtrip(rt, m.group(1))
    return out


def main():
    W = AR.flat()
    solved = {n: AR.solve(n, W[n]) for n in (4, 6)}
    terms = flat_terms()
    P = sp.expand(sum(e for _, _, e, _ in terms))
    H = hyps(W, solved)
    E, mu = GI.reduce_all(P, H)
    pe = sp.Poly(E, Z)
    J = {}
    for (k,), c in pe.terms():
        J[k] = sp.expand(c)
    assert set(J) <= {4, 6}, J.keys()
    for k in J:
        assert all(m != (0,) * len(sp.Poly(J[k], *sorted(J[k].free_symbols, key=str)).gens)
                   for m in sp.Poly(J[k], *sorted(J[k].free_symbols, key=str)).monoms()), ('constant', k)
        allowed = {QS(3, d) for d in DS3} | {QN(1, d) for d in DS3} if k == 4 else {QS(5, d) for d in DS3} | {QN(3, d) for d in DS3}
        assert J[k].free_symbols <= allowed, (k, J[k].free_symbols - allowed)
    out = HEAD + axis_part(solved)
    out += '/-! ## The flat integrand -/\n\n/-- The flat integrand of the anchor at the thirds. -/\nnoncomputable def AFlat (Z : ℝ) : ℝ :=\n  '
    out += '\n    + '.join('%s * %s' % (('(%d : ℝ)' % c.p) if c.q == 1 else ('((%d : ℝ) / %d)' % (c.p, c.q)), t) for c, t, _, _ in terms) + '\n\n'
    for k in (4, 6):
        out += '/-- The weight-%d part of the flat integrand, divided by `Z^%d`. -/\nnoncomputable def JA%d (Z : ℝ) : ℝ :=\n  %s\n\n' % (
            k, k, k, GI.lean_poly(J[k]))
    pf = 'set_option maxHeartbeats 8000000 in\n'
    pf += '/-- **The flat integrand of the anchor**: `AFlat Z = Z⁴ JA4 Z + Z⁶ JA6 Z`. -/\n'
    pf += 'theorem aflat_integrand {Z : ℝ} (hZ : 0 < Z) : AFlat Z = Z ^ 4 * JA4 Z + Z ^ 6 * JA6 Z := by\n'
    pf += '  obtain ⟨k2t, k3t, k4t, k5t, k6t⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)\n'
    pf += '  obtain ⟨k2w, k3w, k4w, k5w, k6w⟩ := kap_solved (a := (2 / 3)) (by norm_num) (by norm_num)\n'
    for name, st, prf, h, mode, v, extra in H:
        if prf is None:
            continue
        pf += ('  have %s := %s\n' % (name, prf)) if st is None else ('  have %s : %s := %s\n' % (name, st, prf))
        if extra and isinstance(extra, str):
            pf += '  unfold %s at %s\n' % (extra, name)
    pf += '  unfold AFlat PiF PiF0 JA4 JA6\n'
    parts = ['(%s) * %s' % (GI.lean_poly(mu[name]), name) for name, st, prf, h, mode, v, extra in H if name in mu and mu[name] != 0]
    pf += '  linear_combination %s\n\n' % '\n    + '.join(parts)
    out += pf + 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    return terms, J, mu, H


if __name__ == '__main__':
    terms, J, mu, H = main()
    print(len(terms), 'flat terms')
    for k in J:
        print('J%d =' % k, J[k])
