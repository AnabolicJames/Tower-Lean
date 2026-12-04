"""Writes Tower/C6/AnchorPsiC0.lean (wave C6-L108): the Psi-side constant of the anchor in closed form."""
import os
import sys
import io
import contextlib
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import gen_anchorflatint as FI
    import gen_anchorlim as GL
    import gen_anchorpsi as ga
    import gen_c3mellin as GM

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Tower', 'C6', 'AnchorPsiC0.lean')
PI, Z5, Z7 = ga.PI, ga.Z5, ga.Z7
Z3 = sp.Symbol('Z3')
XR = {1: sp.Rational(1, 3), 2: sp.Rational(2, 3), 0: sp.Integer(0)}
KS = {(K, t): sp.Symbol('k%d%s' % (K, t)) for K in range(1, 7) for t in 'tw'}
K0 = {2: sp.Symbol('k02s'), 4: sp.Symbol('k04s')}
LEANK = {}
for (K, t), v in KS.items():
    LEANK[v] = 'kap %d (%s)' % (K, '1 / 3' if t == 't' else '2 / 3')
for K, v in K0.items():
    LEANK[v] = 'kap0 %d' % K
ZETA = {2: PI ** 2 / 6, 3: Z3, 4: PI ** 4 / 90, 5: Z5, 6: PI ** 6 / 945, 7: Z7}


def kap_sym(K, p):
    return KS[(K, 't' if p == 1 else 'w')]


def model():
    with contextlib.redirect_stdout(io.StringIO()):
        ks, dropped, at = FI.main()
        pq, reg, soft, cs, sing, g0, R = GL.split()
    # int AFlat
    flat = 0
    for c, kind, k, n, d in at:
        r, zs = GM.atom_value(kind, k, n, d)
        flat += sp.Rational(c) * r / PI ** (n + 1) * ZETA[zs[0]] * ZETA[zs[1]]
    # K
    Kt = 0
    mks = set()
    for c, kind, A, B, a, b, n in ks:
        c = sp.Rational(c)
        if kind == 'PiT':
            Kt += c * (2 * kap_sym(A, a) * ga.mkpoly(B, n, XR[b]) + 2 * kap_sym(B, b) * ga.mkpoly(A, n, XR[a]))
            mks |= {(B, n, b), (A, n, a)}
        elif kind == 'PiT0':
            Kt += c * (2 * K0[A] * ga.mkpoly(B, n, XR[b]) + 2 * kap_sym(B, b) * ga.mkpoly(A, n, 0))
            mks |= {(B, n, b), (A, n, 0)}
        elif kind == 'PiT0s':
            Kt += c * (2 * K0[B] * ga.mkpoly(A, n, XR[a]) + 2 * kap_sym(A, a) * ga.mkpoly(B, n, 0))
            mks |= {(A, n, a), (B, n, 0)}
        else:
            Kt += c * (2 * K0[A] * ga.mkpoly(B, n, 0) + 2 * K0[B] * ga.mkpoly(A, n, 0))
            mks |= {(B, n, 0), (A, n, 0)}
    regv = sum(kap_sym(K, p) * e.subs(ga.S, 0) for (K, p), e in reg.items())
    lhs = flat - Kt + regv + cs.subs(ga.S, 0) + g0
    rhs = 8 * PI ** 2 * (sp.Rational(2816, 21) * Z3 / PI ** 3 - 48 * Z5 / PI ** 5 - sp.Rational(37072, 45) * Z7 / PI ** 7)
    return sp.expand(lhs - rhs), mks


def hyps():
    H = []
    for t, x in (('w', '2 / 3'), ('t', '1 / 3')):
        k = {K: KS[(K, t)] for K in range(1, 7)}
        rel = {2: -sp.Rational(1, 4) - k[1] * k[1], 3: 2 * k[1] * k[2], 4: 2 * k[2] * k[2] - 2 * k[1] * k[3],
               5: 6 * k[2] * k[3] + 2 * k[1] * k[4]}
        for K in (5, 4, 3, 2):
            H.append(('k%d%s' % (K, t), k[K] - rel[K], 'lin', k[K]))
        if t == 'w':
            H.append(('k23', KS[(1, 'w')] + KS[(1, 't')], 'lin', KS[(1, 'w')]))
    H.append(('k3sq', KS[(1, 't')] ** 2 - sp.Rational(1, 12), 'quad', KS[(1, 't')]))
    H.append(('k02', K0[2] + sp.Rational(1, 12), 'lin', K0[2]))
    H.append(('k04', K0[4] - sp.Rational(1, 120), 'lin', K0[4]))
    return H


def reduce_all(E, H):
    mu = {}
    E = sp.expand(E)
    for name, h, mode, v in H:
        floor = 0 if mode == 'lin' else 1
        ch = sp.Poly(h, v).coeff_monomial(v ** (1 if mode == 'lin' else 2))
        while True:
            pe = sp.Poly(E, v)
            if pe.degree() <= floor:
                break
            deg = pe.degree()
            lc = pe.coeff_monomial(v ** deg)
            m = sp.expand(lc * v ** (deg - (1 if mode == 'lin' else 2)) / ch)
            mu[name] = sp.expand(mu.get(name, 0) + m)
            E = sp.expand(E - m * h)
    return E, mu




def lean_expr(e):
    """a polynomial in the kappa symbols, Z3, Z5, Z7 with coefficients in Q[π^±1], as Lean text"""
    e = sp.expand(e)
    if e == 0:
        return '0'
    out = []
    for t in sp.Add.make_args(e):
        c, rest = t.as_coeff_Mul()
        c = sp.Rational(c)
        pw = rest.as_powers_dict() if rest != 1 else {}
        f = ['(%d : ℝ)' % c.p if c.q == 1 else '((%d : ℝ) / %d)' % (c.p, c.q)]
        ep = 0
        for b, k in sorted(pw.items(), key=lambda kv: str(kv[0])):
            k = int(k)
            if b == PI:
                ep = k
                continue
            nm = LEANK.get(b) or {Z3: 'zr 3', Z5: 'zr 5', Z7: 'zr 7'}[b]
            f.append('(%s)' % nm if k == 1 else '(%s) ^ %d' % (nm, k))
        if ep > 0:
            f.append('π ^ %d' % ep)
        txt = ' * '.join(f)
        if ep < 0:
            txt = '%s / π ^ %d' % (txt, -ep)
        out.append(txt)
    return ' + '.join(out)


HEAD = r'''import Mathlib
import Tower.C6.AnchorFlatInt

/-!
# The anchor, Ψ-side constant step 4: `c₀(Ψ_H)` in closed form

Written by `tools/gen_anchorc0.py`.  With `apqs_zero_eq`, `aflat_value`, the `M` polynomials at `1/3, 2/3, 0` and the relations of the
letters (`kap_solved` at `1/3`, `2/3`, `κ₁(2/3) = -κ₁(1/3)`, `κ₁(1/3)² = 1/12`, `κ⁰₂`, `κ⁰₄`) the constant of `psiS_anchor_lim` is
**`psiS_anchor_c0`**: `8π²·c₀`, `c₀ = (2816/21) ζ(3)/π³ - 48 ζ(5)/π⁵ - (37072/45) ζ(7)/π⁷` (the odd letters at the thirds cancel), and
**`psiH_anchor_lim`**: `Ψ_H(1/3 - s) - ASing(s)/(8π²) → c₀` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

'''


def main():
    E, mks = model()
    H = hyps()
    E2, mu = reduce_all(E, H)
    assert sp.simplify(E2) == 0
    XT = {1: '1 / 3', 2: '2 / 3', 0: '0'}
    s = HEAD
    s += 'set_option maxHeartbeats 16000000 in\n/-- **The Ψ-side constant of the anchor.** -/\ntheorem psiS_anchor_c0 :\n'
    s += '    4 * APqS 0 + ARegS 0 + ACS 0 + Ag0\n'
    s += '      = 8 * π ^ 2 * (2816 / 21 * zr 3 / π ^ 3 - 48 * zr 5 / π ^ 5 - 37072 / 45 * zr 7 / π ^ 7) := by\n'
    s += '  obtain ⟨k2t, k3t, k4t, k5t, -⟩ := kap_solved (a := (1 / 3)) (by norm_num) (by norm_num)\n'
    s += '  obtain ⟨k2w, k3w, k4w, k5w, -⟩ := kap_solved (a := (2 / 3)) (by norm_num) (by norm_num)\n'
    s += '  have k23 := kap_one_twothirds\n  have k3sq := kap1_third_sq\n  have k02 := kap0_two\n  have k04 := kap0_four\n'
    s += '  rw [apqs_zero_eq, aflat_value, zr_two, zr_four, zr_six]\n'
    for (M, n, q) in sorted(mks):
        s += '  rw [MK_poly_%d_%d (x := %s) (by norm_num) (by norm_num)]\n' % (M, n, XT[q])
    s += '  unfold ARegS ACS Ag0\n'
    s += '  simp only [show (1 : ℝ) * (1 / 3 - 0) = 1 / 3 by norm_num, show (2 : ℝ) * (1 / 3 - 0) = 2 / 3 by norm_num]\n'
    parts = ['(%s) * %s' % (lean_expr(m), name) for name, h, mode, v in H for name2, m in [(name, mu.get(name, 0))] if m != 0]
    s += '  have hπ : π ≠ 0 := Real.pi_ne_zero\n'
    s += '  linear_combination (norm := skip) %s\n' % '\n    + '.join(parts)
    s += '  first\n    | (field_simp; ring1)\n    | (field_simp; done)\n    | ring1\n\n'
    s += '''/-- **`Ψ_H(1/3 - s) - ASing(s)/(8π²) → c₀`** as `s → 0⁺`. -/
theorem psiH_anchor_lim :
    Tendsto (fun s => PsiH (1 / 3 - s) - ASing s / (8 * π ^ 2)) (𝓝[>] 0)
      (𝓝 (2816 / 21 * zr 3 / π ^ 3 - 48 * zr 5 / π ^ 5 - 37072 / 45 * zr 7 / π ^ 7)) := by
  have h := psiS_anchor_lim.div_const (8 * π ^ 2)
  rw [psiS_anchor_c0] at h
  have hπ : (8 * π ^ 2 : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hπ] at h
  refine Tendsto.congr (fun s => ?_) h
  unfold PsiH
  ring

end Tower.C6
'''
    with open(OUT, 'w') as fh:
        fh.write(s)


if __name__ == '__main__':
    main()
