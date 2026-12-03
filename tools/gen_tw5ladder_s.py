#!/usr/bin/env python3
"""Generate Tower/RV5/Tw5LadderS.lean: the ladder of `I0^2 K0^3`, run for the scaled functions t -> e_j(3t).

The companion of tools/gen_tw5ladder.py for a product whose ladder is not in the class TwAdm (decay only e^{-t}):
the monomials are twMonoS a b c d = twMono a b c d (3 .) of Tower/RV5/Tw5Scale.lean, the rule for theta = t d/dt has
9 t^2 in place of t^2, and the ladder reads theta g_j = (j+1) g_{j+1} + 9 (6-j) t^2 g_{j-1}.  With
x_{j,r} = 3^{s+2r} twM g_j (s+2r) the relations are those of t5Rec_of_ladder, and x_{0,r} is the Mellin transform of
I0^2 K0^3 at s+2r.  Every ladder identity is checked in exact arithmetic (sympy) first.

usage: python3 tools/gen_tw5ladder_s.py [OUT.lean]      (default Tower/RV5/Tw5LadderS.lean)
"""
import sys
from math import comb
import sympy as sp

K = 5
P_, Q_ = 2, 3
X, Y, Z, V, t, w = sp.symbols('X Y Z V t w')


def theta(e):
    return sp.expand(sp.diff(e, X) * Y + sp.diff(e, Y) * t**2 * X - sp.diff(e, Z) * V - sp.diff(e, V) * t**2 * Z)


def ladder(p, q):
    out = []
    for j in range(p + q + 1):
        terms = []
        for i in range(0, min(p, j) + 1):
            m = j - i
            if m > q:
                continue
            terms.append((comb(p, i) * comb(q, m) * (-1) ** m, (p - i, i, q - m, m)))
        out.append(terms)
    return out


def sym(terms):
    return sum(c * X**a * Y**b * Z**cc * V**d for c, (a, b, cc, d) in terms)


def check(p, q):
    lad = ladder(p, q)
    F = sp.expand((X + w * Y) ** p * (Z - w * V) ** q)
    for j, terms in enumerate(lad):
        assert sp.expand(sym(terms) - F.coeff(w, j)) == 0
        nxt = sym(lad[j + 1]) if j < K else 0
        prv = sym(lad[j - 1]) if j > 0 else 0
        # the identity in the variable u = 3t; in t it reads with 9 t^2
        assert sp.expand(theta(sym(terms)) - (j + 1) * nxt - (K + 1 - j) * t**2 * prv) == 0, (p, q, j)
        for c, (a, b, cc, d) in terms:
            assert 8 * (a + b) + (b + d) + 3 <= 8 * (cc + d), (a, b, cc, d)
    return lad


def num(c):
    return f'({c} : ℝ)'


def mono(m, var='t'):
    return f'twMonoS {m[0]} {m[1]} {m[2]} {m[3]} {var}'


def wrap(s, width=110, indent='      '):
    out, cur = [], ''
    for tok in s.split(' '):
        if len(cur) + len(tok) + 1 > width and cur:
            out.append(cur.rstrip())
            cur = indent + tok + ' '
        else:
            cur += tok + ' '
    out.append(cur.rstrip())
    return '\n'.join(out)


def th_rule(m):
    a, b, c, d = m
    return (f'(((({a} : ℕ) : ℝ) * twMonoS {max(a-1,0)} {b+1} {c} {d} t'
            f' + (({b} : ℕ) : ℝ) * (9 * t ^ 2) * twMonoS {a+1} {max(b-1,0)} {c} {d} t'
            f' - (({c} : ℕ) : ℝ) * twMonoS {a} {b} {max(c-1,0)} {d+1} t'
            f' - (({d} : ℕ) : ℝ) * (9 * t ^ 2) * twMonoS {a} {b} {c+1} {max(d-1,0)} t) / t)')


def gen_row(p, q, desc):
    lad = check(p, q)
    L = []
    E = 't5ES'
    L.append(f'/-! ## The scaled ladder of `{desc}` -/\n')
    for j, terms in enumerate(lad):
        L.append(f'/-- `g{j}(t) = e{j}(3t)`, `e{j}` the coefficient of `w^{j}` in `(X + wY)^{p} (Z - wV)^{q}`. -/')
        L.append(f'noncomputable def {E}{j} (t : ℝ) : ℝ :=')
        L.append(wrap('  ' + ' + '.join(f'{num(c)} * {mono(m)}' for c, m in terms), indent='    ') + '\n')
    for j, terms in enumerate(lad):
        c1, f = (j + 1, f'{E}{j+1}') if j < K else (0, f'{E}{K}')
        c2, g = (9 * (K + 1 - j), f'{E}{j-1}') if j > 0 else (0, f'{E}0')
        L.append(f'/-- `θ g{j} = {c1} g{j+1 if j < K else K} + {c2} t² g{j-1 if j > 0 else 0}`, as `HasDerivAt` '
                 f'(`θ = t d/dt`). -/')
        L.append(f'theorem hasDerivAt_{E}{j} {{t : ℝ}} (ht : 0 < t) :')
        L.append(f'    HasDerivAt {E}{j} (({num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t) / t) t := by')
        for i, (c, m) in enumerate(terms):
            L.append(f'  have m{i+1} : HasDerivAt (twMonoS {m[0]} {m[1]} {m[2]} {m[3]})')
            L.append(wrap('      ' + th_rule(m) + ' t :=', indent='        '))
            L.append(f'    hasDerivAt_twMonoS {m[0]} {m[1]} {m[2]} {m[3]} ht')
        h = f'm1.const_mul {num(terms[0][0])}'
        for i, (c, m) in enumerate(terms[1:], start=2):
            h = f'({h}).add (m{i}.const_mul {num(c)})'
        L.append(f'  have h := {h}')
        L.append('  refine h.congr_deriv ?_')
        L.append(f'  unfold {f}' + (f' {g}' if g != f else ''))
        L.append('  ring\n')
    for j, terms in enumerate(lad):
        L.append(f'theorem twAdm_{E}{j} : TwAdm 0 {E}{j} :=')
        m0 = terms[0][1]
        h = f'(twAdm_twMonoS (a := {m0[0]}) (b := {m0[1]}) (c := {m0[2]}) (d := {m0[3]}) (by norm_num)).const_mul {num(terms[0][0])}'
        for c, m in terms[1:]:
            h = (f'({h}).add\n    ((twAdm_twMonoS (a := {m[0]}) (b := {m[1]}) (c := {m[2]}) (d := {m[3]}) (by norm_num)).const_mul {num(c)})')
        L.append(f'  {h}\n')
    for j in range(K + 1):
        c1, f = (j + 1, f'{E}{j+1}') if j < K else (0, f'{E}{K}')
        c2, g = (9 * (K + 1 - j), f'{E}{j-1}') if j > 0 else (0, f'{E}0')
        if j == 0:
            stmt = f'1 * twM {E}1 s = -s * twM {E}0 s'
        elif j == K:
            stmt = f'0 = -s * twM {E}{K} s - 9 * 1 * twM {E}{K-1} (s + 2)'
        else:
            stmt = f'{j+1} * twM {E}{j+1} s = -s * twM {E}{j} s - 9 * {K+1-j} * twM {E}{j-1} (s + 2)'
        L.append(f'/-- The ladder relation `{j}` for the Mellin transforms of the scaled functions. -/')
        L.append(f'theorem {E}_lad{j} {{s : ℂ}} (hs : 0 < s.re) :')
        L.append(f'    {stmt} := by')
        L.append(f'  have hl := twM_lad twAdm_{f} twAdm_{g} {num(c1)} {num(c2)} hs')
        L.append(f'  have hi := twM_ibp (g1 := fun t => {num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t)')
        L.append(f'    twAdm_{E}{j} (fun t ht => hasDerivAt_{E}{j} ht) hs hl.1')
        L.append('  rw [hl.2] at hi')
        L.append('  push_cast at hi')
        L.append('  linear_combination hi\n')
    D = (K + 1) // 2
    order = sorted((j, r) for j in range(K + 1) for r in range(D + 1) if j + 2 * r <= K + 1)
    rels = [(j, r) for r in range(D + 1) for j in range(K + 1) if j + 1 + 2 * r <= K + 1]
    sarg = ['s'] + [f'(s + {2*r})' for r in range(1, D + 1)]
    M0 = f'twMono {p} 0 {q} 0'
    L.append(f'theorem {E}0_eq : {E}0 = fun t : ℝ => {M0} (3 * t) := by')
    L.append('  funext t')
    L.append(f'  unfold {E}0 twMonoS')
    L.append('  ring\n')
    L.append(f'/-- **The Mellin recurrence of `{desc}`**: `∑ₗ Pₗ(s) M(s+2l) = 0` for `Re s > 0`, from the ladder of the')
    L.append('scaled functions and `x_{j,r} = 3^{s+2r} · twM gⱼ (s+2r)`. -/')
    L.append(f'theorem t5Rec_twMono_{p}0{q}0 {{s : ℂ}} (hs : 0 < s.re) :')
    L.append(f'    t5Rec s (twM ({M0}) s) (twM ({M0}) (s + 2)) (twM ({M0}) (s + 4)) (twM ({M0}) (s + 6)) = 0 := by')
    for r in range(1, D + 1):
        L.append(f'  have r{r} : 0 < (s + {2*r}).re := by')
        L.append(f'    have e : (s + {2*r}).re = s.re + {2*r} := by simp')
        L.append('    rw [e]')
        L.append('    linarith')
    for r in range(1, D):
        L.append(f'  have e{r} : s + {2*r} + 2 = s + {2*r+2} := by ring')
    names = []
    for (j, r) in rels:
        hname = f'h{j}{r}'; names.append(hname)
        z = sarg[r]; hz = 'hs' if r == 0 else f'r{r}'
        if j == 0:
            L.append(f'  have {hname} := t5_scale_lad0 {z} 1 (twM {E}1 {z}) (twM {E}0 {z}) ({E}_lad0 {hz})')
        elif j == K:
            L.append(f'  have {hname} := t5_scale_lad5 {z} 1 (twM {E}{K} {z}) (twM {E}{K-1} ({z} + 2)) ({E}_lad{K} {hz})')
        else:
            L.append(wrap(f'  have {hname} := t5_scale_lad {z} {j+1} {K+1-j} (twM {E}{j+1} {z}) (twM {E}{j} {z}) '
                          f'(twM {E}{j-1} ({z} + 2)) ({E}_lad{j} {hz})', indent='    '))
        if r >= 1 and j >= 1:
            L.append(f'  rw [e{r}] at {hname}')
    xs = ' '.join(f'((3 : ℂ) ^ {sarg[r]} * twM {E}{j} {sarg[r]})' for (j, r) in order)
    L.append(wrap(f'  have key := t5Rec_of_ladder s {xs}', indent='    '))
    L.append('    ' + ' '.join(names))
    L.append(f'  have hk : ∀ z : ℂ, (3 : ℂ) ^ z * twM (fun t : ℝ => {M0} (3 * t)) z = twM ({M0}) z :=')
    L.append(f'    fun z => three_cpow_mul_twM ({M0}) z')
    L.append(f'  rw [{E}0_eq, hk s, hk (s + 2), hk (s + 4), hk (s + 6)] at key')
    L.append('  exact key\n')
    return L


HEADER = '''import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.RV5.Tw5Cas
import Tower.RV5.Tw5Scale
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder

/-!
# The Mellin recurrence of `I₀² K₀³`, through the scaled ladder

The ladder `eⱼ` of `I₀² K₀³` (the coefficient of `wʲ` in `(X + wY)² (Z - wV)³`) is not in the class `TwAdm`: its
elements decay like `t^{5/2} e^{-t}` at worst, and `TwAdm` asks for `O(e^{-t})`.  This file runs the ladder for
`gⱼ(t) = eⱼ(3t)` (`t5ES0 … t5ES5`, built from the scaled monomials `twMonoS` of `Tw5Scale.lean`), with

`θ gⱼ = (j+1) gⱼ₊₁ + 9 (6-j) t² gⱼ₋₁`,

one integration by parts per step (`twM_ibp`), and undoes the scaling with `x_{j,r} = 3^{s+2r} · twM gⱼ (s+2r)`, for
which the relations are exactly those of `t5Rec_of_ladder` (`Tw5Cas.lean`):

**`t5Rec_twMono_2030`**: the Mellin transform of `I₀² K₀³` satisfies `∑ₗ Pₗ(s) M(s+2l) = 0`, `l ≤ 3`, on `Re s > 0`.

Generated by `tools/gen_tw5ladder_s.py`, which checks every ladder identity in exact arithmetic first.
-/

namespace Tower.RV5

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
open Tower.C6 (twMono TwAdm twM twM_lad twM_ibp)
'''


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else 'Tower/RV5/Tw5LadderS.lean'
    L = [HEADER]
    L += gen_row(P_, Q_, 'I₀² K₀³')
    L.append('end Tower.RV5')
    open(out, 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    print('wrote', out, sum(1 for l in L for _ in l.split('\n')), 'lines')


if __name__ == '__main__':
    main()
