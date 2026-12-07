#!/usr/bin/env python3
"""Generate Tower/C6/Tw6Ladder.lean: the ladders of `I0^2 K0^4` and `K0^6` and their Mellin recurrences.

The six-factor companion of tools/gen_twladder.py (same monomials X = I0, Y = t I1, Z = K0, V = t K1, same rule for
theta = t d/dt).  The ladder e_j is the coefficient of w^j in (X + w Y)^p (Z - w V)^q, p + q = 6, and
theta e_j = (j+1) e_{j+1} + (7-j) t^2 e_{j-1}.  Every identity is checked in exact arithmetic (sympy) first.

usage: python3 tools/gen_tw6ladder.py [OUT.lean]      (default Tower/C6/Tw6Ladder.lean)
"""
import sys
from math import comb
import sympy as sp

K = 6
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
        assert sp.expand(theta(sym(terms)) - (j + 1) * nxt - (K + 1 - j) * t**2 * prv) == 0, (p, q, j)
        for c, (a, b, cc, d) in terms:
            assert 9 * (a + b) + 8 <= 7 * (cc + d), (a, b, cc, d)
    return lad


def num(c):
    return f'({c} : ℝ)'


def mono(m, var='t'):
    return f'twMono {m[0]} {m[1]} {m[2]} {m[3]} {var}'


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
    return (f'(((({a} : ℕ) : ℝ) * twMono {max(a-1,0)} {b+1} {c} {d} t'
            f' + (({b} : ℕ) : ℝ) * t ^ 2 * twMono {a+1} {max(b-1,0)} {c} {d} t'
            f' - (({c} : ℕ) : ℝ) * twMono {a} {b} {max(c-1,0)} {d+1} t'
            f' - (({d} : ℕ) : ℝ) * t ^ 2 * twMono {a} {b} {c+1} {max(d-1,0)} t) / t)')


def gen_row(R, p, q, desc):
    lad = check(p, q)
    L = []
    E = f't6E{R}'
    L.append(f'/-! ## The ladder of `{desc}` -/\n')
    for j, terms in enumerate(lad):
        L.append(f'/-- `e{j}` of the ladder of `{desc}`: the coefficient of `w^{j}` in '
                 f'`(X + wY)^{p} (Z - wV)^{q}`. -/')
        L.append(f'noncomputable def {E}{j} (t : ℝ) : ℝ :=')
        L.append(wrap('  ' + ' + '.join(f'{num(c)} * {mono(m)}' for c, m in terms), indent='    ') + '\n')
    for j, terms in enumerate(lad):
        c1, f = (j + 1, f'{E}{j+1}') if j < K else (0, f'{E}{K}')
        c2, g = (K + 1 - j, f'{E}{j-1}') if j > 0 else (0, f'{E}0')
        L.append(f'/-- `θ e{j} = {c1} e{j+1 if j < K else K} + {c2} t² e{j-1 if j > 0 else 0}`, as `HasDerivAt` '
                 f'(`θ = t d/dt`). -/')
        L.append(f'theorem hasDerivAt_{E}{j} {{t : ℝ}} (ht : 0 < t) :')
        L.append(f'    HasDerivAt {E}{j} (({num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t) / t) t := by')
        for i, (c, m) in enumerate(terms):
            L.append(f'  have m{i+1} : HasDerivAt (twMono {m[0]} {m[1]} {m[2]} {m[3]})')
            L.append(wrap('      ' + th_rule(m) + ' t :=', indent='        '))
            L.append(f'    hasDerivAt_twMono {m[0]} {m[1]} {m[2]} {m[3]} ht')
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
        h = f'(twAdm_twMono (a := {m0[0]}) (b := {m0[1]}) (c := {m0[2]}) (d := {m0[3]}) (by norm_num)).const_mul {num(terms[0][0])}'
        for c, m in terms[1:]:
            h = (f'({h}).add\n    ((twAdm_twMono (a := {m[0]}) (b := {m[1]}) (c := {m[2]}) (d := {m[3]}) (by norm_num)).const_mul {num(c)})')
        L.append(f'  {h}\n')
    for j in range(K + 1):
        c1, f = (j + 1, f'{E}{j+1}') if j < K else (0, f'{E}{K}')
        c2, g = (K + 1 - j, f'{E}{j-1}') if j > 0 else (0, f'{E}0')
        if j == 0:
            stmt = f'1 * twM {E}1 s = -s * twM {E}0 s'
        elif j == K:
            stmt = f'0 = -s * twM {E}{K} s - 1 * twM {E}{K-1} (s + 2)'
        else:
            stmt = f'{j+1} * twM {E}{j+1} s = -s * twM {E}{j} s - {K+1-j} * twM {E}{j-1} (s + 2)'
        L.append(f'/-- The ladder relation `{j}` for the Mellin transforms: one integration by parts. -/')
        L.append(f'theorem {E}_lad{j} {{s : ℂ}} (hs : 0 < s.re) :')
        L.append(f'    {stmt} := by')
        L.append(f'  have hl := twM_lad twAdm_{f} twAdm_{g} {num(c1)} {num(c2)} hs')
        L.append(f'  have hi := twM_ibp (g1 := fun t => {num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t)')
        L.append(f'    twAdm_{E}{j} (fun t ht => hasDerivAt_{E}{j} ht) hs hl.1')
        L.append('  rw [hl.2] at hi')
        L.append('  push_cast at hi')
        L.append('  linear_combination hi\n')
    D = K // 2
    order = sorted((j, r) for j in range(K + 1) for r in range(D + 1) if j + 2 * r <= K + 1)
    rels = [(j, r) for r in range(D + 1) for j in range(K + 1) if j + 1 + 2 * r <= K + 1]
    sarg = ['s'] + [f'(s + {2*r})' for r in range(1, D + 1)]
    L.append(f'/-- **The Mellin recurrence of `{desc}`**: `∑ₗ Pₗ(s) M(s+2l) = 0` for `Re s > 0`. -/')
    L.append(f'theorem t6Rec_{E}0 {{s : ℂ}} (hs : 0 < s.re) :')
    L.append(f'    t6Rec s (twM {E}0 s) (twM {E}0 (s + 2)) (twM {E}0 (s + 4)) (twM {E}0 (s + 6)) = 0 := by')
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
        L.append(f'  have {hname} := {E}_lad{j} {"hs" if r == 0 else f"r{r}"}')
        if r >= 1 and j >= 1:
            L.append(f'  rw [e{r}] at {hname}')
    xs = ' '.join(f'(twM {E}{j} {sarg[r]})' for (j, r) in order)
    L.append(wrap(f'  exact t6Rec_of_ladder s {xs}', indent='    '))
    L.append('    ' + ' '.join(names) + '\n')
    return L


HEADER = '''import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.Tw6Cas
import Tower.C6.TwBessel
import Tower.C6.TwMellin
import Tower.C6.TwLadder

/-!
# The Casoratian identity for six Bessel factors: the two ladders and their Mellin recurrences

The six-factor companion of `TwLadder.lean`, with the monomials `twMono a b c d = X^a Y^b Z^c V^d`
(`X = I₀`, `Y = t I₁`, `Z = K₀`, `V = t K₁`), the rule `hasDerivAt_twMono` and the admissibility `twAdm_twMono` of that
file.  The ladder `eⱼ` is the coefficient of `wʲ` in `(X + wY)^p (Z - wV)^q`, `p + q = 6`: `t6EA0 … t6EA6` for
`I₀² K₀⁴` (`p = 2`) and `t6EB0 … t6EB6` for `K₀⁶` (`p = 0`), with

`θ eⱼ = (j+1) eⱼ₊₁ + (7-j) t² eⱼ₋₁`,  `e₋₁ = e₇ = 0`.

One integration by parts per step (`twM_ibp`) and `t6Rec_of_ladder` (`Tw6Cas.lean`) give

**`t6Rec_t6EA0`, `t6Rec_t6EB0`**: the Mellin transforms of `I₀² K₀⁴` and of `K₀⁶` satisfy the recurrence
`∑ₗ Pₗ(s) M(s+2l) = 0`, `l ≤ 3`, on `Re s > 0`.

Generated by `tools/gen_tw6ladder.py`, which checks every ladder identity in exact arithmetic first.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)
'''


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else 'Tower/C6/Tw6Ladder.lean'
    L = [HEADER.rstrip('\n'), '']
    L += gen_row('A', 2, 4, 'I₀² K₀⁴')
    L += gen_row('B', 0, 6, 'K₀⁶')
    L.append('end Tower.C6')
    txt = '\n'.join(L) + '\n'
    open(out, 'w').write(txt)
    print(f'wrote {out}: {txt.count(chr(10))} lines; longest line {max(len(ln) for ln in txt.split(chr(10)))}')


if __name__ == '__main__':
    main()
