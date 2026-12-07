#!/usr/bin/env python3
"""Generate Tower/C6/TwLadder.lean: the ladders of `I0^2 K0^6` and `K0^8` and their Mellin recurrences.

With X = I0, Y = t I1, Z = K0, V = t K1 and theta = t d/dt:  theta X = Y, theta Y = t^2 X,
theta Z = -V, theta V = -t^2 Z.  The ladder e_j is the coefficient of w^j in
(X + w Y)^p (Z - w V)^q  (p + q = 8), and  theta e_j = (j+1) e_{j+1} + (9-j) t^2 e_{j-1}.

Every identity is checked in exact arithmetic (sympy) before the Lean file is written.

usage: python3 tools/gen_twladder.py [OUT.lean]      (default Tower/C6/TwLadder.lean)
"""
import sys
from math import comb
import sympy as sp

X, Y, Z, V, t, w = sp.symbols('X Y Z V t w')


def theta(e):
    return sp.expand(sp.diff(e, X) * Y + sp.diff(e, Y) * t**2 * X - sp.diff(e, Z) * V
                     - sp.diff(e, V) * t**2 * Z)


def ladder(p, q):
    """list over j = 0..8 of lists of (coeff, (a, b, c, d)), the monomials X^a Y^b Z^c V^d of e_j"""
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
        assert sp.expand(sym(terms) - F.coeff(w, j)) == 0, (p, q, j)
        nxt = sym(lad[j + 1]) if j < 8 else 0
        prv = sym(lad[j - 1]) if j > 0 else 0
        assert sp.expand(theta(sym(terms)) - (j + 1) * nxt - (9 - j) * t**2 * prv) == 0, (p, q, j)
        # the monomial rule used in the Lean file
        for c, (a, b, cc, d) in terms:
            mono = X**a * Y**b * Z**cc * V**d
            rule = (a * X**max(a - 1, 0) * Y**(b + 1) * Z**cc * V**d
                    + b * t**2 * X**(a + 1) * Y**max(b - 1, 0) * Z**cc * V**d
                    - cc * X**a * Y**b * Z**max(cc - 1, 0) * V**(d + 1)
                    - d * t**2 * X**a * Y**b * Z**(cc + 1) * V**max(d - 1, 0))
            assert sp.expand(theta(mono) - rule) == 0
            assert 9 * (a + b) + 8 <= 7 * (cc + d), (a, b, cc, d)
    return lad


def num(c):
    return f'({c} : ℝ)'


def mono(m, var='t'):
    return f'twMono {m[0]} {m[1]} {m[2]} {m[3]} {var}'


def body(terms, var='t'):
    s = ' + '.join(f'{num(c)} * {mono(m, var)}' for c, m in terms)
    return s


def wrap(s, width=110, indent='      '):
    """break a long line at ' + ' or ' - ' boundaries"""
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
    L.append(f'/-! ## The ladder of `{desc}` -/\n')
    for j, terms in enumerate(lad):
        L.append(f'/-- `e{j}` of the ladder of `{desc}`: the coefficient of `w^{j}` in '
                 f'`(X + wY)^{p} (Z - wV)^{q}`. -/')
        L.append(f'noncomputable def twE{R}{j} (t : ℝ) : ℝ :=')
        L.append(wrap('  ' + body(terms), indent='    ') + '\n')
    for j, terms in enumerate(lad):
        c1, f = (j + 1, f'twE{R}{j+1}') if j < 8 else (0, f'twE{R}8')
        c2, g = (9 - j, f'twE{R}{j-1}') if j > 0 else (0, f'twE{R}0')
        L.append(f'/-- `θ e{j} = {c1} e{j+1 if j < 8 else 8} + {c2} t² e{j-1 if j > 0 else 0}`, as `HasDerivAt` '
                 f'(`θ = t d/dt`). -/')
        L.append(f'theorem hasDerivAt_twE{R}{j} {{t : ℝ}} (ht : 0 < t) :')
        L.append(f'    HasDerivAt twE{R}{j} (({num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t) / t) t := by')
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
        L.append(f'theorem twAdm_twE{R}{j} : TwAdm 0 twE{R}{j} :=')
        h = f'(twAdm_twMono (a := {terms[0][1][0]}) (b := {terms[0][1][1]}) (c := {terms[0][1][2]}) (d := {terms[0][1][3]}) (by norm_num)).const_mul {num(terms[0][0])}'
        for c, m in terms[1:]:
            h = (f'({h}).add\n    ((twAdm_twMono (a := {m[0]}) (b := {m[1]}) (c := {m[2]}) (d := {m[3]}) (by norm_num)).const_mul {num(c)})')
        L.append(f'  {h}\n')
    for j in range(9):
        c1, f = (j + 1, f'twE{R}{j+1}') if j < 8 else (0, f'twE{R}8')
        c2, g = (9 - j, f'twE{R}{j-1}') if j > 0 else (0, f'twE{R}0')
        if j == 0:
            stmt = f'1 * twM twE{R}1 s = -s * twM twE{R}0 s'
        elif j == 8:
            stmt = f'0 = -s * twM twE{R}8 s - 1 * twM twE{R}7 (s + 2)'
        else:
            stmt = f'{j+1} * twM twE{R}{j+1} s = -s * twM twE{R}{j} s - {9-j} * twM twE{R}{j-1} (s + 2)'
        L.append(f'/-- The ladder relation `{j}` for the Mellin transforms: one integration by parts. -/')
        L.append(f'theorem twE{R}_lad{j} {{s : ℂ}} (hs : 0 < s.re) :')
        L.append(f'    {stmt} := by')
        L.append(f'  have hl := twM_lad twAdm_{f} twAdm_{g} {num(c1)} {num(c2)} hs')
        L.append(f'  have hi := twM_ibp (g1 := fun t => {num(c1)} * {f} t + {num(c2)} * t ^ 2 * {g} t)')
        L.append(f'    twAdm_twE{R}{j} (fun t ht => hasDerivAt_twE{R}{j} ht) hs hl.1')
        L.append('  rw [hl.2] at hi')
        L.append('  push_cast at hi')
        L.append('  linear_combination hi\n')
    # the recurrence
    names = [(j, r) for j in range(9) for r in range(5) if j + 2 * r <= 8]
    order = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1),
             (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2),
             (6, 0), (6, 1), (7, 0), (7, 1), (8, 0)]
    hyps = ['h00', 'h10', 'h20', 'h30', 'h40', 'h50', 'h60', 'h70', 'h80', 'h01', 'h11', 'h21', 'h31', 'h41',
            'h51', 'h61', 'h02', 'h12', 'h22', 'h32', 'h42', 'h03', 'h13', 'h23', 'h04']
    sarg = ['s', '(s + 2)', '(s + 4)', '(s + 6)', '(s + 8)']
    L.append(f'/-- **The Mellin recurrence of `{desc}`**: `∑ₗ Pₗ(s) M(s+2l) = 0` for `Re s > 0`. -/')
    L.append(f'theorem twRec_twE{R}0 {{s : ℂ}} (hs : 0 < s.re) :')
    L.append(f'    twRec s (twM twE{R}0 s) (twM twE{R}0 (s + 2)) (twM twE{R}0 (s + 4)) (twM twE{R}0 (s + 6))')
    L.append(f'      (twM twE{R}0 (s + 8)) = 0 := by')
    for r, k in ((1, 2), (2, 4), (3, 6), (4, 8)):
        L.append(f'  have r{r} : 0 < (s + {k}).re := by')
        L.append(f'    have e : (s + {k}).re = s.re + {k} := by simp')
        L.append('    rw [e]')
        L.append('    linarith')
    L.append('  have e1 : s + 2 + 2 = s + 4 := by ring')
    L.append('  have e2 : s + 4 + 2 = s + 6 := by ring')
    L.append('  have e3 : s + 6 + 2 = s + 8 := by ring')
    for hname in hyps:
        j, r = int(hname[1]), int(hname[2])
        hsr = 'hs' if r == 0 else f'r{r}'
        L.append(f'  have {hname} := twE{R}_lad{j} {hsr}')
        if r >= 1 and j >= 1:
            L.append(f'  rw [e{r}] at {hname}')
    xs = ' '.join(f'(twM twE{R}{j} {sarg[r]})' for (j, r) in order)
    L.append(wrap(f'  exact twRec_of_ladder s {xs}', indent='    '))
    L.append('    ' + ' '.join(hyps[:13]))
    L.append('    ' + ' '.join(hyps[13:]) + '\n')
    return L


HEADER = '''import Mathlib
import Tower.RV6.Defs
import Tower.RV6.BesselI
import Tower.RV6.BesselK
import Tower.RV6.BesselW
import Tower.RV6.BesselR
import Tower.RV6.KZero
import Tower.C6.TwCas8
import Tower.C6.TwBessel
import Tower.C6.TwMellin

/-!
# The Casoratian route to `RungR2`: the two ladders and their Mellin recurrences

With `X = I₀`, `Y = t I₁`, `Z = K₀`, `V = t K₁` and `θ = t d/dt`, the four derivative lemmas give
`θX = Y`, `θY = t²X`, `θZ = -V`, `θV = -t²Z` on `t > 0`, hence for a monomial `twMono a b c d = X^a Y^b Z^c V^d`

`θ (X^a Y^b Z^c V^d) = a X^{a-1} Y^{b+1} Z^c V^d + b t² X^{a+1} Y^{b-1} Z^c V^d
    - c X^a Y^b Z^{c-1} V^{d+1} - d t² X^a Y^b Z^{c+1} V^{d-1}`  (`hasDerivAt_twMono`).

For a product of eight factors the ladder `eⱼ` is the coefficient of `wʲ` in `(X + wY)^p (Z - wV)^q`, `p + q = 8`:
`twEA0 … twEA8` for `I₀² K₀⁶` (`p = 2`) and `twEB0 … twEB8` for `K₀⁸` (`p = 0`).  It satisfies

`θ eⱼ = (j+1) eⱼ₊₁ + (9-j) t² eⱼ₋₁`,  `e₋₁ = e₉ = 0`  (`hasDerivAt_twEA0` …, no Wronskian is used).

Every `eⱼ` is admissible (`twAdm_twEA0` …: `TwBessel.lean`), so one integration by parts (`twM_ibp`) turns each
ladder step into `(j+1) Eⱼ₊₁(s) = -s Eⱼ(s) - (9-j) Eⱼ₋₁(s+2)` for the Mellin transforms `Eⱼ = twM eⱼ` on
`Re s > 0` (`twEA_lad0` …), and `twRec_of_ladder` (`TwCas8.lean`) eliminates `E₁, …, E₈`:

**`twRec_twEA0`, `twRec_twEB0`**: the Mellin transforms of `I₀² K₀⁶` and of `K₀⁸` satisfy the recurrence
`∑ₗ Pₗ(s) M(s+2l) = 0` on `Re s > 0`.

Generated by `tools/gen_twladder.py`, which checks every ladder identity and the monomial rule in exact
arithmetic first.
-/

namespace Tower.C6

open Real MeasureTheory
open Tower.RV6 (besselI0 besselI1 besselK0 besselK1)

/-! ## Monomials: derivative and admissibility -/

/-- `θ (X^a Y^b Z^c V^d)` for `X = I₀`, `Y = t I₁`, `Z = K₀`, `V = t K₁`, as `HasDerivAt`.  Natural-number
subtraction is harmless here: a truncated exponent only occurs with the coefficient `0`. -/
theorem hasDerivAt_twMono (a b c d : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (twMono a b c d)
      (((a : ℝ) * twMono (a - 1) (b + 1) c d t + (b : ℝ) * t ^ 2 * twMono (a + 1) (b - 1) c d t
        - (c : ℝ) * twMono a b (c - 1) (d + 1) t - (d : ℝ) * t ^ 2 * twMono a b (c + 1) (d - 1) t) / t) t := by
  have hX : HasDerivAt (fun x : ℝ => besselI0 x ^ a)
      ((a : ℝ) * besselI0 t ^ (a - 1) * besselI1 t) t :=
    (Tower.RV6.hasDerivAt_besselI0 t).pow a
  have hY : HasDerivAt (fun x : ℝ => (x * besselI1 x) ^ b)
      ((b : ℝ) * (t * besselI1 t) ^ (b - 1) * (t * besselI0 t)) t :=
    (Tower.RV6.hasDerivAt_mul_besselI1 t).pow b
  have hZ : HasDerivAt (fun x : ℝ => besselK0 x ^ c)
      ((c : ℝ) * besselK0 t ^ (c - 1) * (-besselK1 t)) t :=
    (Tower.RV6.hasDerivAt_besselK0 ht).pow c
  have hV : HasDerivAt (fun x : ℝ => (x * besselK1 x) ^ d)
      ((d : ℝ) * (t * besselK1 t) ^ (d - 1) * (-(t * besselK0 t))) t :=
    (Tower.RV6.hasDerivAt_mul_besselK1 ht).pow d
  have h : HasDerivAt
      (fun x : ℝ => besselI0 x ^ a * (x * besselI1 x) ^ b * besselK0 x ^ c * (x * besselK1 x) ^ d)
      ((((a : ℝ) * besselI0 t ^ (a - 1) * besselI1 t * (t * besselI1 t) ^ b
            + besselI0 t ^ a * ((b : ℝ) * (t * besselI1 t) ^ (b - 1) * (t * besselI0 t))) * besselK0 t ^ c
          + besselI0 t ^ a * (t * besselI1 t) ^ b * ((c : ℝ) * besselK0 t ^ (c - 1) * (-besselK1 t)))
          * (t * besselK1 t) ^ d
        + besselI0 t ^ a * (t * besselI1 t) ^ b * besselK0 t ^ c
          * ((d : ℝ) * (t * besselK1 t) ^ (d - 1) * (-(t * besselK0 t)))) t :=
    ((hX.mul hY).mul hZ).mul hV
  refine h.congr_deriv ?_
  rw [eq_div_iff ht.ne']
  unfold twMono
  ring

theorem continuousOn_twMono (a b c d : ℕ) : ContinuousOn (twMono a b c d) (Set.Ioi 0) :=
  fun _ ht => (hasDerivAt_twMono a b c d ht).continuousAt.continuousWithinAt

/-- A monomial with `9(a+b) + 8 ≤ 7(c+d)` is admissible. -/
theorem twAdm_twMono {a b c d : ℕ} (h : 9 * (a + b) + 8 ≤ 7 * (c + d)) : TwAdm 0 (twMono a b c d) := by
  refine TwAdm.of_bounds (C := Real.exp 1 ^ (a + b)) (C' := 8 ^ b * 2 ^ c * 16 ^ d) (k := 0) (m := c)
    (continuousOn_twMono a b c d) (by rw [Nat.cast_zero, neg_zero]) (fun t ht ht1 => ?_)
    (fun t ht => ?_)
  · rw [abs_of_nonneg (twMono_nonneg a b c d ht), pow_zero, one_mul]
    have h1 := twMono_le_small a b c d ht ht1
    have hL : 0 ≤ twLam t ^ c := by
      have h2 := one_le_twLam ht ht1
      exact pow_nonneg (by linarith) c
    have hb : t ^ b ≤ 1 := pow_le_one₀ ht.le ht1
    have he : 0 ≤ Real.exp 1 ^ (a + b) := pow_nonneg (Real.exp_pos 1).le _
    calc twMono a b c d t ≤ Real.exp 1 ^ (a + b) * t ^ b * twLam t ^ c := h1
      _ ≤ Real.exp 1 ^ (a + b) * 1 * twLam t ^ c :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb he) hL
      _ = Real.exp 1 ^ (a + b) * twLam t ^ c := by ring
  · have ht0 : 0 < t := by linarith
    rw [abs_of_nonneg (twMono_nonneg a b c d ht0)]
    exact twMono_le_exp h ht

'''


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else 'Tower/C6/TwLadder.lean'
    L = [HEADER.rstrip('\n'), '']
    L += gen_row('A', 2, 6, 'I₀² K₀⁶')
    L += gen_row('B', 0, 8, 'K₀⁸')
    L.append('end Tower.C6')
    txt = '\n'.join(L) + '\n'
    bad = [ln for ln in txt.split('\n') if len(ln) > 130]
    open(out, 'w').write(txt)
    print(f'wrote {out}: {txt.count(chr(10))} lines; ladder identities checked for both rows;'
          f' longest line {max(len(ln) for ln in txt.split(chr(10)))}')


if __name__ == '__main__':
    main()
