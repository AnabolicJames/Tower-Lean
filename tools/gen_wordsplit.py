#!/usr/bin/env python3
"""Writes Tower/C6/WordSplit.lean (step 14, part 1 of the Gram rung): every word of fL2 split into its product part and its
single-letter part, and Theorem B' in structural form.

For a word e RI2(L_k(a t), L_l(b t)) of fL2 (K = k - 1, L = l - 1, alpha = a t, beta = b t, n = K + L - 1), Lemma R' (lemmaR_lO_lE for
k odd, lemmaR_lE_lO for k = 2) and the split of the Z-integral (perword_b0, perword_b1, perword_bge2, perword0_bge2) give

    RI2 = (eps_k/pi) [corr + c_L ((1/2) Pi~(K, beta; L, alpha) - kap_K(beta) int Z^n H_L(alpha))] - c_g M*(L_k(alpha), 2)
          + eps_k (B_k(alpha)/k) M*(L_l(beta), 2 - k)/(1 - k)
        = (eps_k c_L)/(2 pi) Pi~(K, beta; L, alpha) + sw_i(t),

sw_i the single-letter part (word_i).  Summing with the coefficients of fL2: fL2 = Wprod/(2 pi) + Single (fL2_split), and with
product_part: f_L' = Psi~_H' + rhoT, rhoT = Single + (165888/pi) I_3 - (110592/pi) I_5 (fL_deriv_split, thmB_struct).

usage: python3 tools/gen_wordsplit.py  (from the repository root)
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_product as G  # noqa: E402

OUT = 'Tower/C6/WordSplit.lean'
CLs = G.CLs
TT = {0: '0', 1: 't', 2: '(2 * t)', 3: '(3 * t)'}
TY = {1: 't', 2: '2 * t', 3: '3 * t'}
CLN = {1: 'cL_one', 2: 'cL_two', 3: 'cL_three', 4: 'cL_four', 5: 'cL_five', 6: 'cL_six'}


def fnum(f):
    return G.fnum(f)


def word_data(i, w):
    (k, ap), (l, bp), e = w
    K, L = k - 1, l - 1
    a, b = k - 2, l - 2
    n = K + L - 1
    al, be = TT[ap], TT[bp]
    if k % 2 == 1:
        typ, ex = 'OE', (k - 1) // 2
    else:
        assert k == 2
        typ, ex = 'EO', k // 2
    E = (-1) ** ex
    cLv = CLs[L]
    if bp == 0:
        case = '0bge2'
        assert b >= 2 and typ == 'OE'
    elif b == 0:
        case = 'b0'
    elif b == 1:
        case = 'b1'
    else:
        case = 'bge2'
    return dict(i=i, k=k, l=l, K=K, L=L, a=a, b=b, n=n, ap=ap, bp=bp, al=al, be=be, e=e, typ=typ, ex=ex, E=E, cLv=cLv,
                case=case, c=E * cLv)


def letters(d):
    f = ('lO %d %s' if d['k'] % 2 == 1 else 'lE %d %s') % (d['k'], d['al'])
    g = ('lE %d %s' if d['l'] % 2 == 0 else 'lO %d %s') % (d['l'], d['be'])
    return f, g


def atom(d):
    if d['bp'] == 0:
        return 'PiT0 %d %d %s %d' % (d['K'], d['L'], d['al'], d['n'])
    return 'PiT %d %d %s %s %d' % (d['K'], d['L'], d['be'], d['al'], d['n'])


def prodpart(d, cl):
    """c_L * ((1/2) Pi~ - kap M) with c_L as text cl"""
    kapt = ('kap0 %d' % d['K']) if d['bp'] == 0 else ('kap %d %s' % (d['K'], d['be']))
    return '%s * (1 / 2 * %s - %s * ∫ Z in Ioi (0 : ℝ), Z ^ %d * Hq %d %s Z)' % (cl, atom(d), kapt, d['n'], d['L'], d['al'])


def corr(d):
    if d['case'] == 'b0':
        return '(%s - 1 / 2) * (∫ Z in Ioi (0 : ℝ), Z ^ %d * Hq %d %s Z)' % (d['al'], d['a'], d['K'], d['be'])
    if d['case'] == 'b1':
        return '-(1 / (2 * π)) * (∫ Z in Ioi (0 : ℝ), Z ^ %d * Hq %d %s Z)' % (d['a'] + 1, d['K'], d['be'])
    return None


def zint(d, cl):
    c = corr(d)
    p = prodpart(d, cl)
    return p if c is None else '%s + %s' % (c, p)


def clean_rhs(d):
    """the right side of Lemma R' after the split, with clean numerals (definitionally the instantiated lemma)"""
    f, g = letters(d)
    k = d['k']
    s = '(-1) ^ %d / π * (%s)\n        ' % (d['ex'], zint(d, 'cL %d' % d['L']))
    if d['typ'] == 'OE':
        s += '- (bernoulli %d : ℝ) / ((%d : ℕ) : ℝ) * Mstar (%s) 2\n        ' % (d['l'], d['l'], f)
    else:
        s += '- 0 * Mstar (%s) 2\n        ' % f
    s += '+ (-1) ^ %d * (bernoulliFun %d %s / ((%d : ℕ) : ℝ)) * (Mstar (%s) (2 - ((%d : ℕ) : ℤ)) / (1 - ((%d : ℕ) : ℝ)))' % (
        d['ex'], k, d['al'], k, g, k, k)
    return s


def sw_body(d):
    f, g = letters(d)
    k = d['k']
    kapt = ('kap0 %d' % d['K']) if d['bp'] == 0 else ('kap %d %s' % (d['K'], d['be']))
    single = '%s * (%s * ∫ Z in Ioi (0 : ℝ), Z ^ %d * Hq %d %s Z)' % (fnum(d['cLv']), kapt, d['n'], d['L'], d['al'])
    c = corr(d)
    inner = ('%s - %s' % (c, single)) if c else ('-(%s)' % single)
    s = '(-1) ^ %d / π * (%s)' % (d['ex'], inner)
    if d['typ'] == 'OE':
        s += '\n  - (bernoulli %d : ℝ) / ((%d : ℕ) : ℝ) * Mstar (%s) 2' % (d['l'], d['l'], f)
    s += '\n  + (-1) ^ %d * (bernoulliFun %d %s / ((%d : ℕ) : ℝ)) * (Mstar (%s) (2 - ((%d : ℕ) : ℤ)) / (1 - ((%d : ℕ) : ℝ)))' % (
        d['ex'], k, d['al'], k, g, k, k)
    return s


def word_theorem(d):
    f, g = letters(d)
    i = d['i']
    s = '/-- Word %d: `%s · RI2 (%s) (%s)`. -/\n' % (i, d['e'], f, g)
    s += 'noncomputable def sw%d (t : ℝ) : ℝ :=\n  %s\n\n' % (i, sw_body(d))
    s += 'theorem word_%d {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) :\n' % i
    s += '    RI2 (%s) (%s) = %s / (2 * π) * %s + sw%d t := by\n' % (f, g, fnum(d['c']), atom(d), i)
    s += '  have hα0 : (0 : ℝ) < %s := by linarith\n' % TY[d['ap']]
    s += '  have hα1 : %s < (1 : ℝ) := by linarith\n' % TY[d['ap']]
    if d['bp'] != 0:
        s += '  have hβ0 : (0 : ℝ) < %s := by linarith\n' % TY[d['bp']]
        s += '  have hβ1 : %s < (1 : ℝ) := by linarith\n' % TY[d['bp']]
    s += '  have h : RI2 (%s) (%s)\n      = %s := by\n' % (f, g, clean_rhs(d))
    a, b = d['a'], d['b']
    if d['typ'] == 'OE':
        if d['bp'] == 0:
            cv, bd = {4: ('-1 / 120', 'four'), 6: ('-1 / 252', 'six')}[d['l']]
            s += '    have hg : IsPP (lE %d 0) (Polynomial.C (%s) * Polynomial.X ^ %d)\n' % (d['l'], cv, d['l'])
            s += '        (Polynomial.C ((bernoulli %d : ℝ) / ((%d : ℕ) : ℝ))) := by\n' % (d['l'], d['l'])
            s += '      rw [bernoulli_%s_div]\n' % bd
            s += '      exact isPP_lE_%s_zero\n' % bd
        else:
            s += '    have hg := isPP_lE (k := %d) (by norm_num) (by decide) hβ0 hβ1\n' % d['l']
        s += '    have h0 := lemmaR_lO_lE %d %d (by decide) (by decide) hα0 hα1 hg\n' % (a, b)
    else:
        s += '    have h0 := lemmaR_lE_lO %d %d (by decide) (by decide) hα0 hα1 hβ0 hβ1\n' % (a, b)
    if d['case'] == '0bge2':
        s += '    rw [perword0_bge2 %d %d (by norm_num) hα0 hα1] at h0\n' % (a, b)
    elif d['case'] == 'b0':
        s += '    rw [perword_b0 %d %d rfl (by norm_num) hα0 hα1 hβ0 hβ1] at h0\n' % (a, b)
    elif d['case'] == 'b1':
        s += '    rw [perword_b1 %d %d rfl hα0 hα1 hβ0 hβ1] at h0\n' % (a, b)
    else:
        s += '    rw [perword_bge2 %d %d (by norm_num) hα0 hα1 hβ0 hβ1] at h0\n' % (a, b)
    s += '    exact h0\n'
    s += '  rw [h]\n'
    s += '  unfold sw%d\n' % i
    s += '  simp only [%s]\n' % CLN[d['L']]
    s += '  ring\n'
    return s


HEADER = '''import Mathlib
import Tower.C6.ProductPart

/-!
# The Gram rung, step 14 (part 1): the words of `fL2` split, and Theorem B′ in structural form

Written by `tools/gen_wordsplit.py`.  For each of the 37 words `e RI2(L_k(a t), L_l(b t))` of `fL2`, Lemma R′ (`lemmaR_lO_lE`,
`lemmaR_lE_lO`) and the split of its `Z`-integral (`perword_b0`, `perword_b1`, `perword_bge2`, `perword0_bge2`) give
`RI2 = (ε_k c_L)/(2π) Π̃(K, bt; L, at) + sw_i t` (`word_i`), where `sw_i` is the single-letter part (correction terms, `κ ∫ Z^n H_L`,
`M*` of single letters).  Summed: **`fL2_split`**: `fL2 t = Wprod t/(2π) + Single t`; with `product_part`:
**`fL_deriv_split`**: `f_L'(t) = Ψ̃_H'(t) + rhoT(t)`, `rhoT = Single + (165888/π) I₃ - (110592/π) I₅`, and
**`thmB_struct`**: `d/dt (f_L - Ψ̃_H) = rhoT` on `(0, 1/3)` — Theorem B′ with the remainder as an explicit combination of single-letter
integrals.
-/

namespace Tower.C6

open Real Filter Topology Set MeasureTheory

theorem cL_two : cL 2 = -1 := by
  have h := cL_succ_succ 0
  norm_num [sK_one, cL_one] at h
  exact h

theorem cL_three : cL 3 = -1 := by
  have h := cL_succ_succ 1
  norm_num [sK_two, cL_two] at h
  exact h

theorem cL_four : cL 4 = 1 := by
  have h := cL_succ_succ 2
  norm_num [sK_three, cL_three] at h
  exact h

theorem cL_five : cL 5 = 1 := by
  have h := cL_succ_succ 3
  norm_num [sK_four, cL_four] at h
  exact h

theorem cL_six : cL 6 = -1 := by
  have h := cL_succ_succ 4
  norm_num [sK_five, cL_five] at h
  exact h

'''


def main():
    words = G.load_words()
    D = [word_data(i + 1, w) for i, w in enumerate(words)]
    out = HEADER
    for d in D:
        out += word_theorem(d) + '\n'
    out += '/-- The single-letter part of `fL2`. -/\n'
    out += 'noncomputable def Single (t : ℝ) : ℝ :=\n  '
    out += '\n  + '.join('%s * sw%d t' % (fnum(d['e']), d['i']) for d in D) + '\n\n'
    out += 'set_option maxHeartbeats 1600000 in\n'
    out += '/-- **`fL2 = Wprod/(2π) + Single`** on `(0, 1/3)`. -/\n'
    out += 'theorem fL2_split {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : fL2 t = Wprod t / (2 * π) + Single t := by\n'
    out += '  unfold fL2\n'
    out += '  rw [' + ', '.join('word_%d ht0 ht1' % d['i'] for d in D) + ']\n'
    out += '  unfold Wprod Single\n'
    out += '  ring\n\n'
    out += '''/-- The remainder of Theorem B′: `ρ̃ = Single + (165888/π) I₃ - (110592/π) I₅`. -/
noncomputable def rhoT (t : ℝ) : ℝ := Single t - (-165888 : ℝ) / π * Ifay3 t - (110592 : ℝ) / π * Ifay5 t

/-- `f_L' = Ψ̃_H' + ρ̃` on `(0, 1/3)`. -/
theorem fL_deriv_split {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (PsiSD t / (4 * π) + rhoT t) t := by
  have h := hasDerivAt_fL2 ht0 ht1
  refine h.congr_deriv ?_
  rw [fL2_split ht0 ht1, product_part ht0 ht1]
  unfold rhoT
  ring

/-- **Theorem B′ (structural form)**: `d/dt (f_L - Ψ̃_H) = ρ̃` on `(0, 1/3)`. -/
theorem thmB_struct {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt (fun t => fL t - PsiH t) (rhoT t) t := by
  have h := (fL_deriv_split ht0 ht1).sub (hasDerivAt_PsiH ht0 ht1)
  refine h.congr_deriv ?_
  ring

end Tower.C6
'''
    open(OUT, 'w').write(out)
    print('wrote %s: %d lines, %d bytes; cases %s' % (OUT, out.count('\n'), len(out.encode()),
                                                     sorted(set(d['case'] for d in D))))
    return D


if __name__ == '__main__':
    main()
