#!/usr/bin/env python3
"""Writes Tower/C6/FLDeriv.lean (step 8, part 2 of the Gram rung): the derivative of f_L as two-letter words.

For each word of f_L (TABLE of tools/gen_lemma_nb.py, same order and coefficients) the three letters are slots
(Tower.C6.Slot): a curve F, the factor c of its argument (1, 2, 3 or 0), the primitive u of its derivative letter and the
constant b of u at infinity.  `word_hasDerivAt` gives the derivative of the word,
    c1 RI2 (u1 F2) F3 + c2 (RI2 F1 (u2 F3) - RI2 (F1 u2) F3) + c3 (b3 RI2 F1 F2 - RI2 F1 (F2 u3)),
and `fLd` is the sum of these expressions with the coefficients of f_L, in this raw shape (constant slots give terms with a
factor 0).
usage: python3 tools/gen_fl_deriv.py  (from the repository root)
"""
import importlib.util
import os

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('gen_lemma_nb', os.path.join(HERE, 'gen_lemma_nb.py'))
NB = importlib.util.module_from_spec(spec)
spec.loader.exec_module(NB)

OUT = 'Tower/C6/FLDeriv.lean'
CNUM = {'a': '1', 'b': '2', 'c': '3', '0': '0'}
XT = {'a': 't', 'b': '(2 * t)', 'c': '(3 * t)', '0': '0'}
XS = {'a': 's', 'b': '(2 * s)', 'c': '(3 * s)', '0': '0'}


def letter(k, x):
    return ('lE %d %s' if k % 2 == 0 else 'lO %d %s') % (k, x)


def prim_app(k, l):
    """the primitive u of the slot (k, l), applied to y"""
    x = XT[l]
    if l == '0':
        return '0'
    return {2: '(lO 1 %s y - cone %s)' % (x, x), 4: 'lO 3 %s y' % x, 3: '-lE 2 %s y' % x, 5: '-lE 4 %s y' % x}[k]


def prim_fun(k, l):
    x = XT[l]
    if l == '0':
        return '(fun _ => 0)'
    return {2: '(fun y => lO 1 %s y - cone %s)' % (x, x), 4: '(lO 3 %s)' % x, 3: '(fun y => -lE 2 %s y)' % x,
            5: '(fun y => -lE 4 %s y)' % x}[k]


def bconst(k, l):
    if l == '0':
        return '0'
    return {2: '(-cone %s)' % XT[l], 4: '0', 3: '(-(1 / 12))', 5: '(1 / 120)'}[k]


def slot_name(k, l):
    return 's%d%s' % (k, l)


def slot_stmt(k, l):
    if l == '0':
        return 'Slot t (fun _ => %s) 0 (fun _ => 0) 0' % letter(k, '0')
    return 'Slot t (fun s => %s) %s %s %s' % (letter(k, XS[l]), CNUM[l], prim_fun(k, l), bconst(k, l))


def slot_proof(k, l):
    if l == '0':
        assert k == 4
        return 'slot_const isLetter_lE_four_zero t'
    lem = {2: 'slot_lE_two', 4: 'slot_lE_four', 3: 'slot_lO_three', 5: 'slot_lO_five'}[k]
    if l == 'a':
        return 'by\n    simpa only [one_mul] using %s (t := t) 1 (by linarith) (by linarith)' % lem
    return '%s %s (by linarith) (by linarith)' % (lem, CNUM[l])


def dword(w):
    (k1, l1), (k2, l2), (k3, l3) = w
    return 'dW %s %s %s %s %s %s %s (%s) (%s) (%s)' % (
        CNUM[l1], CNUM[l2], CNUM[l3], bconst(k3, l3), prim_fun(k1, l1), prim_fun(k2, l2), prim_fun(k3, l3),
        letter(k1, XT[l1]), letter(k2, XT[l2]), letter(k3, XT[l3]))


HEADER = '''import Mathlib
import Tower.C6.LemmaNb
import Tower.C6.LetterIBP

/-!
# The Gram rung, step 8 (part 2): the derivative of `f_L`

Written by `tools/gen_fl_deriv.py`.  For `0 < t < 1/3` the 71 words of `fL` are differentiable at `t`
(`word_hasDerivAt`: Leibniz rule, heat equation, integration by parts), and **`hasDerivAt_fL`**: `fL` has derivative
`fLd t`, a combination of two-letter words whose letters are line letters and products of a line letter with a primitive
(`lO 1 x - cone x`, `-lE 2 x`, `lO 3 x`, `-lE 4 x`).  `fLd` is the sum over the words of `dW c₁ c₂ c₃ b₃ u₁ u₂ u₃ L₁ L₂ L₃`,
the expression of `word_hasDerivAt`; a letter at the argument `0` is a constant slot (`c = 0`, `u = 0`).
-/

namespace Tower.C6

open Real

/-- The derivative of a word with three slots (the expression of `word_hasDerivAt`):
`c₁ RI₂(u₁ L₂, L₃) + c₂ (RI₂(L₁, u₂ L₃) - RI₂(L₁ u₂, L₃)) + c₃ (b₃ RI₂(L₁, L₂) - RI₂(L₁, L₂ u₃))`. -/
noncomputable def dW (c1 c2 c3 b3 : ℝ) (u1 u2 u3 L1 L2 L3 : ℝ → ℝ) : ℝ :=
  c1 * RI2 (fun y => u1 y * L2 y) L3
    + c2 * (RI2 L1 (fun y => u2 y * L3 y) - RI2 (fun y => L1 y * u2 y) L3)
    + c3 * (b3 * RI2 L1 L2 - RI2 L1 (fun y => L2 y * u3 y))

theorem word_hasDerivAt' {t c1 c2 c3 b1 b2 b3 : ℝ} {F1 F2 F3 : ℝ → ℝ → ℝ} {u1 u2 u3 : ℝ → ℝ}
    (h1 : Slot t F1 c1 u1 b1) (h2 : Slot t F2 c2 u2 b2) (h3 : Slot t F3 c3 u3 b3) :
    HasDerivAt (fun s => RI3 (F1 s) (F2 s) (F3 s)) (dW c1 c2 c3 b3 u1 u2 u3 (F1 t) (F2 t) (F3 t)) t :=
  word_hasDerivAt h1 h2 h3

'''


def main():
    M = NB.check()
    out = HEADER
    out += '/-- The derivative of `f_L`: for each word, the two-letter words of `word_hasDerivAt`. -/\n'
    out += 'noncomputable def fLd (t : ℝ) : ℝ :=\n'
    lines = []
    for i, (w, c) in enumerate(M):
        a = abs(c)
        assert a != 1
        body = '%d * %s' % (a, dword(w))
        if i == 0:
            assert c > 0
            lines.append('  ' + body)
        else:
            lines.append('  ' + ('- ' if c < 0 else '+ ') + body)
    out += '\n'.join(lines) + '\n\n'
    out += '/-- **`f_L` is differentiable on `(0, 1/3)`, with derivative `fLd`.** -/\n'
    out += 'theorem hasDerivAt_fL {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 3) : HasDerivAt fL (fLd t) t := by\n'
    slots = sorted(set(kl for w, _ in M for kl in w))
    for k, l in slots:
        out += '  have %s : %s := %s\n' % (slot_name(k, l), slot_stmt(k, l), slot_proof(k, l))
    for i, (w, c) in enumerate(M):
        out += '  have w%d := word_hasDerivAt\' %s\n' % (i + 1, ' '.join(slot_name(k, l) for k, l in w))
    # the sum is assembled in chunks of six words (a single nested term of depth 71 exceeds the elaborator's recursion depth)
    out += '  show HasDerivAt (fun s => fL s) (fLd t) t\n'
    out += '  unfold fL fLd\n'
    expr, nchunk = '', 0
    for i, (w, c) in enumerate(M):
        t = '(w%d.const_mul %d)' % (i + 1, abs(c))
        if i == 0:
            assert c > 0
            expr = t
        else:
            expr = '(%s.%s %s)' % (expr, 'fun_sub' if c < 0 else 'fun_add', t)
        if (i + 1) % 6 == 0 and i + 1 < len(M):
            nchunk += 1
            out += '  have p%d := %s\n' % (nchunk, expr)
            expr = 'p%d' % nchunk
    out += '  exact %s\n' % expr
    out += '\nend Tower.C6\n'
    open(OUT, 'w').write(out)
    print('wrote', OUT, len(out.splitlines()), 'lines,', len(out), 'bytes;', len(slots), 'slots')


if __name__ == '__main__':
    main()
