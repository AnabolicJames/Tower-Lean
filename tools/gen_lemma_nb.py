#!/usr/bin/env python3
"""Writes Tower/C6/LemmaNb.lean: f_L, C1a and Lemma N (step G5, part 5b of the Gram rung).

TABLE is the integral member of the admissible line family: 71 words w = ((k1, l1), (k2, l2), (k3, l3)) with rational
coefficients phi_w (weights k, labels l in a, b, c, 0 for the points x = t, 2t, 3t, 0; the first letter at the smallest
variable).  The real letters are L(k, x) = lE k x for even k and lO k x for odd k, and with s_w = -1 if all three weights are
even and s_w = +1 if two are odd (every word has total weight 10, so 0 or 2 odd letters),
    fL(t) = sum_w phi_w s_w RI3(L(k1, x1), L(k2, x2), L(k3, x3)).
Before writing, the script checks in exact rational arithmetic:
  * the pattern counts (2,4,4) 32, (3,3,4) 14, (3,4,3) 8, (2,3,5) 5, (2,5,3) 5, (3,2,5) 5, (5,2,3) 2;
  * every word outside (2,4,4) has an odd letter with label c (x = 3t = 1/2 at t = 1/6, where lO vanishes);
  * the (2,4,4) part is phi_w s_w = 24 G_q G_r with the first letter (2, a) or (2, c), G = (-48, 48, -16, 16) on (a, b, c, 0),
    i.e. at t = 1/6 it is the expansion of RI3(P, g4, g4) with P = 24 (lE 2 (1/6) + lE 2 (1/2)) and
    g4 = -48 lE 4 (1/6) + 48 lE 4 (1/3) - 16 lE 4 (1/2) + 16 lE 4 0 (Pax_eq_lE, g4_eq_lE).
usage: python3 tools/gen_lemma_nb.py  (from the repository root)
"""
from fractions import Fraction
from collections import Counter

OUT = 'Tower/C6/LemmaNb.lean'

TABLE = [
    ('2a 3c 5a', 221184),
    ('2a 3c 5b', -221184),
    ('2a 3c 5c', 73728),
    ('2a 40 40', -6144),
    ('2a 40 4a', 18432),
    ('2a 40 4b', -18432),
    ('2a 40 4c', 6144),
    ('2a 4a 40', 18432),
    ('2a 4a 4a', -55296),
    ('2a 4a 4b', 55296),
    ('2a 4a 4c', -18432),
    ('2a 4b 40', -18432),
    ('2a 4b 4a', 55296),
    ('2a 4b 4b', -55296),
    ('2a 4b 4c', 18432),
    ('2a 4c 40', 6144),
    ('2a 4c 4a', -18432),
    ('2a 4c 4b', 18432),
    ('2a 4c 4c', -6144),
    ('2a 5a 3c', 221184),
    ('2a 5b 3c', -221184),
    ('2a 5c 3c', 73728),
    ('2c 3c 5a', -110592),
    ('2c 3c 5b', -110592),
    ('2c 40 40', -6144),
    ('2c 40 4a', 18432),
    ('2c 40 4b', -18432),
    ('2c 40 4c', 6144),
    ('2c 4a 40', 18432),
    ('2c 4a 4a', -55296),
    ('2c 4a 4b', 55296),
    ('2c 4a 4c', -18432),
    ('2c 4b 40', -18432),
    ('2c 4b 4a', 55296),
    ('2c 4b 4b', -55296),
    ('2c 4b 4c', 18432),
    ('2c 4c 40', 6144),
    ('2c 4c 4a', -18432),
    ('2c 4c 4b', 18432),
    ('2c 4c 4c', -6144),
    ('2c 5a 3c', -110592),
    ('2c 5b 3c', -110592),
    ('3a 3c 40', -614400),
    ('3a 3c 4a', 516096),
    ('3a 3c 4b', 147456),
    ('3a 3c 4c', -49152),
    ('3a 40 3c', -589824),
    ('3a 4a 3c', 516096),
    ('3a 4b 3c', 147456),
    ('3a 4c 3c', -73728),
    ('3b 3c 40', -24576),
    ('3b 3c 4a', 73728),
    ('3b 3c 4b', -73728),
    ('3b 3c 4c', 24576),
    ('3b 40 3c', 73728),
    ('3b 4a 3c', 73728),
    ('3b 4b 3c', -73728),
    ('3b 4c 3c', -73728),
    ('3c 2a 5a', 221184),
    ('3c 2a 5b', -221184),
    ('3c 2a 5c', 73728),
    ('3c 2c 5a', -110592),
    ('3c 2c 5b', -110592),
    ('3c 3a 40', -626688),
    ('3c 3a 4a', 552960),
    ('3c 3a 4b', 110592),
    ('3c 3a 4c', -36864),
    ('3c 3c 4a', 147456),
    ('3c 3c 4b', 184320),
    ('5a 2c 3c', -110592),
    ('5b 2c 3c', -110592),
]

G = {'a': -48, 'b': 48, 'c': -16, '0': 16}
XT = {'a': 't', 'b': '(2 * t)', 'c': '(3 * t)', '0': '0'}
X6 = {'a': '(1 / 6)', 'b': '(1 / 3)', 'c': '(1 / 2)', '0': '0'}


def words():
    out = []
    for ws, phi in TABLE:
        w = tuple((int(s[0]), s[1]) for s in ws.split())
        out.append((w, Fraction(phi)))
    return out


def sign(w):
    nodd = sum(1 for k, _ in w if k % 2)
    assert nodd in (0, 2), w
    return 1 if nodd == 2 else -1


def member():
    """[(word, c_w)] with c_w = phi_w s_w."""
    return [(w, phi * sign(w)) for w, phi in words()]


def check():
    M = member()
    assert len(M) == 71 and len(set(w for w, _ in M)) == 71
    pat = Counter(tuple(k for k, _ in w) for w, _ in M)
    assert pat == Counter({(2, 4, 4): 32, (3, 3, 4): 14, (3, 4, 3): 8, (2, 3, 5): 5, (2, 5, 3): 5, (3, 2, 5): 5,
                           (5, 2, 3): 2}), pat
    for w, c in M:
        assert c != 0 and c.denominator == 1
        if tuple(k for k, _ in w) != (2, 4, 4):
            assert any(k % 2 == 1 and l == 'c' for k, l in w), w
    want = {}
    for p in 'ac':
        for q in 'abc0':
            for r in 'abc0':
                want[((2, p), (4, q), (4, r))] = Fraction(24 * G[q] * G[r])
    got = {w: c for w, c in M if tuple(k for k, _ in w) == (2, 4, 4)}
    assert got == want
    return M


def letter(k, x):
    return ('lE %d %s' if k % 2 == 0 else 'lO %d %s') % (k, x)


def term(c, w, X):
    return c, 'RI3 ' + ' '.join('(%s)' % letter(k, X[l]) for k, l in w)


def lin_sum(terms, indent):
    out = []
    for i, (c, t) in enumerate(terms):
        a = abs(c)
        s = ('%d * %s' % (a, t)) if a != 1 else t
        if i == 0:
            out.append(indent + ('-' if c < 0 else '') + s)
        else:
            out.append(indent + ('- ' if c < 0 else '+ ') + s)
    return '\n'.join(out)


HEADER = '''import Mathlib
import Tower.C6.RegLin
import Tower.C6.LemmaNa

/-!
# The Gram rung, step G5 (part 5b): C1a and Lemma N

Written by `tools/gen_lemma_nb.py`.  `fL t` is the integral member of the admissible line family as a combination of 71
regularised words in the real line letters (`lE k x` for even `k`, `lO k x` for odd `k`, at `x = t, 2t, 3t, 0`), with the
coefficients `φ_w s_w` (`s_w = -1` for three even weights, `+1` for two odd ones).  At `t = 1/6` the 39 words outside the
pattern `(2, 4, 4)` contain an odd letter at `x = 1/2` and vanish (`RI3_lO_half_left`, ...), and the 32 others are the
expansion of `RI₃(P, g₄, g₄)` (`RI3_Pax_g4_g4_expand`): **`fL_one_sixth`** (C1a).  With `RI3_Pax_g4_g4`, **`lemmaN`**:
`Q₀₀ = (π/2) f_L(1/6)`.
-/

namespace Tower.C6

open Real

/-- The integral member `f_L(t)`: 71 regularised words in the real line letters. -/
noncomputable def fL (t : ℝ) : ℝ :=
'''

EXPAND_HEAD = '''
/-- `RI₃(P, g₄, g₄)` in the letters: `P = 24 (lE₂(1/6) + lE₂(1/2))`,
`g₄ = -48 lE₄(1/6) + 48 lE₄(1/3) - 16 lE₄(1/2) + 16 lE₄(0)`. -/
theorem RI3_Pax_g4_g4_expand : RI3 RV6.Pax RV6.g4 RV6.g4 =
'''

EXPAND_PROOF = ''' := by
  have hp1 : IsLetter (lE 2 (1 / 6)) := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 6) (by norm_num) (by norm_num)
  have hp2 : IsLetter (lE 2 (1 / 2)) := isLetter_lE (k := 2) le_rfl even_two (x := 1 / 2) (by norm_num) (by norm_num)
  have he4 : Even 4 := ⟨2, rfl⟩
  have hq1 : IsLetter (lE 4 (1 / 6)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 6) (by norm_num) (by norm_num)
  have hq2 : IsLetter (lE 4 (1 / 3)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 3) (by norm_num) (by norm_num)
  have hq3 : IsLetter (lE 4 (1 / 2)) := isLetter_lE (k := 4) (by norm_num) he4 (x := 1 / 2) (by norm_num) (by norm_num)
  have hq4 : IsLetter (lE 4 0) := isLetter_lE_four_zero
  have hG := (((hq1.const_mul (-48)).add (hq2.const_mul 48)).add (hq3.const_mul (-16))).add (hq4.const_mul 16)
  have e : RI3 RV6.Pax RV6.g4 RV6.g4 = RI3 (fun y => 24 * lE 2 (1 / 6) y + 24 * lE 2 (1 / 2) y)
      (fun y => -48 * lE 4 (1 / 6) y + 48 * lE 4 (1 / 3) y + -16 * lE 4 (1 / 2) y + 16 * lE 4 0 y)
      (fun y => -48 * lE 4 (1 / 6) y + 48 * lE 4 (1 / 3) y + -16 * lE 4 (1 / 2) y + 16 * lE 4 0 y) :=
    RI3_congr (fun y hy => by rw [Pax_eq_lE hy]; ring) (fun y hy => by rw [g4_eq_lE hy]; ring)
      (fun y hy => by rw [g4_eq_lE hy]; ring)
  rw [e, '''

TAIL = ''']
  ring

/-- **C1a**: `f_L(1/6) = RI₃(P, g₄, g₄)`. -/
theorem fL_one_sixth : fL (1 / 6) = RI3 RV6.Pax RV6.g4 RV6.g4 := by
  rw [RI3_Pax_g4_g4_expand]
  unfold fL
  rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num, show (3 : ℝ) * (1 / 6) = 1 / 2 by norm_num]
  simp only [RI3_lO_half_left, RI3_lO_half_mid, RI3_lO_half_right]
  ring

/-- **Lemma N**: `Q₀₀ = (π/2) f_L(1/6)`. -/
theorem lemmaN : Q00 = π / 2 * fL (1 / 6) := by
  rw [fL_one_sixth, RI3_Pax_g4_g4]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  first
    | ring1
    | (field_simp; ring1)
    | (field_simp; done)

end Tower.C6
'''


def main():
    M = check()
    fl = lin_sum([term(int(c), w, XT) for w, c in M], '  ')
    exp_terms = []
    for p in 'ac':
        for q in 'abc0':
            for r in 'abc0':
                exp_terms.append(term(24 * G[q] * G[r], ((2, p), (4, q), (4, r)), X6))
    ex = lin_sum(exp_terms, '    ')
    lq = {'a': 'hq1', 'b': 'hq2', 'c': 'hq3', '0': 'hq4'}
    lp = {'a': 'hp1', 'c': 'hp2'}
    rws = ['RI3_lin2_left hp1 hp2 hG hG', 'RI3_lin4_mid hp1 hq1 hq2 hq3 hq4 hG', 'RI3_lin4_mid hp2 hq1 hq2 hq3 hq4 hG']
    for p in 'ac':
        for q in 'abc0':
            rws.append('RI3_lin4_right %s %s hq1 hq2 hq3 hq4' % (lp[p], lq[q]))
    text = HEADER + fl + '\n' + EXPAND_HEAD + ex + EXPAND_PROOF + ',\n    '.join(rws) + TAIL
    open(OUT, 'w').write(text)
    print('wrote %s: %d words, %d expansion terms' % (OUT, len(M), len(exp_terms)))


if __name__ == '__main__':
    main()
