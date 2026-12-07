"""Writes Tower/RV5/Tw5Lat3.lean: the lattice-sum section of Tower/C6/Tw6Max.lean with the exponent 3 in place of 5.

A port by substitution; the result is checked by the Lean build, not by this script.
usage (from the root of the repository): python3 tools/port_tw5lat3.py [OUT.lean]
"""
import sys
src = open('Tower/C6/Tw6Max.lean', encoding='utf-8').read().split('\n')
i0 = next(i for i, l in enumerate(src) if l.startswith('/-- `(s + 2(n+1))⁻⁵`. -/'))
i1 = next(i for i, l in enumerate(src) if l.startswith('/-! ## Growth of the coefficients -/'))
s = '\n'.join(src[i0:i1]).rstrip() + '\n'
subs = [('t6Lp', 't5L3p'), ('t6Lq', 't5L3q'), ('t6Lat', 't5Lat3'), ('norm_inv_pow5_le', 'norm_inv_pow3_le'),
        ('⁻⁵', '⁻³'), ('1 < 5', '1 < 3'), ('1 < 4', '1 < 2'),
        ('^ 5', '^ 3'), ('^ 4', '^ 2'),
        ('pow_pos hx 5', 'pow_pos hx 3'), ('hx.le hw 5)', 'hx.le hw 3)'), ('hx.le hw 4)', 'hx.le hw 2)'),
        ('pow_ne_zero 5', 'pow_ne_zero 3'), ('pow_pos ht0 5', 'pow_pos ht0 3'),
        ('64 *', '16 *'), ('16 /', '4 /'), ('32 /', '8 /'), ('32 *', '8 *'), ('mul_left 64', 'mul_left 16'), ('mul_left 32', 'mul_left 8')]
for a, b in subs:
    assert a in s, a
    s = s.replace(a, b)
header = '''import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax

/-!
# The lattice sum `∑_{m ≠ 0} (s + 2m)⁻³`

The sum of `Tower/C6/Tw6Max.lean` with the exponent `3` in place of `5`, with the same four facts and the same
proofs: differentiable on the strip `twStrip` (`differentiableOn_t5Lat3`), zero at `0` (`t5Lat3_zero`), `2`-periodic
together with its central term (`t5Lat3_shift`), and `O(1/|Im s|)` together with its central term at both ends of the
strip (`t5Lat3_decay`).  It is the right side of the Casoratian identity of a pair of Bessel products `I₀^b K₀^{5-b}`,
`I₀^{b′} K₀^{5-b′}` with `b + b′ = 3`.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

'''
out = sys.argv[1] if len(sys.argv) > 1 else 'Tower/RV5/Tw5Lat3.lean'
open(out, 'w', encoding='utf-8').write(header + s + '\nend Tower.RV5\n')
print(len(s.split('\n')), 'lines of body')
