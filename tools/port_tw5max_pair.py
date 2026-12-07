"""Writes Tower/RV5/Tw5Max11.lean and Tower/RV5/Tw5Max22.lean from Tower/RV5/Tw5Max23.lean: the pole-dependent part of
the analytic core for the pairs (I0 K0^4, I0 K0^4) and (I0^2 K0^3, I0^2 K0^3).

Pole data A ~ cA e^{ks}/s^{eA}, B ~ cB e^{ks}/s^{eB}.  With U = -s^6 A, V = -s^6 B(-s):
  U V = -lam s^{6-e} - s^6 H,  e = eA + eB - 6,  lam = -cA cB (-1)^{eB},  C(s) = lam sum_m (s+2m)^{-e}.
  11: cA = cB = 24, eA = eB = 5: lam = 576, e = 4.     22: cA = cB = 6, eA = eB = 4: lam = -36, e = 2.
A port by renaming and exact replacements (each asserted to occur once); the result is checked by the Lean build.
usage (from the root of the repository): python3 tools/port_tw5max_pair.py [OUTDIR]      (default Tower/RV5)
"""
import re, sys
src = open('Tower/RV5/Tw5Max23.lean', encoding='utf-8').read()
body0 = src[src.index('structure T5Hyp23'):]
body0 = '/-- The hypotheses of the abstract theorem for five factors, pair %(pair)s: `A` with a pole `%(pA)s`, `B` with a pole\n`%(pB)s`. -/\n' + body0

P = {
 '11': dict(pair='`I₀K₀⁴`, `I₀K₀⁴`', pA='4!/s⁵', pB='4!/s⁵', lat='t5Lat4', e=4, lam=576,
   poleA='24 * Complex.exp (κ * s) / s ^ 5', poleB='24 * Complex.exp (κ * s) / s ^ 5',
   hval='24 * s * Complex.exp (-(κ * s)) * ar - 24 * s * Complex.exp (κ * s) * br - s ^ 6 * ar * br',
   U='- 24 * s * Complex.exp (κ * s)', Uz='- 24 * z * Complex.exp (κ * z)',
   Ue='''  have e : z ^ 6 / z ^ 5 = z := by
    rw [div_eq_iff (pow_ne_zero 5 hz0)]; ring''', Ulc='(-24 * Complex.exp (κ * z)) * e',
   V=None, uv='-(576 * s ^ 2)', uvdoc='`Û V̂ = -4!·4! s² - s⁶ H`',
   zero='((4 * Real.pi ^ 4 / 5 : ℝ) : ℂ)', latzero='Real.pi ^ 4 / 720',
   quad='104 * A 2 * B 2 - 225 * (A 4 * B 2 + A 2 * B 4) = ((4 * Real.pi ^ 4 / 5 : ℝ) : ℂ)',
   quaddoc='`104 A(2)B(2) - 225 (A(4)B(2) + A(2)B(4)) = 4π⁴/5`', casdoc='4!·4! ∑_{m ∈ ℤ} (s + 2m)⁻⁴', sup='⁴'),
 '22': dict(pair='`I₀²K₀³`, `I₀²K₀³`', pA='3!/s⁴', pB='3!/s⁴', lat='t5Lat2', e=2, lam=-36,
   poleA='6 * Complex.exp (κ * s) / s ^ 4', poleB='6 * Complex.exp (κ * s) / s ^ 4',
   hval='-(6 * s ^ 2 * Complex.exp (-(κ * s)) * ar) - 6 * s ^ 2 * Complex.exp (κ * s) * br - s ^ 6 * ar * br',
   U=None,
   V=dict(rhs='- 6 * s ^ 2 * Complex.exp (-(κ * s))', rhsz='- 6 * z ^ 2 * Complex.exp (-(κ * z))', h4='6 * s ^ 2 * Complex.exp (-(κ * s))', op='fun_sub',
          e='''  have e5 : (-z) ^ 4 = z ^ 4 := by ring
  have e : z ^ 6 / z ^ 4 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 4 hz0)]; ring''', lc='(-6 * Complex.exp (-(κ * z))) * e'),
   uv='36 * s ^ 4', uvdoc='`Û V̂ = 3!·3! s⁴ - s⁶ H`',
   zero='((-(3 * Real.pi ^ 2) : ℝ) : ℂ)', latzero='Real.pi ^ 2 / 12',
   quad='104 * A 2 * B 2 - 225 * (A 4 * B 2 + A 2 * B 4) = ((-(3 * Real.pi ^ 2) : ℝ) : ℂ)',
   quaddoc='`104 A(2)B(2) - 225 (A(4)B(2) + A(2)B(4)) = -3π²`', casdoc='-3!·3! ∑_{m ∈ ℤ} (s + 2m)⁻²', sup='²'),
}


def make(tag):
    p = P[tag]; s = body0 % dict(pair=p['pair'], pA=p['pA'], pB=p['pB']); e = p['e']; lam = p['lam']; al = abs(lam)

    def rep(a, b, cnt=1):
        nonlocal s
        assert s.count(a) == cnt, (tag, s.count(a), a[:100])
        s = s.replace(a, b)
    # ---- structure, H, G
    rep('  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 6 * Complex.exp (κ * s) / s ^ 4', '  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + ' + p['poleA'])
    rep('  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 24 * Complex.exp (κ * s) / s ^ 5', '  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + ' + p['poleB'])
    rep('  24 * s * Complex.exp (-(κ * s)) * ar - 6 * s ^ 2 * Complex.exp (κ * s) * br - s ^ 6 * ar * br', '  ' + p['hval'])
    sgn = '-' if lam > 0 else '+'
    rep('  t5Cr A B s + t5H23 Ar Br κ s - 144 * t5Lat3 s', f'  t5Cr A B s + t5H23 Ar Br κ s {sgn} {al} * t5Lat3 s')
    rep('''fun_add (differentiableOn_t5H23 h)).fun_sub
    (differentiableOn_t5Lat3.const_mul 144)''', f'''fun_add (differentiableOn_t5H23 h)).{'fun_sub' if lam > 0 else 'fun_add'}
    (differentiableOn_t5Lat3.const_mul {al})''')
    # ---- U
    if p['U']:
        rep('    t5U A s = -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s) := by', '    t5U A s = -(s ^ 6 * Ar s) ' + p['U'] + ' := by')
        rep('(fun s => -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s))', '(fun s => -(s ^ 6 * Ar s) ' + p['U'] + ')')
        rep('''  have e : z ^ 6 / z ^ 4 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 4 hz0)]; ring''', p['Ue'])
        rep('  show t5U A z = -(z ^ 6 * Ar z) - 6 * z ^ 2 * Complex.exp (κ * z)', '  show t5U A z = -(z ^ 6 * Ar z) ' + p['Uz'])
        rep('  linear_combination (-6 * Complex.exp (κ * z)) * e', '  linear_combination ' + p['Ulc'])
    # ---- V
    if p['V']:
        v = p['V']
        rep('    t5V B s = -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)) := by', '    t5V B s = -(s ^ 6 * Br (-s)) ' + v['rhs'] + ' := by')
        rep('(fun s => -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)))', '(fun s => -(s ^ 6 * Br (-s)) ' + v['rhs'] + ')')
        rep('(fun s : ℂ => 24 * s * Complex.exp (-(κ * s)))', '(fun s : ℂ => ' + v['h4'] + ')')
        rep('    exact ((h3.fun_mul h1).fun_neg).fun_add h4', '    exact ((h3.fun_mul h1).fun_neg).' + v['op'] + ' h4')
        rep('''  have e5 : (-z) ^ 5 = -(z ^ 5) := by ring
  have e : z ^ 6 / -(z ^ 5) = -z := by
    rw [div_neg, neg_inj, div_eq_iff (pow_ne_zero 5 hz0)]; ring''', v['e'])
        rep('  show t5V B z = -(z ^ 6 * Br (-z)) + 24 * z * Complex.exp (-(κ * z))', '  show t5V B z = -(z ^ 6 * Br (-z)) ' + v['rhsz'])
        rep('  linear_combination (-24 * Complex.exp (-(κ * z))) * e', '  linear_combination ' + v['lc'])
    # ---- U V
    rep('/-- `Û V̂ = -3!·4! s³ - s⁶ H`: the exponentials cancel. -/', '/-- ' + p['uvdoc'] + ': the exponentials cancel. -/')
    rep('    t5U A s * t5V B s = -(144 * s ^ 3) - s ^ 6 * t5H23 Ar Br κ s := by', '    t5U A s * t5V B s = ' + p['uv'] + ' - s ^ 6 * t5H23 Ar Br κ s := by')
    rep('  linear_combination (-(144 * s ^ 3)) * he', '  linear_combination (' + p['uv'] + ') * he')
    # ---- right / left: s^6 (C - Cr - H) = lam s^{6-e}
    for (c_, shift) in (('t5C A B s', ''), ('t5C A B (s + 2)', '      rw [t5C_shift]\n')):
        rep(f'    t5Cr A B s + t5H23 Ar Br κ s = {c_} - 144 / s ^ 3 := by', f'    t5Cr A B s + t5H23 Ar Br κ s = {c_} {sgn} {al} / s ^ {e} := by')
    rep('''  have key : t5C A B s - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B s - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3) = s ^ 3 * 144 := by
      simp only [t5C, t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3''', f'''  have key : t5C A B s - t5Cr A B s - t5H23 Ar Br κ s = {lam} / s ^ {e} := by
    rw [eq_div_iff (pow_ne_zero {e} hs')]
    have h3 : s ^ {6 - e} * ((t5C A B s - t5Cr A B s - t5H23 Ar Br κ s) * s ^ {e})
        = s ^ {6 - e} * ({lam}) := by
      simp only [t5C, t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero {6 - e} hs') h3''')
    rep('''  have key : t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3)
        = s ^ 3 * 144 := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3''', f'''  have key : t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s = {lam} / s ^ {e} := by
    rw [eq_div_iff (pow_ne_zero {e} hs')]
    have h3 : s ^ {6 - e} * ((t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s) * s ^ {e})
        = s ^ {6 - e} * ({lam}) := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero {6 - e} hs') h3''')
    rep('  linear_combination (-144 : ℂ) * hlat', f'  linear_combination ({-lam} : ℂ) * hlat')
    # ---- decay
    rep('  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 144 * CF, fun s hre him => ?_⟩', f'  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + {al} * CF, fun s hre him => ?_⟩')
    g0 = s.index('  have hG : t5G23 A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)'); g1 = s.index('/-- The function `t5G23` vanishes on the closed strip `|Re s| ≤ 1`. -/')
    last = f'-({al} * ((s ^ {e})⁻¹ + t5Lat3 s))' if lam > 0 else f'{al} * ((s ^ {e})⁻¹ + t5Lat3 s)'
    lastn = f'-(({al} : ℂ) * ((s ^ {e})⁻¹ + t5Lat3 s))' if lam > 0 else f'({al} : ℂ) * ((s ^ {e})⁻¹ + t5Lat3 s)'
    e6rhs = f'-({al} * (s ^ {e})⁻¹)' if lam > 0 else f'{al} * (s ^ {e})⁻¹'
    s = s[:g0] + f'''  have hG : t5G23 A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)
      + {last} := by
    have h2 := t5U_mul_t5V23 h hs
    have e3 : (s ^ {e})⁻¹ * s ^ 6 = s ^ {6 - e} := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero {e} hs0)]; ring
    have e6 : ({p['uv']} - s ^ 6 * t5H23 Ar Br κ s) / s ^ 6
        = {e6rhs} - t5H23 Ar Br κ s := by
      rw [div_eq_iff (pow_ne_zero 6 hs0)]
      linear_combination ({lam} : ℂ) * e3
    simp only [t5G23]
    rw [h2, e6]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := t5Cr A B s) (b := -(t5U A s * t5V B s / s ^ 6))
    (c := {last})
  have e3 : ‖{lastn}‖ = {al} * ‖(s ^ {e})⁻¹ + t5Lat3 s‖ := by
    rw [{'norm_neg, ' if lam > 0 else ''}norm_mul]; simp
  rw [e3, norm_neg] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

''' + s[g1:]
    # ---- final theorems
    f0 = s.index('/-- **The Casoratian identity for five factors, second pair.**')
    crhs = f'{al} * ((s ^ {e})⁻¹ + t5Lat3 s)' if lam > 0 else f'-({al} * ((s ^ {e})⁻¹ + t5Lat3 s))'
    s = s[:f0] + f'''/-- **The Casoratian identity for five factors, pair {p['pair']}.**  For `0 < Re s < 3/2`,
`∑_{{1 ≤ m ≤ l ≤ 3}} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = {p['casdoc']}`;
the lattice sum is written as its central term plus `t5Lat3`. -/
theorem t5C_eq23 (h : T5Hyp23 A B Ar Br κ) {{s : ℂ}} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    t5C A B s = {crhs} := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := t5G_eq_zero23 h hs
  have hR := t5G_right23 h hs hs0
  simp only [t5G23] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity**: `{lam}` times the lattice sum at `0`. -/
theorem t5CasReg_zero_eq23 (h : T5Hyp23 A B Ar Br κ) :
    t5CasReg 0 (A 2) (A 4) (B 2) (B 4) = {p['zero']} := by
  have h0 := t5G_zero23 h
  have e : t5G23 A B Ar Br κ 0
      = t5CasReg 0 (A 2) (A 4) (B 2) (B 4) {sgn} {al} * t5Lat3 0 := by
    simp only [t5G23, t5Cr, t5H23, t5Hval23, zero_add, neg_zero, mul_zero, Complex.exp_zero]
    ring
  rw [e, t5Lat3_zero] at h0
  have e2 : ({al} : ℂ) * (({p['latzero']} : ℝ) : ℂ) = {'' if lam > 0 else '-'}{p['zero']} := by
    push_cast
    ring
  linear_combination h0 {'+' if lam > 0 else '-'} e2

/-- **The quadratic relation for five factors, pair {p['pair']}, abstractly**:
{p['quaddoc']}. -/
theorem t5_quad_abstract23 (h : T5Hyp23 A B Ar Br κ) :
    {p['quad']} := by
  have h1 := t5CasReg_zero_eq23 h
  rw [t5CasReg_zero] at h1
  exact h1

end core

end Tower.RV5
'''
    # ---- names
    s = s.replace('t5Lat3', p['lat'])
    s = re.sub(r'23\b', tag, s)
    assert '144' not in s and 'Lat3' not in s, tag
    header = f'''import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Cas
import Tower.RV5.Tw5Max
import Tower.RV5.Tw5Lat{e}

/-!
# The Casoratian identity for five Bessel factors, pair {p['pair']}: the analytic core

`Tw5Max23.lean` for other pole data: `A(s) = Aᵣ(s) + {p['pA'].replace('/', ' e^{κs}/')}`, `B(s) = Bᵣ(s) + {p['pB'].replace('/', ' e^{κs}/')}`
(`T5Hyp{tag}`).  The recurrence, the functions `t5U`, `t5V`, `t5Cr`, `t5C`, the growth bounds and the gain of decay are
those of `Tw5Max.lean`.  Here {p['uvdoc']}, the lattice sum is `∑ (s + 2m)⁻{p['sup']}` (`Tw5Lat{e}.lean`), and

**`t5C_eq{tag}`**: `t5C A B s = {p['casdoc']}` on `0 < Re s < 3/2`;
**`t5_quad_abstract{tag}`**: {p['quaddoc']} (the exponent is even, so the lattice sum without its central term does
not vanish at `0`: its value there is `2 ζ({e})/2^{e}`).

Written from `Tw5Max23.lean` by `tools/port_tw5max_pair.py`; the files differ only where the poles enter.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

'''
    return header + s


outdir = sys.argv[1] if len(sys.argv) > 1 else 'Tower/RV5'
for tag in ('11', '22'):
    open(f'{outdir}/Tw5Max{tag}.lean', 'w', encoding='utf-8').write(make(tag))
    print(f'wrote {outdir}/Tw5Max{tag}.lean')
