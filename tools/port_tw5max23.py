"""Writes Tower/RV5/Tw5Max23.lean: the pole-dependent part of Tower/RV5/Tw5Max.lean for the pole data of the pair
I0^2 K0^3, I0 K0^4 (3!/s^4 and 4!/s^5) and the lattice sum of exponent 3.

A port by renaming and exact replacements (each asserted to occur once); the result is checked by the Lean build.
usage (from the root of the repository): python3 tools/port_tw5max23.py [OUT.lean]
"""
import re, sys
src = open('Tower/RV5/Tw5Max.lean', encoding='utf-8').read()
i0 = src.index('/-! ## The hypotheses and the functions -/')
s = src[i0:]
def cut(start, end):
    global s
    a = s.index(start); b = s.index(end, a)
    s = s[:a] + s[b:]
def rep(a, b, cnt=1):
    global s
    assert s.count(a) == cnt, (s.count(a), a[:90])
    s = s.replace(a, b)
# pole-independent definitions and lemmas are used from Tw5Max.lean
cut('/-- `Û(s) = ∑_{l ≥ 1} Pₗ(s) A(s + 2l)`. -/', '/-- The regular part of `-Û V̂ / s⁶`, as a function')
cut('lemma differentiableOn_t5Uhat_comp', 'lemma differentiableOn_t5Hval_comp')
cut('lemma t5C_shift', 'lemma t5G_left')
# names of this file
names = set(re.findall(r'^(?:lemma|theorem) ([^\s({:]+)', s, re.M))
names = {n for n in names if not n.startswith('T5Hyp.')}
for n in sorted(names, key=len, reverse=True):
    s = re.sub(r'(?<![\w.])' + re.escape(n) + r'(?![\w\'])', n + '23', s)
for n in ['t5Hval', 't5H', 't5G', 'T5Hyp']:
    s = re.sub(r'(?<![\w.])' + n + r'(?![\w\'])', n + '23', s)
s = s.replace('differentiableOn_t6Lat', 'differentiableOn_t5Lat3').replace('t6Lat_zero', 't5Lat3_zero').replace('t6Lat_shift', 't5Lat3_shift').replace('t6Lat_decay', 't5Lat3_decay').replace('t6Lat', 't5Lat3')
# ---- structure
rep('/-- The hypotheses of the abstract theorem for five factors: `A` with a pole `4!/s⁵`, `B` with a pole `5!/s⁶`. -/',
    '/-- The hypotheses of the abstract theorem for five factors, second pair: `A` with a pole `3!/s⁴`, `B` with a pole\n`4!/s⁵`. -/')
rep('  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 24 * Complex.exp (κ * s) / s ^ 5', '  poleA : ∀ s : ℂ, 0 < s.re → A s = Ar s + 6 * Complex.exp (κ * s) / s ^ 4')
rep('  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 120 * Complex.exp (κ * s) / s ^ 6', '  poleB : ∀ s : ℂ, 0 < s.re → B s = Br s + 24 * Complex.exp (κ * s) / s ^ 5')
rep('  -(24 * s * Complex.exp (κ * s) * br) - 120 * Complex.exp (-(κ * s)) * ar - s ^ 6 * ar * br',
    '  24 * s * Complex.exp (-(κ * s)) * ar - 6 * s ^ 2 * Complex.exp (κ * s) * br - s ^ 6 * ar * br')
rep('  t5Cr A B s + t5H23 Ar Br κ s + 2880 * t5Lat3 s', '  t5Cr A B s + t5H23 Ar Br κ s - 144 * t5Lat3 s')
rep('''  ((differentiableOn_t5Cr23 h).fun_add (differentiableOn_t5H23 h)).fun_add
    (differentiableOn_t5Lat3.const_mul 2880)''', '''  ((differentiableOn_t5Cr23 h).fun_add (differentiableOn_t5H23 h)).fun_sub
    (differentiableOn_t5Lat3.const_mul 144)''')
# ---- U
rep('    t5U A s = -(s ^ 6 * Ar s) - 24 * s * Complex.exp (κ * s) := by', '    t5U A s = -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s) := by')
rep('  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Ar s) - 24 * s * Complex.exp (κ * s))\n      twStrip := by',
    '  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Ar s) - 6 * s ^ 2 * Complex.exp (κ * s))\n      twStrip := by')
rep('''  have e : z ^ 6 / z ^ 5 = z := by
    rw [div_eq_iff (pow_ne_zero 5 hz0)]; ring
  show t5U A z = -(z ^ 6 * Ar z) - 24 * z * Complex.exp (κ * z)
  rw [t5U, t5Uhat_eq z (A z), hr, hp]
  linear_combination (-24 * Complex.exp (κ * z)) * e''', '''  have e : z ^ 6 / z ^ 4 = z ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 4 hz0)]; ring
  show t5U A z = -(z ^ 6 * Ar z) - 6 * z ^ 2 * Complex.exp (κ * z)
  rw [t5U, t5Uhat_eq z (A z), hr, hp]
  linear_combination (-6 * Complex.exp (κ * z)) * e''')
# ---- V
rep('    t5V B s = -(s ^ 6 * Br (-s)) - 120 * Complex.exp (-(κ * s)) := by', '    t5V B s = -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)) := by')
rep('''  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Br (-s)) - 120 * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 6) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 120 * Complex.exp (-(κ * s))) twStrip := by
      fun_prop
    exact ((h3.fun_mul h1).fun_neg).fun_sub h4''', '''  have hgd : DifferentiableOn ℂ (fun s => -(s ^ 6 * Br (-s)) + 24 * s * Complex.exp (-(κ * s)))
      twStrip := by
    have h1 := h.diffBr'
    have h3 : DifferentiableOn ℂ (fun s : ℂ => s ^ 6) twStrip := by fun_prop
    have h4 : DifferentiableOn ℂ (fun s : ℂ => 24 * s * Complex.exp (-(κ * s))) twStrip := by
      fun_prop
    exact ((h3.fun_mul h1).fun_neg).fun_add h4''')
rep('''  have e6 : (-z) ^ 6 = z ^ 6 := by ring
  have e : z ^ 6 / z ^ 6 = 1 := div_self (pow_ne_zero 6 hz0)
  have eκ : κ * -z = -(κ * z) := mul_neg κ z
  show t5V B z = -(z ^ 6 * Br (-z)) - 120 * Complex.exp (-(κ * z))
  rw [t5V, t5Vhat_eq z (B (-z)), hr, hp, e6, eκ]
  linear_combination (-120 * Complex.exp (-(κ * z))) * e''', '''  have e5 : (-z) ^ 5 = -(z ^ 5) := by ring
  have e : z ^ 6 / -(z ^ 5) = -z := by
    rw [div_neg, neg_inj, div_eq_iff (pow_ne_zero 5 hz0)]; ring
  have eκ : κ * -z = -(κ * z) := mul_neg κ z
  show t5V B z = -(z ^ 6 * Br (-z)) + 24 * z * Complex.exp (-(κ * z))
  rw [t5V, t5Vhat_eq z (B (-z)), hr, hp, e5, eκ]
  linear_combination (-24 * Complex.exp (-(κ * z))) * e''')
rep('''/-- `Û V̂ = 4!·5! s - s⁶ H`: the exponentials cancel. -/''', '''/-- `Û V̂ = -3!·4! s³ - s⁶ H`: the exponentials cancel. -/''')
rep('    t5U A s * t5V B s = 2880 * s - s ^ 6 * t5H23 Ar Br κ s := by', '    t5U A s * t5V B s = -(144 * s ^ 3) - s ^ 6 * t5H23 Ar Br κ s := by')
rep('  linear_combination (2880 * s) * he', '  linear_combination (-(144 * s ^ 3)) * he')
# ---- right / left
rep('    t5Cr A B s + t5H23 Ar Br κ s = t5C A B s + 2880 / s ^ 5 := by', '    t5Cr A B s + t5H23 Ar Br κ s = t5C A B s - 144 / s ^ 3 := by')
rep('''  have key : t5Cr A B s + t5H23 Ar Br κ s - t5C A B s = 2880 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s * ((t5Cr A B s + t5H23 Ar Br κ s - t5C A B s) * s ^ 5) = s * 2880 := by
      simp only [t5C, t5Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ hs' h3
  linear_combination key''', '''  have key : t5C A B s - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B s - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3) = s ^ 3 * 144 := by
      simp only [t5C, t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3
  linear_combination (-1 : ℂ) * key''')
rep('    t5Cr A B s + t5H23 Ar Br κ s = t5C A B (s + 2) + 2880 / s ^ 5 := by', '    t5Cr A B s + t5H23 Ar Br κ s = t5C A B (s + 2) - 144 / s ^ 3 := by')
rep('''  have key : t5Cr A B s + t5H23 Ar Br κ s - t5C A B (s + 2) = 2880 / s ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 hs')]
    have h3 : s * ((t5Cr A B s + t5H23 Ar Br κ s - t5C A B (s + 2)) * s ^ 5)
        = s * 2880 := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination (-1 : ℂ) * h1
    exact mul_left_cancel₀ hs' h3
  linear_combination key''', '''  have key : t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s = 144 / s ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hs')]
    have h3 : s ^ 3 * ((t5C A B (s + 2) - t5Cr A B s - t5H23 Ar Br κ s) * s ^ 3)
        = s ^ 3 * 144 := by
      rw [t5C_shift]
      simp only [t5Cr]
      linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 3 hs') h3
  linear_combination (-1 : ℂ) * key''')
rep('  linear_combination (2880 : ℂ) * hlat', '  linear_combination (-144 : ℂ) * hlat')
# ---- decay assembly
rep('  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 2880 * CF, fun s hre him => ?_⟩', '  refine ⟨3 * (c * CA * CB) + 9 * (c * CA) * (c * CB) + 144 * CF, fun s hre him => ?_⟩')
g0 = s.index('  have hG : t5G23 A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)'); g1 = s.index('/-! ## The maximum modulus principle -/')
s = s[:g0] + '''  have hG : t5G23 A B Ar Br κ s = t5Cr A B s + -(t5U A s * t5V B s / s ^ 6)
      + -(144 * ((s ^ 3)⁻¹ + t5Lat3 s)) := by
    have h2 := t5U_mul_t5V23 h hs
    have e3 : (s ^ 3)⁻¹ * s ^ 6 = s ^ 3 := by
      rw [inv_mul_eq_div, div_eq_iff (pow_ne_zero 3 hs0)]; ring
    have e6 : (-(144 * s ^ 3) - s ^ 6 * t5H23 Ar Br κ s) / s ^ 6
        = -(144 * (s ^ 3)⁻¹) - t5H23 Ar Br κ s := by
      rw [div_eq_iff (pow_ne_zero 6 hs0)]
      linear_combination (144 : ℂ) * e3
    simp only [t5G23]
    rw [h2, e6]
    ring
  have hF := hCF s hre him
  rw [hG]
  have tri := norm_add₃_le (a := t5Cr A B s) (b := -(t5U A s * t5V B s / s ^ 6))
    (c := -(144 * ((s ^ 3)⁻¹ + t5Lat3 s)))
  have e3 : ‖-((144 : ℂ) * ((s ^ 3)⁻¹ + t5Lat3 s))‖ = 144 * ‖(s ^ 3)⁻¹ + t5Lat3 s‖ := by
    rw [norm_neg, norm_mul]; simp
  rw [e3, norm_neg] at tri
  linarith [mul_le_mul_of_nonneg_right tri ht0.le]

''' + s[g1:]
# ---- final theorems
f0 = s.index('/-- **The Casoratian identity for five factors.**')
s = s[:f0] + '''/-- **The Casoratian identity for five factors, second pair.**  For `0 < Re s < 3/2`,
`∑_{1 ≤ m ≤ l ≤ 3} Pₗ(s - 2m) A(s + 2l - 2m) B(2m - s) = 3!·4! ∑_{m ∈ ℤ} (s + 2m)⁻³`;
the lattice sum is written as its central term plus `t5Lat3`. -/
theorem t5C_eq23 (h : T5Hyp23 A B Ar Br κ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 3 / 2) :
    t5C A B s = 144 * ((s ^ 3)⁻¹ + t5Lat3 s) := by
  have hs : s ∈ twStrip := ⟨by linarith, hs1⟩
  have hG := t5G_eq_zero23 h hs
  have hR := t5G_right23 h hs hs0
  simp only [t5G23] at hG
  linear_combination hG - hR

/-- **The constant term of the Casoratian identity**: it vanishes, the lattice sum being odd. -/
theorem t5CasReg_zero_eq23 (h : T5Hyp23 A B Ar Br κ) :
    t5CasReg 0 (A 2) (A 4) (B 2) (B 4) = 0 := by
  have h0 := t5G_zero23 h
  have e : t5G23 A B Ar Br κ 0 = t5CasReg 0 (A 2) (A 4) (B 2) (B 4) := by
    simp only [t5G23, t5Cr, t5H23, t5Hval23, t5Lat3_zero, zero_add, neg_zero, mul_zero,
      Complex.exp_zero]
    ring
  rw [e] at h0
  exact h0

/-- **The quadratic relation for five factors, second pair, abstractly.**  For `A`, `B` the Mellin transforms of
`I₀²K₀³` and `I₀K₀⁴` this is `104 A(2)B(2) = 225 (A(4)B(2) + A(2)B(4))`. -/
theorem t5_quad_abstract23 (h : T5Hyp23 A B Ar Br κ) :
    104 * A 2 * B 2 = 225 * (A 4 * B 2 + A 2 * B 4) := by
  have h1 := t5CasReg_zero_eq23 h
  rw [t5CasReg_zero] at h1
  linear_combination h1

end core

end Tower.RV5
'''
header = '''import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Cas
import Tower.RV5.Tw5Max
import Tower.RV5.Tw5Lat3

/-!
# The Casoratian identity for five Bessel factors, second pair: the analytic core

`Tw5Max.lean` once more, for the other pole data: `A(s) = Aᵣ(s) + 3! e^{κs}/s⁴`, `B(s) = Bᵣ(s) + 4! e^{κs}/s⁵`
(`T5Hyp23`), as for the Mellin transforms of `I₀²K₀³` and `I₀K₀⁴`.  The recurrence, the functions `t5U`, `t5V`,
`t5Cr`, `t5C`, the growth bounds and the gain of decay are those of `Tw5Max.lean` and are used from there; what is
repeated here is the part that depends on the poles.  Now `Û V̂ = -3!·4! s³ - s⁶ H`, the lattice sum is
`∑ (s + 2m)⁻³` (`Tw5Lat3.lean`), and

**`t5C_eq23`**: `t5C A B s = 3!·4! ∑_{m ∈ ℤ} (s + 2m)⁻³` on `0 < Re s < 3/2`;
**`t5_quad_abstract23`**: `104 A(2)B(2) = 225 (A(4)B(2) + A(2)B(4))` (the lattice sum without its central term is
odd, so the constant term vanishes, and no regular part appears).

Written from `Tw5Max.lean` by a script; the two files differ only where the poles enter.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

'''
out = sys.argv[1] if len(sys.argv) > 1 else 'Tower/RV5/Tw5Max23.lean'
open(out, 'w', encoding='utf-8').write(header + s)
print('renamed:', sorted(names)); print(len((header + s).split('\n')), 'lines; leftovers 2880:', s.count('2880'), ' 120:', s.count('120'))
