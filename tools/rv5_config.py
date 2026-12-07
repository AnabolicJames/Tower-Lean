FILES = [('BesselR', 'BesselR'), ('Ladder', 'Ladder'), ('BesselJ', 'WalkInt'), ('CharFun', 'CharFun'), ('CubeLog', 'CubeLog'),
         ('RungA1', 'RungA1'), ('LadderA2', 'LadderA2'), ('TrigA2', 'TrigA2'), ('MellinU', 'MellinU'), ('RungA2P', 'RungA2P'),
         ('PoleM', 'PoleM'), ('RungA2M', 'RungA2M'), ('RungA2N', 'RungA2N'), ('GPoly', 'GPoly'), ('RotRect', 'RotRect'),
         ('RotSides', 'RotSides'), ('RungA2R', 'RungA2R')]
ARG = r'(?:\((?:[^()]|\([^()]*\))*\)|[^\s()^]+)'
SUBS = [
 (r'Fin 5', 'Fin 4'),
 (r'Fin\.sum_univ_five', 'Fin.sum_univ_four'),
 (r'mu6', 'mu5'),
 (r'R62', 'R51'),
 (r'pow_six', 'pow_five'),
 (r'(besselJ0 ' + ARG + r') \^ 6', r'\1 ^ 5'),
 (r'continuous_besselJ0\.pow 6', 'continuous_besselJ0.pow 5'),
 (r'\(continuous_besselJ0\.comp Real\.continuous_exp\)\.pow 6', '(continuous_besselJ0.comp Real.continuous_exp).pow 5'),
 (r'mellM (1 5|2 4|3 3|3 5)\b', lambda m: 'mellM ' + {'1 5': '0 5', '2 4': '1 4', '3 3': '2 3', '3 5': '2 5'}[m.group(1)]),
 (r'8 / 5', '7 / 5'),
 (r'(besselI0 ' + ARG + r') \^ 2 \* (besselI1)', r'\1 * \2'),
 (r'pow_pos \(besselI0_pos (\w+)\) 2', r'besselI0_pos \1'),
 (r'\(continuous_besselI0\.pow 2\)\.mul continuous_besselI1', 'continuous_besselI0.mul continuous_besselI1'),
 (r'\(continuous_besselI0_exp\.pow 2\)\.mul', 'continuous_besselI0_exp.mul'),
]
FILE_SUBS = {'CharFun': [(r'\^ 5', '^ 4')],
  'RungA2P': [
    (r'(besselI0 ' + ARG + r') \^ 2 \* (besselK0 ' + ARG + r' \^ 4)', r'\1 ^ 1 * \2'),
    (r'(besselI0 ' + ARG + r') \^ 3', r'\1 ^ 2'),
    (r'hasDerivAt_pow_mul_pow_of_wronskian 2 4', 'hasDerivAt_pow_mul_pow_of_wronskian 1 4'),
    (r'8 \* besselI0', '7 * besselI0'), (r'8 \* \(besselI0', '7 * (besselI0'), (r'8 \* ∫', '7 * ∫'),
    (r'const_mul 8', 'const_mul 7'),
    (r'integrable_besselIK_exp 2 0', 'integrable_besselIK_exp 1 1'), (r'integrable_besselIK_exp 3 0', 'integrable_besselIK_exp 2 1'),
    (r'besselIK_exp_abs_le_small 3 5', 'besselIK_exp_abs_le_small 2 5'), (r'\(A := Real\.exp 1 \^ 3\)', '(A := Real.exp 1 ^ 2)'),
    (r'pow_nonneg \(Real\.exp_pos 1\)\.le 3', 'pow_nonneg (Real.exp_pos 1).le 2'),
    (r'besselIK_exp_abs_le_large 3 0', 'besselIK_exp_abs_le_large 2 1'), (r'\^ \(3 \+ 0 \+ 2\)', '^ (2 + 1 + 2)')],
  'CubeLog': [(r'= 5 := by\n    rw \[Fin\.sum_univ_five, h, h, h, h, h\]', '= 4 := by\n    rw [Fin.sum_univ_four, h, h, h, h]')]}
REPLACE = {'R62_integrand_le', 'R62_integrand_le_of_le_one', 'pow_six_bound', 'walk_integrand_abs_le_of_one_le',
  'besselJ0_pow_six_mul_le', 'damping_term_le', 'walk_damped_abs_le',
  'besselIK_cube_exp_abs_le_large', 'integrable_besselIK_cube_exp', 'besselJ0_pow_six_exp_abs_le_large', 'integrable_besselJ0_pow_six_exp', 'rungA2M'}; EXTRA_SEEDS = set(); DROP = {'besselJ0_pow_six_mem', 'damping_term_nonneg'}; HEADERS = {}; EXTRA_IMPORTS = {}
HAND_NAMES = ['mu5', 'walkSide', 'R51']

FILE_SUBS['RungA2N'] = [
    (r'6 \* Real\.exp u', '5 * Real.exp u'),
    (r'6 \* \(1 - besselJ0', '5 * (1 - besselJ0'),
    (r'Integrable\.const_mul hb0 6', 'Integrable.const_mul hb0 5'),
    (r'-2 \* u', '-1 * u'),
    (r'-3 \* u', '-2 * u'),
    (r'\(0 : ℝ\) < 2\)', '(0 : ℝ) < 1)'),
    (r'\(0 : ℝ\) < 3\)', '(0 : ℝ) < 2)'),
    (r'besselJE 1 \^ 3', 'besselJE 1 ^ 2'),
    (r'pow_nonneg besselJE_one_nonneg 3', 'pow_nonneg besselJE_one_nonneg 2'),
    (r's < 3', 's < 2'),
    (r'Set\.Ioo \(0 : ℝ\) 3', 'Set.Ioo (0 : ℝ) 2'),
]

REPLACE |= {'gpoly', 'gpoly_ofReal_add', 'gpoly_re', 'gpoly_I_axis_mul', 'gpoly_I_axis_mul_re', 'norm_gpoly_le', 'sidePhi',
            'norm_gpoly_cJ0_hK_le', 'sidePhi_exp_le'}
REPLACE |= {'differentiableAt_gpoly_mul'}

E = r'besselI0 \(Real\.exp x\)'; K = r'besselK0 \(Real\.exp x\)'
FILE_SUBS['RungA2R'] = [
    (r'\(' + E + r' \* ' + K + r' \^ 5\)', 'besselK0 (Real.exp x) ^ 5'),
    (r'\(' + E + r' \^ 2 \* ' + K + r' \^ 4\)', '(besselI0 (Real.exp x) * besselK0 (Real.exp x) ^ 4)'),
    (r'\(' + E + r' \^ 3 \* ' + K + r' \^ 3\)', '(besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3)'),
    (E + r' \^ 1 \* ' + K + r' \^ 5 \* Real\.exp', 'besselI0 (Real.exp x) ^ 0 * besselK0 (Real.exp x) ^ 5 * Real.exp'),
    (E + r' \^ 2 \* ' + K + r' \^ 4 \* Real\.exp', 'besselI0 (Real.exp x) ^ 1 * besselK0 (Real.exp x) ^ 4 * Real.exp'),
    (E + r' \^ 3 \* ' + K + r' \^ 3 \* Real\.exp', 'besselI0 (Real.exp x) ^ 2 * besselK0 (Real.exp x) ^ 3 * Real.exp'),
    (r'integrable_besselIK_exp 1 2 hs0 hs3', 'integrable_besselIK_exp 0 3 hs0 hs3'),
    (r'integrable_besselIK_exp 2 0 hs0 hs3', 'integrable_besselIK_exp 1 1 hs0 hs3'),
    (r'integrable_besselIK_cube_exp hs0 hs3', 'integrable_besselIK23_exp hs0 hs3'),
    (r'  have hs3 : s < 3 := by linarith\n', '  have hs3 : s < 3 := by linarith\n  have hs2 : s < 2 := by linarith\n'),
    (r'integrable_besselJ0_pow_six_exp hs0 hs3', 'integrable_besselJ0_pow_six_exp hs0 hs2'),
    (r'48 / π \^ 4', '42 / π ^ 4'),
    (r'\(48/π⁴\) ∫₀\^∞ I₀\(t\)² I₁\(t\) K₀\(t\)⁵ dt', '(42/π⁴) ∫₀^∞ I₀(t) I₁(t) K₀(t)⁵ dt'),
    (r'x₁ \+ ⋯ \+ x₅', 'x₁ + ⋯ + x₄'),
    (r'μ₆ = \(30/π⁴\) R₆,₂', 'μ₅ = (30/π⁴) R₅,₁'),
    (r'\(30/π⁴\) R₆,₂', '(30/π⁴) R₅,₁'),
    (r'sin\(πs/2\) I₀K₀⁵ - \(30/π⁴\) cos\(πs/2\) I₀²K₀⁴ - \(20/π³\) sin\(πs/2\) I₀³K₀³', 'sin(πs/2) K₀⁵ - (30/π⁴) cos(πs/2) I₀K₀⁴ - (20/π³) sin(πs/2) I₀²K₀³'),
]

# wording of docstrings and names that carry the number of steps
SUBS += [
    (r'\[0,1\]⁵', '[0,1]⁴'), (r'e\(τ₅\)', 'e(τ₄)'), (r'x₁ \+ ⋯ \+ x₅', 'x₁ + ⋯ + x₄'),
    (r'⁶', '⁵'), (r'μ₆', 'μ₅'), (r'R₆,₂', 'R₅,₁'),
    (r'\(I₀² I₁ K₀⁵\)\(e\^u\)', '(I₀ I₁ K₀⁵)(e^u)'), (r'I₀\(t\)² I₁\(t\) K₀\(t\)⁵', 'I₀(t) I₁(t) K₀(t)⁵'),
]
FILE_SUBS['RungA2N'] = [(r'⁶ - 1\| ≤ 6 e\^u', '⁵ - 1| ≤ 5 e^u')] + FILE_SUBS['RungA2N']
FILE_SUBS['RungA2P'] = [
    (r"\(I₀³ K₀⁵\)' = 8 I₀² I₁ K₀⁵ - 5 I₀² K₀⁴/t", "(I₀² K₀⁵)' = 7 I₀ I₁ K₀⁵ - 5 I₀ K₀⁴/t"),
    (r'I₀\(e\^u\)³ K₀\(e\^u\)⁵ e\^\{su\}', 'I₀(e^u)² K₀(e^u)⁵ e^{su}'),
    (r'M₂,₄\(s\) = \(8/5\) P\(s\) \+ \(s/5\) M₃,₅\(s\)', 'M₁,₄(s) = (7/5) P(s) + (s/5) M₂,₅(s)'),
    (r'\(8/5\) P\(s\) → ', '(7/5) P(s) → '),
    (r'besselIK35', 'besselIK25'), (r'phi35', 'phi25'), (r'mellM24_eq', 'mellM14_eq'),
] + FILE_SUBS['RungA2P']
