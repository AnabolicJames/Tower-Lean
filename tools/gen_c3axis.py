"""Generator of Tower/C6/C3Axis.lean (wave C6-L95): the ring identities Q4_eq, Q6_eq of C3Ring.lean at q = e^{-2πy}.

Evaluation is partial (absolute convergence), so it is carried as the relation `Ev y F a` (`AbsS F` and `evA F y = a`).  Every series
expression is an expression tree; the generator writes the series text, its real mirror and the proof term of `Ev y series mirror`
from the same tree, so the three agree by construction.
"""
import os, re, sys

sys.path.insert(0, os.path.dirname(__file__))
import gen_c3ring as GR
import sympy as sp

ROOT = os.path.join(os.path.dirname(__file__), '..')
OUT = os.path.join(ROOT, 'Tower', 'C6', 'C3Axis.lean')
DS = (1, 2, 3, 6)
NSQ = '(fun n => (n : ℝ) * RV6.sig %d n)'


def qarg(d):
    return 'y' if d == 1 else '(%d * y)' % d


# atom name -> (series text, mirror text, proof term)
ATOMS = {}
for d in DS:
    ATOMS['e2_%d' % d] = ('e2_%d' % d, '(1 - 24 * RV6.qa (RV6.sig 1) %s)' % qarg(d), '(ev_e2_%d hy)' % d)
    ATOMS['e4_%d' % d] = ('e4_%d' % d, '(1 + 240 * RV6.qa (RV6.sig 3) %s)' % qarg(d), '(ev_e4_%d hy)' % d)
    ATOMS['e6_%d' % d] = ('e6_%d' % d, '(1 + (-504) * RV6.qa (RV6.sig 5) %s)' % qarg(d), '(ev_e6_%d hy)' % d)
    ATOMS['th2_%d' % d] = ('theta e2_%d' % d, '((%d) * RV6.qa %s %s)' % (-24 * d, NSQ % 1, qarg(d)), '(ev_th2_%d hy)' % d)
    ATOMS['th4_%d' % d] = ('theta e4_%d' % d, '((%d) * RV6.qa %s %s)' % (240 * d, NSQ % 3, qarg(d)), '(ev_th4_%d hy)' % d)
ATOMS['PsiS'] = ('Tower.RV6.PsiS', 'evA Tower.RV6.PsiS y', '(ev_PsiS hy)')
ATOMS['TAs'] = ('TAs', 'evA TAs y', '(ev_TAs hy)')
ATOMS['TBs'] = ('TBs', 'evA TBs y', '(ev_TBs hy)')
for K, tab in ((2, GR.L2), (4, GR.L4)):
    for y in tab:
        nm = GR.ltext(K, y)
        ATOMS[nm] = (nm, '%sR y' % nm, '(ev_%s hy)' % nm)

CMUL_PF = '(by simp only [map_neg, map_one, map_ofNat])'


def num(c):
    return '(%d : PowerSeries ℝ)' % c, '(%d : ℝ)' % c


def render(t):
    """(series, mirror, proof) of an expression tree"""
    k = t[0]
    if k == 'atom':
        return ATOMS[t[1]]
    if k == 'cmul':
        s, m, p = render(t[2])
        ns, nm = num(t[1])
        return '%s * %s' % (ns, wrap(s)), '%s * %s' % (nm, wrap(m)), '(Ev.cmul (%d) %s %s)' % (t[1], CMUL_PF, p)
    a, b = render(t[1]), render(t[2])
    if k == 'add':
        return '%s + %s' % (a[0], b[0]), '%s + %s' % (a[1], b[1]), '(Ev.add hy %s %s)' % (a[2], b[2])
    if k == 'sub':
        return '%s - %s' % (a[0], wrap(b[0])), '%s - %s' % (a[1], wrap(b[1])), '(Ev.sub hy %s %s)' % (a[2], b[2])
    if k == 'mul':
        return '%s * %s' % (wrapm(a[0]), wrap(b[0])), '%s * %s' % (wrapm(a[1]), wrap(b[1])), '(Ev.mul hy %s %s)' % (a[2], b[2])
    raise ValueError(k)


def wrap(s):
    """parenthesize unless atomic"""
    if re.fullmatch(r'[\w.]+|\(.*\)|evA [\w.]+ y|\w+R y|theta \w+', s) and balanced_outer(s):
        return s
    return '(%s)' % s


def balanced_outer(s):
    if not s.startswith('('):
        return True
    depth = 0
    for i, ch in enumerate(s):
        depth += ch == '('
        depth -= ch == ')'
        if depth == 0 and i < len(s) - 1:
            return False
    return True


def wrapm(s):
    """left factor of a product: products and atoms need no parentheses (left associative)"""
    return s if (' + ' not in top_level(s) and ' - ' not in top_level(s)) else '(%s)' % s


def top_level(s):
    out, depth = [], 0
    for ch in s:
        depth += ch == '('
        depth -= ch == ')'
        out.append(ch if depth == 0 else '#')
    return ''.join(out)


def suml(ts):
    t = ts[0]
    for u in ts[1:]:
        t = ('add', t, u)
    return t


def letter_tree(K, y):
    co = GR.L2[y] if K == 2 else GR.L4[y]
    return suml([('cmul', c, ('atom', 'e%d_%d' % (K, d))) for d, c in co.items()])


def q_tree(terms):
    return suml([('cmul', c, ('mul', ('atom', GR.ltext(*a)), ('atom', GR.ltext(*b)))) for c, a, b in terms])


def rhs_tree(N, basis, coef):
    ts = []
    for c, (nm, _) in zip(coef, basis):
        if c == 0:
            continue
        cc = int(c * N)
        if nm == 'PsiS * (TAs + TBs)':
            ts.append(('mul', ('cmul', cc, ('atom', 'PsiS')), ('add', ('atom', 'TAs'), ('atom', 'TBs'))))
        elif nm.startswith('theta'):
            ts.append(('cmul', cc, ('atom', 'th%s_%s' % (nm[7], nm[9]))))
        else:
            assert nm != '1'
            ts.append(('cmul', cc, ('atom', nm)))
    return suml(ts)


def check_roundtrip(tree, text):
    """the series text of a tree equals the Lean text written by gen_c3ring (up to spaces)"""
    s = render(tree)[0]
    norm = lambda u: re.sub(r'\s+', ' ', u).strip()
    assert norm(s) == norm(text), (s, text)


# --- the hand-written part -------------------------------------------------------------------------------------------------------
HEAD = r'''import Mathlib
import Tower.C6.C3Ring
import Tower.C6.LetterSixZero
import Tower.RV6.AxisEv

/-!
# The Gram rung, C3 step 5a: the ring identities of `C3Ring.lean` on the axis

Written by `tools/gen_c3axis.py`.  The value of a power series at `q = e^{-2πy}` (`evA` of `AxisEv.lean`) is defined when the
coefficients are absolutely summable against `e^{-2πny}` (`AbsS`), so evaluation is carried as the relation **`Ev y F a`**:
`AbsS F ∧ evA F y = a`, closed under sums, products and constant multiples (`Ev.add`, `Ev.mul`, `Ev.sub`, `Ev.cmul`, `Ev.of_cmul`).

The atoms: `E₂(q^d) = 1 - 24 Σ σ₁(n) e^{-2πndy}`, `E₄(q^d)`, and `E₆(q^d) = 1 - 504 Σ σ₅(n) e^{-2πndy}` (**`wE_eq`**: the coefficients of
`E₆ = E₂E₄ - 3θE₄` are `-504 σ₅`, from Mathlib's `q`-expansion of `E₆` and the uniqueness of `q`-series, so `vE = 1 - 504 S5`); `θE₂(q^d)`,
`θE₄(q^d)` through `θ(F(X^d)) = d (θF)(X^d)`; and `Ψ^W`, `T_A`, `T_B` (absolutely convergent by `PsiS_Gamf`, `TAs_e2`, `TBs_e2`).
For each series expression the generator writes the series, its real mirror and the proof of `Ev` from one expression tree.
The results are **`Q4_axis`** and **`Q6_axis`**: the identities `Q4_eq`, `Q6_eq` as identities of real numbers, for every `y > 0`.
-/

namespace Tower.C6

open Real Tower.RV6

/-! ## Evaluation as a relation -/

/-- `F` converges absolutely on the axis and its value at `q = e^{-2πy}` is `a`. -/
abbrev Ev (y : ℝ) (F : PowerSeries ℝ) (a : ℝ) : Prop := AbsS F ∧ evA F y = a

theorem Ev.add {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F + G) (a + b) :=
  ⟨absS_add hF.1 hG.1, by rw [evA_add hF.1 hG.1 hy, hF.2, hG.2]⟩

theorem Ev.mul {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F * G) (a * b) :=
  ⟨absS_mul hF.1 hG.1, by rw [evA_mul hF.1 hG.1 hy, hF.2, hG.2]⟩

theorem Ev.cmul {y : ℝ} (r : ℝ) {c : PowerSeries ℝ} (hc : PowerSeries.C r = c) {F : PowerSeries ℝ} {a : ℝ}
    (hF : Ev y F a) : Ev y (c * F) (r * a) := by
  subst hc
  exact ⟨absS_C_mul r hF.1, by rw [evA_C_mul, hF.2]⟩

theorem Ev.sub {y : ℝ} (hy : 0 < y) {F G : PowerSeries ℝ} {a b : ℝ} (hF : Ev y F a) (hG : Ev y G b) :
    Ev y (F - G) (a - b) := by
  have h := Ev.add hy hF (Ev.cmul (-1) rfl hG)
  have e1 : F + PowerSeries.C (-1 : ℝ) * G = F - G := by
    rw [map_neg, map_one]
    ring
  have e2 : a + -1 * b = a - b := by ring
  rw [e1, e2] at h
  exact h

theorem Ev.of_cmul {y : ℝ} {k : ℝ} (hk : k ≠ 0) {F G : PowerSeries ℝ} {b : ℝ} (h : PowerSeries.C k * F = G)
    (hG : Ev y G b) : Ev y F (k⁻¹ * b) := by
  have e : F = PowerSeries.C k⁻¹ * G := by
    rw [← h, ← mul_assoc, ← map_mul PowerSeries.C, inv_mul_cancel₀ hk, map_one PowerSeries.C, one_mul]
  rw [e]
  exact Ev.cmul k⁻¹ rfl hG

theorem Ev.expand {F : PowerSeries ℝ} {B : ℝ} {K : ℕ} (hB : 0 ≤ B) (hF : ∀ n : ℕ, |cfS F n| ≤ B * (n : ℝ) ^ K)
    (d : ℕ) (hd : d ≠ 0) (y : ℝ) : Ev y (PowerSeries.expand d hd F) (evA F ((d : ℝ) * y)) :=
  ⟨absS_expand hB hF d hd, evA_expand F d hd y⟩

theorem cfS_one_apply (n : ℕ) : cfS (1 : PowerSeries ℝ) n = if n = 0 then 1 else 0 := by
  unfold cfS
  rw [PowerSeries.coeff_one]

theorem ev_one (y : ℝ) : Ev y 1 1 := by
  refine ⟨fun z _ => ?_, ?_⟩
  · refine (hasSum_single 0 (fun n hn => ?_)).summable
    simp [cfS_one_apply, hn]
  · unfold evA RV6.qa
    rw [tsum_eq_single 0 (fun n hn => by simp [cfS_one_apply, hn])]
    simp [cfS_one_apply]

/-! ## The coefficients of `E₆` -/

theorem qa_wE_axis {y : ℝ} (hy : 0 < y) : RV6.qa wE y = -504 * RV6.qa (RV6.sig 5) y := by
  obtain ⟨z, hz, -⟩ := axis_point hy
  have h1 := E6_axis hy z hz
  have h2 := E6ax_axis z hz
  have h3 : E6im y = E6ax y := Complex.ofReal_injective (h1.symm.trans h2)
  rw [E6im_eq_qa hy] at h3
  unfold E6ax at h3
  rw [← RV6.qa_eq_shift (RV6.sig_zero 5) (RV6.summable_qa (RV6.sig_abs_le 5) hy)] at h3
  linarith

/-- **The coefficients of `E₆ - 1` are `-504 σ₅`.** -/
theorem wE_eq (n : ℕ) : wE n = -504 * RV6.sig 5 n := by
  have hP : PolyBdd (fun n => wE n + 504 * RV6.sig 5 n) :=
    polyBdd_add polyBdd_wE (polyBdd_const_mul 504 (polyBdd_sig 5))
  have hq : ∀ y : ℝ, 0 < y → RV6.qa (fun n => wE n + 504 * RV6.sig 5 n) y = 0 := by
    intro y hy
    have h1 := qa_add (polyBdd_summable polyBdd_wE hy) (polyBdd_summable (polyBdd_const_mul 504 (polyBdd_sig 5)) hy)
    have h2 := qa_const_mul 504 (RV6.sig 5) y
    rw [h1, h2, qa_wE_axis hy]
    ring
  have h : wE n + 504 * RV6.sig 5 n = 0 := polyBdd_unique hP hq n
  linarith

/-- `Σ σ₅(n) Xⁿ`. -/
noncomputable def S5 : PowerSeries ℝ := PowerSeries.mk (RV6.sig 5)

theorem WE_eq_S5 : WE = PowerSeries.C (-504 : ℝ) * S5 := by
  ext n
  rw [PowerSeries.coeff_C_mul]
  unfold WE S5
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, wE_eq]

/-- **`E₆ = 1 - 504 Σ σ₅(n) Xⁿ`.** -/
theorem vE_eq_S5 : vE = 1 + PowerSeries.C (-504 : ℝ) * S5 := by
  rw [vE_eq, WE_eq_S5]

/-! ## The atoms -/

theorem nsigk_abs_le (k n : ℕ) : |(n : ℝ) * RV6.sig k n| ≤ 1 * (n : ℝ) ^ (k + 2) := by
  have h := RV6.sig_abs_le k n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg hn]
  calc (n : ℝ) * |RV6.sig k n| ≤ n * (1 * (n : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left h hn
    _ = 1 * (n : ℝ) ^ (k + 2) := by ring

theorem cfS_S5 (n : ℕ) : cfS S5 n = RV6.sig 5 n := by
  unfold cfS S5
  rw [PowerSeries.coeff_mk]

theorem cfS_tS1 (n : ℕ) : cfS (theta S1) n = (n : ℝ) * RV6.sig 1 n := by
  unfold cfS
  rw [coeff_theta, coeff_S1]

theorem cfS_tS3 (n : ℕ) : cfS (theta S3) n = (n : ℝ) * RV6.sig 3 n := by
  unfold cfS
  rw [coeff_theta, coeff_S3]

theorem S5_cfS_le (n : ℕ) : |cfS S5 n| ≤ 1 * (n : ℝ) ^ (5 + 1) := by
  rw [cfS_S5]
  exact RV6.sig_abs_le 5 n

theorem tS1_cfS_le (n : ℕ) : |cfS (theta S1) n| ≤ 1 * (n : ℝ) ^ (1 + 2) := by
  rw [cfS_tS1]
  exact nsigk_abs_le 1 n

theorem tS3_cfS_le (n : ℕ) : |cfS (theta S3) n| ≤ 1 * (n : ℝ) ^ (3 + 2) := by
  rw [cfS_tS3]
  exact nsigk_abs_le 3 n

theorem evA_S5 (y : ℝ) : evA S5 y = RV6.qa (RV6.sig 5) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_S5 n

theorem evA_tS1 (y : ℝ) : evA (theta S1) y = RV6.qa (fun n => (n : ℝ) * RV6.sig 1 n) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_tS1 n

theorem evA_tS3 (y : ℝ) : evA (theta S3) y = RV6.qa (fun n => (n : ℝ) * RV6.sig 3 n) y := by
  unfold evA
  congr 1
  funext n
  exact cfS_tS3 n

theorem theta_xE_C : theta xE = PowerSeries.C (-24 : ℝ) * theta S1 := by
  unfold xE
  rw [theta_sub, theta_one, theta_mul, theta_ofNat]
  simp only [map_neg, map_ofNat]
  ring

theorem theta_uE_C : theta uE = PowerSeries.C (240 : ℝ) * theta S3 := by
  unfold uE
  rw [theta_add, theta_one, theta_mul, theta_ofNat]
  simp only [map_ofNat]
  ring

'''


def atom_lemmas():
    s = ''
    # e2, e4
    for K, base, cst, ser, absn, evn in ((2, 'S1', 24, 'sM', 'absS_M', 'evA_M'), (4, 'S3', 240, 'sN', 'absS_N', 'evA_N')):
        sig = 1 if K == 2 else 3
        op = 'sub' if K == 2 else 'add'
        for d in DS:
            nm = 'e%d_%d' % (K, d)
            val = ATOMS[nm][1][1:-1]
            if d == 1:
                hser = '⟨absS_%s, evA_%s y⟩' % (base, base)
            else:
                hser = '⟨%s%d, %s%d y⟩' % (absn, d, evn, d)
            s += 'theorem ev_%s {y : ℝ} (hy : 0 < y) : Ev y %s (%s) := by\n' % (nm, nm, val)
            s += '  rw [%s_eq]\n' % nm
            s += '  exact Ev.%s hy (ev_one y) (Ev.cmul %d (by simp only [map_ofNat]) %s)\n\n' % (op, cst, hser)
    # e6
    for d in DS:
        nm = 'e6_%d' % d
        val = ATOMS[nm][1][1:-1]
        if d == 1:
            s += 'theorem e6_1_eq\' : e6_1 = 1 + PowerSeries.C (-504 : ℝ) * S5 := vE_eq_S5\n\n'
            s += 'theorem ev_e6_1 {y : ℝ} (hy : 0 < y) : Ev y e6_1 (%s) := by\n' % val
            s += '  rw [e6_1_eq\']\n'
            s += '  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl ⟨absS_of_le S5_cfS_le, evA_S5 y⟩)\n\n'
        else:
            s += 'theorem e6_%d_eq\' : e6_%d = 1 + PowerSeries.C (-504 : ℝ) * PowerSeries.expand %d %s S5 := by\n' % (d, d, d, NE[d])
            s += '  unfold e6_%d\n  rw [vE_eq_S5]\n  simp only [map_add, map_one, map_mul, PowerSeries.expand_C]\n\n' % d
            s += 'theorem ev_e6_%d {y : ℝ} (hy : 0 < y) : Ev y e6_%d (%s) := by\n' % (d, d, val)
            s += '  have h := Ev.expand zero_le_one S5_cfS_le %d %s y\n' % (d, NE[d])
            s += '  rw [Nat.cast_ofNat, evA_S5] at h\n'
            s += '  rw [e6_%d_eq\']\n' % d
            s += '  exact Ev.add hy (ev_one y) (Ev.cmul (-504) rfl h)\n\n'
    # theta e2, theta e4
    for K, base, tb, cst, tle, evt in ((2, 'xE', 'S1', -24, 'tS1_cfS_le', 'evA_tS1'), (4, 'uE', 'S3', 240, 'tS3_cfS_le', 'evA_tS3')):
        for d in DS:
            nm = 'th%d_%d' % (K, d)
            val = ATOMS[nm][1][1:-1]
            c = cst * d
            if d == 1:
                s += 'theorem theta_e%d_1 : theta e%d_1 = PowerSeries.C (%d : ℝ) * theta %s := theta_%s_C\n\n' % (K, K, c, tb, base)
                s += 'theorem ev_th%d_1 {y : ℝ} (hy : 0 < y) : Ev y (theta e%d_1) (%s) := by\n' % (K, K, val)
                s += '  rw [theta_e%d_1]\n' % K
                s += '  exact Ev.cmul (%d) rfl ⟨absS_of_le %s, %s y⟩\n\n' % (c, tle, evt)
            else:
                s += 'theorem theta_e%d_%d : theta e%d_%d = PowerSeries.C (%d : ℝ) * PowerSeries.expand %d %s (theta %s) := by\n' % (
                    K, d, K, d, c, d, NE[d], tb)
                s += '  unfold e%d_%d\n' % (K, d)
                s += '  rw [theta_expand, theta_%s_C, map_mul, PowerSeries.expand_C]\n' % base
                s += '  simp only [map_neg, map_ofNat, Nat.cast_ofNat]\n  ring\n\n'
                s += 'theorem ev_th%d_%d {y : ℝ} (hy : 0 < y) : Ev y (theta e%d_%d) (%s) := by\n' % (K, d, K, d, val)
                s += '  have h := Ev.expand zero_le_one %s %d %s y\n' % (tle, d, NE[d])
                s += '  rw [Nat.cast_ofNat, %s] at h\n' % evt
                s += '  rw [theta_e%d_%d]\n' % (K, d)
                s += '  exact Ev.cmul (%d) rfl h\n\n' % c
    return s


NE = {2: 'two_ne', 3: 'three_ne', 6: 'six_ne'}


def parse_lean_poly(txt):
    """parse a sum `c * (a * b)` / `c * (a)` / `(c) * (...)` of Level6 Gamf form into a tree over atoms x_d, u_d"""
    names = {'x%d' % d: 'e2_%d' % d for d in DS}
    names.update({'u%d' % d: 'e4_%d' % d for d in DS})
    terms = [t.strip() for t in re.sub(r'\s+', ' ', txt).split(' + ')]
    ts = []
    for t in terms:
        m = re.fullmatch(r'\(?(-?\d+)\)? \* \((\w+)(?: \* (\w+))?\)', t)
        assert m, t
        c = int(m.group(1))
        a = ('atom', names[m.group(2)])
        node = a if m.group(3) is None else ('mul', a, ('atom', names[m.group(3)]))
        ts.append(('cmulp', c, node, t.startswith('(')))
    return ts


def gamf_lemma():
    src = open(os.path.join(ROOT, 'Tower', 'RV6', 'Level6.lean')).read()
    m = re.search(r'noncomputable def Gamf \([^)]*\) : PowerSeries ℝ :=\n(.*?)\n\n', src, re.S)
    terms = parse_lean_poly(m.group(1))
    tree = suml([('cmul', c, node) for _, c, node, _ in terms])
    ser, mir, pf = render(tree)
    s = 'theorem ev_Gamf {y : ℝ} (hy : 0 < y) :\n    Ev y (Gamf e2_1 e2_2 e2_3 e2_6 e4_1 e4_2 e4_3 e4_6 e6_1 e6_2 e6_3 e6_6)\n      (%s) := by\n' % mir
    s += '  unfold Gamf\n'
    s += '  exact %s\n\n' % pf
    s += 'theorem absS_PsiS : AbsS Tower.RV6.PsiS :=\n'
    s += '  (Ev.of_cmul (k := 25920) (F := Tower.RV6.PsiS) (by norm_num) (by simp only [map_ofNat]; exact PsiS_Gamf)\n'
    s += '    (ev_Gamf one_pos)).1\n\n'
    return s


def tab_lemmas():
    s = 'theorem ev_neg_e2_1 {y : ℝ} (hy : 0 < y) : Ev y (-e2_1) ((-1) * (1 - 24 * RV6.qa (RV6.sig 1) y)) := by\n'
    s += '  rw [show -e2_1 = PowerSeries.C (-1 : ℝ) * e2_1 by rw [map_neg, map_one]; ring]\n'
    s += '  exact Ev.cmul (-1) rfl (ev_e2_1 hy)\n\n'
    for nm, txt, first, rest in (
            ('TAs', '-5 * e2_1 + 2 * e2_2 - 3 * e2_3 + 30 * e2_6', ('cmul', -5, ('atom', 'e2_1')),
             [('add', 2, 'e2_2'), ('sub', 3, 'e2_3'), ('add', 30, 'e2_6')]),
            ('TBs', '-e2_1 + 10 * e2_2 - 15 * e2_3 + 6 * e2_6', ('pf', 'hn'),
             [('add', 10, 'e2_2'), ('sub', 15, 'e2_3'), ('add', 6, 'e2_6')])):
        s += 'theorem absS_%s : AbsS %s := by\n' % (nm, nm)
        s += '  have hy : (0 : ℝ) < 1 := one_pos\n'
        if first[0] == 'pf':
            s += '  have hn := ev_neg_e2_1 hy\n'
        t = first
        for k, c, a in rest:
            t = (k, t, ('cmul', c, ('atom', a)))
        s += '  have hG : Ev 1 (%s) _ := %s\n' % (txt, render_pf(t))
        s += '  exact (Ev.of_cmul (k := 24) (F := %s) (by norm_num) (by simp only [map_ofNat]; exact %s_e2) hG).1\n\n' % (nm, nm)
    s += 'theorem ev_PsiS {y : ℝ} (hy : 0 < y) : Ev y Tower.RV6.PsiS (evA Tower.RV6.PsiS y) := ⟨absS_PsiS, rfl⟩\n\n'
    s += 'theorem ev_TAs {y : ℝ} (hy : 0 < y) : Ev y TAs (evA TAs y) := ⟨absS_TAs, rfl⟩\n\n'
    s += 'theorem ev_TBs {y : ℝ} (hy : 0 < y) : Ev y TBs (evA TBs y) := ⟨absS_TBs, rfl⟩\n\n'
    return s


def render_pf(t):
    if t[0] == 'pf':
        return t[1]
    if t[0] == 'atom':
        return ATOMS[t[1]][2]
    if t[0] == 'cmul':
        return '(Ev.cmul (%d) %s %s)' % (t[1], CMUL_PF, render_pf(t[2]))
    return '(Ev.%s hy %s %s)' % (t[0], render_pf(t[1]), render_pf(t[2]))


def main():
    out = HEAD + atom_lemmas() + '/-! ## `Ψ^W`, `T_A`, `T_B` -/\n\n' + gamf_lemma() + tab_lemmas()
    out += '/-! ## The letters, `Q4`, `Q6` -/\n\n'
    names = ['Ev', 'Ev.add', 'Ev.mul', 'Ev.cmul', 'Ev.sub', 'Ev.of_cmul', 'Ev.expand', 'ev_one', 'qa_wE_axis', 'wE_eq', 'S5',
             'WE_eq_S5', 'vE_eq_S5', 'theta_xE_C', 'theta_uE_C']
    for K, tab in ((2, GR.L2), (4, GR.L4)):
        for y in tab:
            nm = GR.ltext(K, y)
            ser, mir, pf = render(letter_tree(K, y))
            out += '/-- `%s` at `q = e^{-2πy}`. -/\nnoncomputable def %sR (y : ℝ) : ℝ :=\n  %s\n\n' % (nm, nm, mir)
            out += 'theorem ev_%s {y : ℝ} (hy : 0 < y) : Ev y %s (%sR y) := by\n  unfold %s %sR\n  exact %s\n\n' % (
                nm, nm, nm, nm, nm, pf)
            names += ['%sR' % nm, 'ev_%s' % nm]
    for n in (4, 6):
        D, S, N, terms, basis, coef, mu = GR.solve(n)
        qt = q_tree(terms)
        ser, mir, pf = render(qt)
        out += '/-- `Q%d` at `q = e^{-2πy}`. -/\nnoncomputable def Q%dR (y : ℝ) : ℝ :=\n  %s\n\n' % (n, n, mir)
        out += 'theorem ev_Q%d {y : ℝ} (hy : 0 < y) : Ev y Q%d (Q%dR y) := by\n  unfold Q%d Q%dR\n  exact %s\n\n' % (n, n, n, n, n, pf)
        rt = rhs_tree(N, basis, coef)
        rser, rmir, rpf = render(rt)
        out += 'set_option maxHeartbeats 1000000 in\n'
        out += '/-- **`Q%d_eq` on the axis.** -/\n' % n
        out += 'theorem Q%d_axis {y : ℝ} (hy : 0 < y) :\n    %d * Q%dR y = %s := by\n' % (n, N, n, rmir)
        out += '  have h1 : Ev y ((%d : PowerSeries ℝ) * Q%d) (%d * Q%dR y) := Ev.cmul %d (by simp only [map_ofNat]) (ev_Q%d hy)\n' % (
            N, n, N, n, N, n)
        out += '  have h2 : Ev y (%s) (%s) :=\n    %s\n' % (rser, rmir, rpf)
        out += '  rw [Q%d_eq] at h1\n  exact h1.2.symm.trans h2.2\n\n' % n
        names += ['Q%dR' % n, 'ev_Q%d' % n, 'Q%d_axis' % n]
        # round trip against the C3Ring text
        lean = open(os.path.join(ROOT, 'Tower', 'C6', 'C3Ring.lean')).read()
        m = re.search(r'theorem Q%d_eq : \(%d : PowerSeries ℝ\) \* Q%d = (.*?) := by' % (n, N, n), lean)
        check_roundtrip(rt, m.group(1))
        m = re.search(r'noncomputable def Q%d : PowerSeries ℝ :=\n(.*?)\n\n' % n, lean, re.S)
        check_roundtrip(qt, m.group(1))
    out += 'end Tower.C6\n'
    with open(OUT, 'w') as fh:
        fh.write(out)
    names += ['ev_%s' % a for a in ['e2_%d' % d for d in DS] + ['e4_%d' % d for d in DS] + ['e6_%d' % d for d in DS]
              + ['th2_%d' % d for d in DS] + ['th4_%d' % d for d in DS]]
    names += ['ev_Gamf', 'absS_PsiS', 'ev_neg_e2_1', 'absS_TAs', 'absS_TBs', 'ev_PsiS', 'ev_TAs', 'ev_TBs']
    print('\n'.join(names))


if __name__ == '__main__':
    main()
