"""Writes Tower/C6/AnchorKap.lean: the soft letters kappa_K(1 - 3s), K = 1..5, to o(1) (wave C6-L101)."""
import sympy as sp
import os

s, w, PI = sp.symbols('s w PI')
k1 = -w / (6 * PI * s)
KAP = {1: k1}
KAP[2] = sp.Rational(-1, 4) - KAP[1] ** 2
KAP[3] = 2 * KAP[1] * KAP[2]
KAP[4] = 2 * KAP[2] ** 2 - 2 * KAP[1] * KAP[3]
KAP[5] = 6 * KAP[2] * KAP[3] + 2 * KAP[1] * KAP[4]
U_ = 3 * PI * s
W4 = 1 - U_ ** 2 / 3 - U_ ** 4 / 45
# kap_solved shapes (Lean): kap2 = -1/4 - k1*k1, kap3 = 2*k1*k2, kap4 = 2*k2*k2 - 2*k1*k3, kap5 = 6*k2*k3 + 2*k1*k4


def pieces(K):
    F = sp.expand(KAP[K])
    FW = sp.expand(F.subs(w, W4))
    P = sp.Poly(sp.expand(FW * s ** K), s)
    co = {m[0]: c for m, c in zip(P.monoms(), P.coeffs())}
    Lam = sum(co.get(i, 0) * s ** (i - K) for i in range(0, K + 1))
    T = sp.expand(sp.cancel((FW - Lam) / s))
    assert sp.Poly(T, s).degree() >= 0 and all(m[0] >= 0 for m in sp.Poly(T, s).monoms())
    # U = (F(w) - F(W4)) * s^5 / (w - W4), a polynomial in s, w
    Fp = sp.Poly(sp.expand(F * s ** K), w)  # F = sum_j a_j w^j s^{-K}... use w-powers
    U = 0
    for (j,), a in zip(Fp.monoms(), Fp.coeffs()):
        # term a * w^j / s^K  (a may contain s, PI)
        if j == 0:
            continue
        Sj = sum(w ** i * W4 ** (j - 1 - i) for i in range(j))
        U += a * s ** (5 - K) * Sj
    U = sp.expand(U)
    chk = sp.simplify(sp.expand(F - (Lam + s * T + (w - W4) / s ** 5 * U)))
    assert chk == 0, (K, chk)
    for m in sp.Poly(U, s, w).monoms():
        assert m[0] >= 0
    return Lam, T, U


def lean_num(c):
    c = sp.Rational(c)
    if c.q == 1:
        return '(%d : ℝ)' % c.p
    return '((%d : ℝ) / %d)' % (c.p, c.q)


def lean_poly(expr, vars_):
    """sum of c * π^a * s^b * w^d (a may be negative: written as a division by π^|a|)"""
    out = []
    names = {PI: 'π', s: 's', w: 'w'}
    terms = sp.Add.make_args(sp.expand(expr))
    keyed = []
    for t in terms:
        c, rest = t.as_coeff_Mul()
        pw = rest.as_powers_dict() if rest != 1 else {}
        for b in pw:
            assert b in names, (b, t)
        keyed.append((tuple(int(pw.get(v, 0)) for v in [s, w, PI]), sp.Rational(c)))
    keyed.sort()
    for (es, ew, ep), c in keyed:
        f = [lean_num(c)]
        for v, e in [('s', es), ('w', ew)]:
            if e == 1:
                f.append(v)
            elif e > 1:
                f.append('%s ^ %d' % (v, e))
        if ep == 1:
            f.append('π')
        elif ep > 1:
            f.append('π ^ %d' % ep)
        txt = ' * '.join(f)
        if ep < 0:
            txt = '%s / π ^ %d' % (txt, -ep)
        out.append(txt)
    return '\n      + '.join(out) if out else '0'


def lean_lam(Lam):
    terms = []
    for t in sp.Add.make_args(sp.expand(Lam)):
        c, rest = t.as_coeff_Mul()
        num, den = sp.fraction(sp.together(t))
        terms.append('(%s) / (%s)' % (sp.sstr(num).replace('PI', 'π').replace('**', '^'),
                                      sp.sstr(den).replace('PI', 'π').replace('**', '^')))
    return ' + '.join(terms)


HEAD = '''import Mathlib
import Tower.C6.AnchorCot
import Tower.C6.C3Letters

/-!
# The anchor, Ψ-side step 4: the soft letters `κ_K(1 - 3s)`, `K = 1..5`, to `o(1)`

Written by `tools/gen_anchorkap.py`.  With `w = 3πs·cot(3πs)` (`wS`) and `κ₁(1 - 3s) = -w/(6πs)` (`kap_one_soft`), `kap_solved` makes
`κ_K(1 - 3s)` a polynomial in `w/s`.  Substituting `W₄(3πs) = 1 - (3πs)²/3 - (3πs)⁴/45` gives the Laurent part

`Λ₁ = -1/(6πs)`, `Λ₂ = -1/12 - 1/(36π²s²)`, `Λ₃ = 1/(108π³s³)`, `Λ₄ = 1/120 + 1/(216π⁴s⁴)`, `Λ₅ = -1/(324π⁵s⁵)`,

and **`kapK_soft_eq`**: `κ_K(1 - 3s) = Λ_K(s) + s·T_K(s) + vS(s)·U_K(s, w)` with polynomials `T_K`, `U_K` and
`vS = (w - W₄)/s⁵ → 0` (**`tendsto_vS`**, from `ucot_le`, `ucot_ge`).  Hence **`kapK_soft`**: `κ_K(1 - 3s) - Λ_K(s) → 0` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- `w(s) = 3πs·cot(3πs)`. -/
noncomputable def wS (s : ℝ) : ℝ := 3 * π * s * Real.cot (3 * π * s)

/-- `vS(s) = (w(s) - W₄(3πs))/s⁵`. -/
noncomputable def vS (s : ℝ) : ℝ := (wS s - (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45)) / s ^ 5

theorem vS_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :
    -((3 * π) ^ 6 * s / 360) ≤ vS s ∧ vS s ≤ 0 := by
  have h3 : 0 < 3 * π := by positivity
  have hu0 : 0 < 3 * π * s := by positivity
  have hu1 : 3 * π * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hs1.le h3.le
    rwa [mul_one_div_cancel h3.ne'] at h
  have hl := ucot_le hu0 hu1
  have hg := ucot_ge hu0 hu1
  have h5 : 0 < s ^ 5 := by positivity
  unfold vS wS
  constructor
  · rw [le_div_iff₀ h5]
    have e : -((3 * π) ^ 6 * s / 360) * s ^ 5 = -((3 * π * s) ^ 6 / 360) := by ring
    rw [e]
    linarith
  · rw [div_le_iff₀ h5, zero_mul]
    linarith

/-- **`vS(s) → 0`** as `s → 0⁺`. -/
theorem tendsto_vS : Tendsto vS (𝓝[>] 0) (𝓝 0) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hlow : Tendsto (fun s : ℝ => -((3 * π) ^ 6 * s / 360)) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun s : ℝ => -((3 * π) ^ 6 * s / 360)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc'.tendsto' 0 0 (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    exact (vS_bounds hs.1 hs.2).1
  · filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    exact (vS_bounds hs.1 hs.2).2

theorem wS_eq {s : ℝ} (hs : s ≠ 0) :
    wS s = (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) + s ^ 5 * vS s := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs
  unfold vS
  rw [mul_div_cancel₀ _ h5]
  ring

/-- **`w(s) → 1`** as `s → 0⁺`. -/
theorem tendsto_wS : Tendsto wS (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun s => (1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) + s ^ 5 * vS s) =ᶠ[𝓝[>] 0] wS := by
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact (wS_eq (ne_of_gt hs)).symm
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun s : ℝ => 1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun s : ℝ => 1 - (3 * π * s) ^ 2 / 3 - (3 * π * s) ^ 4 / 45) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 1 (by simp))
  have h2 : Tendsto (fun s : ℝ => s ^ 5) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s ^ 5) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto' 0 0 (by simp))
  have h3 := h1.add (h2.mul tendsto_vS)
  rw [zero_mul, add_zero] at h3
  exact h3

/-- **`f = Λ + s·T + vS·U(s, w)` near `0⁺` gives `f - Λ → 0`.** -/
theorem tendsto_soft_of_eq {f Λ T : ℝ → ℝ} {U : ℝ → ℝ → ℝ} (hT : Continuous T)
    (hU : Continuous fun p : ℝ × ℝ => U p.1 p.2)
    (heq : ∀ s, 0 < s → s < 1 / (3 * π) → f s = Λ s + s * T s + vS s * U s (wS s)) :
    Tendsto (fun s => f s - Λ s) (𝓝[>] 0) (𝓝 0) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hev : (fun s => s * T s + vS s * U s (wS s)) =ᶠ[𝓝[>] 0] (fun s => f s - Λ s) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    rw [heq s hs.1 hs.2]
    ring
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun s => s * T s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul hT).tendsto' 0 0 (by simp))
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Tendsto (fun s => U s (wS s)) (𝓝[>] 0) (𝓝 (U 0 1)) :=
    (hU.tendsto (0, 1)).comp (hs0.prodMk_nhds tendsto_wS)
  have h3 := tendsto_vS.mul h2
  rw [zero_mul] at h3
  have h4 := h1.add h3
  rw [add_zero] at h4
  exact h4

theorem soft_small {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) : 0 < 1 - 3 * s ∧ 1 - 3 * s < 1 := by
  have h3 : 0 < 3 * π := by positivity
  have h := (lt_div_iff₀ h3).mp hs1
  have hp := Real.pi_gt_three
  constructor <;> nlinarith
'''

KAPRW = {1: [], 2: ['h2'], 3: ['h3', 'h2'], 4: ['h4', 'h3', 'h2'], 5: ['h5', 'h4', 'h3', 'h2']}


def main():
    out = [HEAD]
    lams = {}
    for K in range(1, 6):
        Lam, T, U = pieces(K)
        lams[K] = (Lam, T, U)
        out.append('/-- `Λ_%d(s)`. -/\nnoncomputable def LK%d (s : ℝ) : ℝ := %s\n' % (K, K, lean_lam(Lam)))
        out.append('noncomputable def TK%d (s : ℝ) : ℝ :=\n  %s\n' % (K, lean_poly(T, [s])))
        out.append('noncomputable def UK%d (s w : ℝ) : ℝ :=\n  %s\n' % (K, lean_poly(U, [s, w])))
        rw = KAPRW[K]
        body = ['theorem kap%d_soft_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / (3 * π)) :' % K,
                '    kap %d (1 - 3 * s) = LK%d s + s * TK%d s + vS s * UK%d s (wS s) := by' % (K, K, K, K),
                '  have hs : s ≠ 0 := hs0.ne\'',
                '  have hp : π ≠ 0 := Real.pi_ne_zero',
                '  have hw : kap 1 (1 - 3 * s) = -wS s / (6 * π * s) := by',
                '    rw [kap_one_soft hs]',
                '    unfold wS',
                '    ring']
        if K >= 2:
            body += ['  obtain ⟨ha0, ha1⟩ := soft_small hs0 hs1',
                     '  obtain ⟨h2, h3, h4, h5, -⟩ := kap_solved ha0 ha1']
            body += ['  rw [%s]' % ', '.join(rw)]
        body += ['  rw [hw]',
                 '  unfold LK%d TK%d UK%d vS' % (K, K, K),
                 '  field_simp',
                 '  ring']
        out.append('set_option maxHeartbeats 1600000 in\n' + '\n'.join(body) + '\n')
        out.append(('/-- **`κ_%d(1 - 3s) - Λ_%d(s) → 0`** as `s → 0⁺`. -/\n'
                    'theorem kap%d_soft : Tendsto (fun s => kap %d (1 - 3 * s) - LK%d s) (𝓝[>] 0) (𝓝 0) :=\n'
                    '  tendsto_soft_of_eq (T := TK%d) (U := UK%d) (by unfold TK%d; fun_prop) (by unfold UK%d; fun_prop)\n'
                    '    (fun s hs0 hs1 => kap%d_soft_eq hs0 hs1)\n') % (K, K, K, K, K, K, K, K, K, K))
    out.append('end Tower.C6\n')
    open('Tower/C6/AnchorKap.lean', 'w').write('\n'.join(out))
    return lams


if __name__ == '__main__':
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
    L = main()
    for K in L:
        print(K, L[K][0])
