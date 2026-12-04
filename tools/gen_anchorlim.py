"""Writes Tower/C6/AnchorPsiLim.lean: the Psi-side anchor limit (wave C6-L104)."""
import os
import sys
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_anchorpsi as ga

S, PI, Z5, Z7 = ga.S, ga.PI, ga.Z5, ga.Z7
PT = ga.PT
L = {1: -1 / (6 * PI * S), 2: sp.Rational(-1, 12) - 1 / (36 * PI ** 2 * S ** 2), 3: 1 / (108 * PI ** 3 * S ** 3),
     4: sp.Rational(1, 120) + 1 / (216 * PI ** 4 * S ** 4), 5: -1 / (324 * PI ** 5 * S ** 5)}


def split():
    pq, reg, soft, cs, splits, mks = ga.decompose()
    G = sp.expand(sum(L[K] * soft[K] for K in L))
    sing, g0, rest = 0, 0, 0
    for t in sp.Add.make_args(G):
        e = sp.degree(t * S ** 20, S) - 20 if t.has(S) else 0
        if e < 0:
            sing += t
        elif e == 0:
            g0 += t
        else:
            rest += t
    R = sp.expand(rest / S)
    assert sp.expand(G - (sing + g0 + S * R)) == 0
    return pq, reg, soft, cs, sp.expand(sing), sp.expand(g0), R


def lsing(expr):
    out = []
    for t in sp.Add.make_args(expr):
        c, rest = t.as_coeff_Mul()
        pw = rest.as_powers_dict()
        es, ep, e7, e5 = int(pw.get(S, 0)), int(pw.get(PI, 0)), int(pw.get(Z7, 0)), int(pw.get(Z5, 0))
        assert es < 0 and ep < 0 and e5 == 0 and e7 == 1, t
        out.append((-es, '%s * zr 7 / (π ^ %d * s ^ %d)' % (ga.lnum(c), -ep, -es)))
    out.sort()
    return '\n    + '.join(x for _, x in out)


HEAD = '''import Mathlib
import Tower.C6.AnchorPsiDec

/-!
# The anchor, Ψ-side step 7: the limit `Ψ^S(1/3 - s) - Sing(s) → c₀`

Written by `tools/gen_anchorlim.py`.  The Laurent parts of the soft letters against their partners give
`Σ_K Λ_K·AQ_K = ASing + Ag0 + s·ARS` (**`anchor_G_eq`**), with `ASing` the singular part (`ζ(7)/π⁵` times `s⁻¹, …, s⁻⁴`).  With `psiS_anchor_eq`,
the continuity of the `Pq` part (`continuous_APqS`), of the interior letters at `1/3, 2/3` (`continuousAt_ARegS`) and `kapK_soft`:

**`psiS_anchor_lim`**: `Ψ^S(1/3 - s) - ASing s → 4·APqS 0 + ARegS 0 + ACS 0 + Ag0` as `s → 0⁺`.
-/

namespace Tower.C6

open Real Filter Topology Set
'''


def main():
    pq, reg, soft, cs, sing, g0, R = split()
    out = [HEAD]
    out.append('/-- The singular part of `Ψ^S(1/3 - s)`. -/\nnoncomputable def ASing (s : ℝ) : ℝ :=\n  %s\n' % lsing(sing))
    out.append('/-- The constant of the Laurent part. -/\nnoncomputable def Ag0 : ℝ :=\n  %s\n' % ga.lpoly(g0))
    out.append('noncomputable def ARS (s : ℝ) : ℝ :=\n  %s\n' % ga.lpoly(R))
    out.append('''set_option maxHeartbeats 1600000 in
theorem anchor_G_eq {s : ℝ} (hs : s ≠ 0) :
    LK1 s * AQ1 s + LK2 s * AQ2 s + LK3 s * AQ3 s + LK4 s * AQ4 s + LK5 s * AQ5 s = ASing s + Ag0 + s * ARS s := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  unfold LK1 LK2 LK3 LK4 LK5 AQ1 AQ2 AQ3 AQ4 AQ5 ASing Ag0 ARS
  field_simp
  ring
''')
    # continuity of APqS
    lines = ['theorem continuous_APqS : Continuous APqS := by']
    names = []
    for idx, (c, A, B, a, b, n) in enumerate(pq):
        nm = 'q%d' % idx
        names.append(nm)
        lines.append('  have %s : Continuous (fun s : ℝ => %s * Pq %d %d %s %s %d) :=' % (nm, ga.lnum(c), A, B, PT[a], PT[b], n))
        lines.append('    continuous_const.mul (continuous_Pq_comp %d %d %d (by norm_num) (by norm_num) (by norm_num) (by fun_prop)' % (A, B, n))
        lines.append('      (by fun_prop))')
    chain = names[0]
    for nm in names[1:]:
        chain = '(%s).add %s' % (chain, nm)
    lines += ['  unfold APqS', '  exact %s' % chain]
    out.append('\n'.join(lines) + '\n')
    # continuity of ARegS at 0
    lines = ['theorem continuousAt_ARegS : ContinuousAt ARegS 0 := by']
    keys = sorted(reg)
    names = []
    for (K, p) in keys:
        nm = 'r%d_%d' % (K, p)
        names.append(nm)
        lines += ['  have k%d_%d : ContinuousAt (fun s : ℝ => kap %d %s) 0 := by' % (K, p, K, PT[p]),
                  '    have hd := hasDerivAt_kap %d (x := %d * (1 / 3 - 0)) (by norm_num) (by norm_num)' % (K - 1, p),
                  '    have hc : ContinuousAt (fun s : ℝ => %s) 0 := by fun_prop' % PT[p],
                  '    have h := ContinuousAt.comp (f := fun s : ℝ => %s) (x := 0) hd.continuousAt hc' % PT[p],
                  '    exact h',
                  '  have c%d_%d : Continuous (fun s : ℝ => %s) := by fun_prop' % (K, p, ga.lpoly(reg[(K, p)])),
                  '  have %s : ContinuousAt (fun s : ℝ => kap %d %s * (%s)) 0 :=' % (nm, K, PT[p], ga.lpoly(reg[(K, p)])),
                  '    k%d_%d.mul c%d_%d.continuousAt' % (K, p, K, p)]
    chain = names[0]
    for nm in names[1:]:
        chain = '(%s).add %s' % (chain, nm)
    lines += ['  unfold ARegS', '  exact %s' % chain]
    out.append('\n'.join(lines) + '\n')
    out.append('theorem continuous_ACS : Continuous ACS := by\n  unfold ACS\n  fun_prop\n')
    for K in range(1, 6):
        out.append('theorem continuous_AQ%d : Continuous AQ%d := by\n  unfold AQ%d\n  fun_prop\n' % (K, K, K))
    out.append('theorem continuous_ARS : Continuous ARS := by\n  unfold ARS\n  fun_prop\n')
    ks = ['(kap %d (1 - 3 * s) - LK%d s) * AQ%d s' % (K, K, K) for K in range(1, 6)]
    ksum = ks[0]
    for k in ks[1:]:
        ksum = '(%s + %s)' % (ksum, k)
    main_pf = '''theorem psiS_anchor_lim :
    Tendsto (fun s => PsiS (1 / 3 - s) - ASing s) (𝓝[>] 0) (𝓝 (4 * APqS 0 + ARegS 0 + ACS 0 + Ag0)) := by
  have hc : (0 : ℝ) < 1 / (3 * π) := by positivity
  have hev : (fun s => (4 * APqS s + ARegS s + ACS s) + KSUM + (Ag0 + s * ARS s))
      =ᶠ[𝓝[>] 0] (fun s => PsiS (1 / 3 - s) - ASing s) := by
    filter_upwards [Ioo_mem_nhdsGT hc] with s hs
    obtain ⟨ha0, ha1⟩ := soft_small hs.1 hs.2
    have hs13 : s < 1 / 3 := by linarith
    rw [psiS_anchor_eq hs.1 hs13]
    have hG := anchor_G_eq (ne_of_gt hs.1)
    linear_combination (-1 : ℝ) * hG
  refine Tendsto.congr' hev ?_
  have hF : Tendsto (fun s => 4 * APqS s + ARegS s + ACS s) (𝓝[>] 0) (𝓝 (4 * APqS 0 + ARegS 0 + ACS 0)) := by
    have h1 : ContinuousAt (fun s => 4 * APqS s) 0 := continuousAt_const.mul continuous_APqS.continuousAt
    have h2 : ContinuousAt (fun s => 4 * APqS s + ARegS s) 0 := h1.add continuousAt_ARegS
    have h3 : ContinuousAt (fun s => 4 * APqS s + ARegS s + ACS s) 0 := h2.add continuous_ACS.continuousAt
    exact h3.tendsto.mono_left nhdsWithin_le_nhds
KHAVES
  have hR : Tendsto (fun s => Ag0 + s * ARS s) (𝓝[>] 0) (𝓝 Ag0) := by
    have h : Continuous (fun s => Ag0 + s * ARS s) := continuous_const.add (continuous_id'.mul continuous_ARS)
    exact (h.tendsto' 0 Ag0 (by simp)).mono_left nhdsWithin_le_nhds
  have hall := (hF.add KCHAIN).add hR
  have e : 4 * APqS 0 + ARegS 0 + ACS 0 + Ag0
      = (4 * APqS 0 + ARegS 0 + ACS 0) + ((((0 + 0) + 0) + 0) + 0) + Ag0 := by ring
  rw [e]
  exact hall
'''
    khaves = []
    for K in range(1, 6):
        khaves += ['  have hK%d : Tendsto (fun s => (kap %d (1 - 3 * s) - LK%d s) * AQ%d s) (𝓝[>] 0) (𝓝 0) := by' % (K, K, K, K),
                   '    have h := kap%d_soft.mul ((continuous_AQ%d.tendsto 0).mono_left nhdsWithin_le_nhds)' % (K, K),
                   '    rw [zero_mul] at h',
                   '    exact h']
    kchain = 'hK1'
    for K in range(2, 6):
        kchain = '(%s).add hK%d' % (kchain, K)
    main_pf = main_pf.replace('KSUM', ksum).replace('KHAVES', '\n'.join(khaves)).replace('KCHAIN', '(%s)' % kchain)
    out.append(main_pf)
    out.append('end Tower.C6\n')
    open('Tower/C6/AnchorPsiLim.lean', 'w').write('\n'.join(out))
    return sing, g0


if __name__ == '__main__':
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
    sing, g0 = main()
    print('Sing', sing)
    print('g0', g0)
