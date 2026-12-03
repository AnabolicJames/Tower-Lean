"""Writes Tower/RV5/Tw5Lat4.lean and Tower/RV5/Tw5Lat2.lean from Tower/RV5/Tw5Lat3.lean: the lattice sums of exponent 4 and 2.

Exponent 4 is Tw5Lat3.lean with the exponent changed; its value at 0 is no longer 0 but pi^4/720.
Exponent 2: the termwise bound 1/(|Im s| n) of the decay lemma is not summable, so that lemma is proved differently
(comparison with a telescoping series); the value at 0 is pi^2/12.
A port by exact replacement; the result is checked by the Lean build, not by this script.
usage (from the root of the repository): python3 tools/gen_tw5lat.py [OUTDIR]      (default Tower/RV5)
"""
import re, sys
src = open('Tower/RV5/Tw5Lat3.lean', encoding='utf-8').read()
body = src[src.index('/-- `(s + 2(n+1))⁻³`. -/'):]
SUP = {2: '²', 4: '⁴'}


def cut(s, start, end):
    a = s.index(start); b = s.index(end, a)
    return s[:a] + s[b:]


def swap(s, pairs):
    """Simultaneous replacement (through placeholders), so that chains like 8 -> 16 -> 32 do not collide."""
    for i, (a, _) in enumerate(pairs):
        assert a in s, a
        s = s.replace(a, f'§{i}§')
    for i, (_, b) in enumerate(pairs):
        s = s.replace(f'§{i}§', b)
    return s


def zero_lemma(k):
    coef, val = {4: ('1 / 8', 'Real.pi ^ 4 / 720'), 2: ('1 / 2', 'Real.pi ^ 2 / 12')}[k]
    zeta, hz = {4: ('Real.pi ^ 4 / 90', 'hasSum_inv_succ_pow_four'), 2: ('Real.pi ^ 2 / 6', 'hasSum_inv_succ_pow_two')}[k]
    return f'''/-- The value at `0`: `2 ζ({k})/2^{k}`. -/
lemma t5Lat{k}_zero : t5Lat{k} 0 = (({val} : ℝ) : ℂ) := by
  have h : ∀ n : ℕ, t5L{k}p 0 n + t5L{k}q 0 n
      = ((({coef} : ℝ) * (((n : ℝ) + 1) ^ {k})⁻¹ : ℝ) : ℂ) := by
    intro n
    simp only [t5L{k}p, t5L{k}q, zero_add, zero_sub]
    rw [show (-(2 * ((n : ℂ) + 1))) ^ {k} = (2 * ((n : ℂ) + 1)) ^ {k} by ring]
    push_cast
    rw [mul_pow, mul_inv]
    ring
  have hz : HasSum (fun n : ℕ => ((({coef} : ℝ) * (((n : ℝ) + 1) ^ {k})⁻¹ : ℝ) : ℂ))
      ((({coef} : ℝ) * ({zeta}) : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr ({hz}.mul_left ({coef}))
  have e : t5Lat{k} 0 = ∑' n : ℕ, ((({coef} : ℝ) * (((n : ℝ) + 1) ^ {k})⁻¹ : ℝ) : ℂ) :=
    tsum_congr h
  rw [e, hz.tsum_eq]
  push_cast
  ring

'''


DECAY2 = '''/-- `∑_{n ≥ 0} (n + 1 + a)⁻² ≤ 1/a` for `a > 0`: comparison with the telescoping series of `1/(n + a)`. -/
lemma sum_inv_sq_shift (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℕ => (((n : ℝ) + 1 + a) ^ 2)⁻¹)
      ∧ ∑' n : ℕ, (((n : ℝ) + 1 + a) ^ 2)⁻¹ ≤ a⁻¹ := by
  have hnn : ∀ n : ℕ, 0 ≤ (((n : ℝ) + 1 + a) ^ 2)⁻¹ := fun n => by positivity
  have hterm : ∀ n : ℕ, (((n : ℝ) + 1 + a) ^ 2)⁻¹
      ≤ ((n : ℝ) + a)⁻¹ - (((n + 1 : ℕ) : ℝ) + a)⁻¹ := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + a := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have e : ((n : ℝ) + a)⁻¹ - (((n + 1 : ℕ) : ℝ) + a)⁻¹
        = (((n : ℝ) + a) * ((n : ℝ) + 1 + a))⁻¹ := by
      push_cast
      field_simp
      ring
    rw [e]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, (((i : ℝ) + 1 + a) ^ 2)⁻¹ ≤ a⁻¹ := by
    intro N
    have h1 : ∑ i ∈ Finset.range N, (((i : ℝ) + 1 + a) ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range N, (((i : ℝ) + a)⁻¹ - (((i + 1 : ℕ) : ℝ) + a)⁻¹) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    have h2 := Finset.sum_range_sub' (fun i : ℕ => ((i : ℝ) + a)⁻¹) N
    have h3 : (0 : ℝ) ≤ ((N : ℝ) + a)⁻¹ := by positivity
    rw [h2] at h1
    simp only [Nat.cast_zero, zero_add] at h1
    linarith
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

lemma norm_inv_sq_le_shift {w : ℂ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (hw : x ≤ ‖w‖)
    (hw' : t ≤ ‖w‖) : ‖(w ^ 2)⁻¹‖ ≤ 4 * ((x + t) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow]
  have h1 : (x + t) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hx hw
  have e : (‖w‖ ^ 2)⁻¹ = 4 * (4 * ‖w‖ ^ 2)⁻¹ := by
    rw [mul_inv]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by norm_num)

/-- The lattice sum with its central term decays at both ends of the strip. -/
lemma t5Lat2_decay : ∃ CF : ℝ, ∀ s : ℂ, |s.re| ≤ 1 → 1 ≤ |s.im| →
    ‖(s ^ 2)⁻¹ + t5Lat2 s‖ * |s.im| ≤ CF := by
  refine ⟨1 + 16, fun s hre him => ?_⟩
  have hs := mem_twStrip_of_abs_re_le hre
  have ht0 : 0 < |s.im| := by linarith
  obtain ⟨hsum, hle⟩ := sum_inv_sq_shift (2 * |s.im|) (by positivity)
  -- the central term
  have hc : ‖(s ^ 2)⁻¹‖ * |s.im| ≤ 1 := by
    have h1 : ‖(s ^ 2)⁻¹‖ ≤ (|s.im| ^ 2)⁻¹ := norm_inv_pow2_le ht0 (Complex.abs_im_le_norm s)
    have h2 : (|s.im| ^ 2)⁻¹ * |s.im| ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos ht0 2), mul_one]
      exact le_self_pow₀ him (by norm_num)
    calc ‖(s ^ 2)⁻¹‖ * |s.im| ≤ (|s.im| ^ 2)⁻¹ * |s.im| := mul_le_mul_of_nonneg_right h1 ht0.le
      _ ≤ 1 := h2
  -- the rest
  have hterm : ∀ n : ℕ, ‖t5L2p s n + t5L2q s n‖
      ≤ 32 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    have e : 4 * ((((n : ℝ) + 1) / 2 + |s.im|) ^ 2)⁻¹
        = 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have e0 : ((n : ℝ) + 1) / 2 + |s.im| = ((n : ℝ) + 1 + 2 * |s.im|) / 2 := by ring
      rw [e0, div_pow, inv_div]; ring
    have hip : (s + 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hiq : (s - 2 * ((n : ℂ) + 1)).im = s.im := by simp
    have hp' : |s.im| ≤ ‖s + 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s + 2 * ((n : ℂ) + 1))
      rwa [hip] at this
    have hq' : |s.im| ≤ ‖s - 2 * ((n : ℂ) + 1)‖ := by
      have := Complex.abs_im_le_norm (s - 2 * ((n : ℂ) + 1))
      rwa [hiq] at this
    have hp : ‖t5L2p s n‖ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have h := norm_inv_sq_le_shift hn ht0 (twLp_lower hs n) hp'
      rw [e] at h
      exact h
    have hq : ‖t5L2q s n‖ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by
      have h := norm_inv_sq_le_shift hn ht0 (twLq_lower hs n) hq'
      rw [e] at h
      exact h
    calc ‖t5L2p s n + t5L2q s n‖ ≤ ‖t5L2p s n‖ + ‖t5L2q s n‖ := norm_add_le _ _
      _ ≤ 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ + 16 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ :=
          add_le_add hp hq
      _ = 32 * (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ := by ring
  have hl : ‖t5Lat2 s‖ ≤ 32 * ∑' n : ℕ, (((n : ℝ) + 1 + 2 * |s.im|) ^ 2)⁻¹ :=
    tsum_of_norm_bounded (hsum.hasSum.mul_left 32) hterm
  have hl' : ‖t5Lat2 s‖ * |s.im| ≤ 16 := by
    have h1 : ‖t5Lat2 s‖ ≤ 32 * (2 * |s.im|)⁻¹ :=
      hl.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    have e : 32 * (2 * |s.im|)⁻¹ * |s.im| = 16 := by
      rw [mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ ht0.ne']
      norm_num
    calc ‖t5Lat2 s‖ * |s.im| ≤ 32 * (2 * |s.im|)⁻¹ * |s.im| :=
          mul_le_mul_of_nonneg_right h1 ht0.le
      _ = 16 := e
  calc ‖(s ^ 2)⁻¹ + t5Lat2 s‖ * |s.im| ≤ (‖(s ^ 2)⁻¹‖ + ‖t5Lat2 s‖) * |s.im| :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) ht0.le
    _ = ‖(s ^ 2)⁻¹‖ * |s.im| + ‖t5Lat2 s‖ * |s.im| := by ring
    _ ≤ 1 + 16 := add_le_add hc hl'

end Tower.RV5
'''


def header(k):
    extra = {4: '''Tw5Lat3.lean with the exponent `4` in place of `3`: differentiable on the strip `twStrip`
(`differentiableOn_t5Lat4`), `2`-periodic together with its central term (`t5Lat4_shift`), `O(1/|Im s|)` together with
its central term at both ends of the strip (`t5Lat4_decay`).  The exponent being even, the value at `0` is not zero:
`t5Lat4_zero : t5Lat4 0 = π⁴/720` (`2 ζ(4)/2⁴`).  It is the right side of the Casoratian identity of the pair
`I₀K₀⁴`, `I₀K₀⁴`.''', 2: '''Tw5Lat3.lean with the exponent `2` in place of `3`: differentiable on the strip `twStrip`
(`differentiableOn_t5Lat2`), `2`-periodic together with its central term (`t5Lat2_shift`), and
`t5Lat2_zero : t5Lat2 0 = π²/12` (`2 ζ(2)/2²`).  The decay `O(1/|Im s|)` (`t5Lat2_decay`) needs another proof here: the
termwise bound of Tw5Lat3.lean would be a harmonic series.  Instead `|s ± 2(n+1)|² ≥ (n + 1 + 2|Im s|)²/16` and
`∑_n (n + 1 + a)⁻² ≤ 1/a` (`sum_inv_sq_shift`, a telescoping comparison).  It is the right side of the Casoratian
identity of the pair `I₀²K₀³`, `I₀²K₀³`.'''}[k]
    return f'''import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Tower.C6.TwMax
import Tower.RV5.Tw5Zeta

/-!
# The lattice sum `∑_{{m ≠ 0}} (s + 2m)⁻{SUP[k]}`

{extra}

Written by `tools/gen_tw5lat.py` from `Tw5Lat3.lean`.
-/

open Complex Set Filter Topology

namespace Tower.RV5

open Tower.C6

'''


def make(k):
    s = body
    s = s.replace('⁻³', '⁻' + SUP[k])
    s = cut(s, 'lemma t5Lat3_zero', '/-- The lattice sum with its central term is `2`-periodic. -/')
    if k == 2:
        s = cut(s, "lemma norm_inv_pow3_le' ", 'lemma t5L3p_norm_le')
        s = cut(s, '/-- The lattice sum with its central term decays at both ends of the strip. -/', 'end Tower.RV5')
        s = s.replace('end Tower.RV5\n', '')
        s = swap(s, [('8 * (((n : ℝ) + 1) ^ 3)⁻¹', '4 * (((n : ℝ) + 1) ^ 2)⁻¹'), ('16 * (((n : ℝ) + 1) ^ 3)⁻¹', '8 * (((n : ℝ) + 1) ^ 2)⁻¹'),
                     ('mul_left 8', 'mul_left 4'), ('mul_left 16', 'mul_left 8'), ('1 < 3', '1 < 2')])
        s = s.replace('^ 3', '^ 2').replace('hw 3)', 'hw 2)').replace('pow_pos hx 3', 'pow_pos hx 2').replace('pow_ne_zero 3', 'pow_ne_zero 2')
    else:
        s = swap(s, [('8 * (((n : ℝ) + 1) ^ 3)⁻¹', '16 * (((n : ℝ) + 1) ^ 4)⁻¹'), ('16 * (((n : ℝ) + 1) ^ 3)⁻¹', '32 * (((n : ℝ) + 1) ^ 4)⁻¹'),
                     ('mul_left 8', 'mul_left 16'), ('mul_left 16', 'mul_left 32'),
                     ('1 + 8 * ∑', '1 + 16 * ∑'), ('8 / |s.im|', '16 / |s.im|'), ('4 / |s.im|', '8 / |s.im|'), ('= 8 * ∑', '= 16 * ∑'),
                     ('≤ 8 * ∑', '≤ 16 * ∑'), ('1 < 3', '1 < 4'), ('1 < 2', '1 < 3'),
                     ('^ 3', '^ 4'), ('^ 2', '^ 3'), ('hw 3)', 'hw 4)'), ('hw 2)', 'hw 3)'), ('pow_pos hx 3', 'pow_pos hx 4'),
                     ('pow_pos ht0 3', 'pow_pos ht0 4'), ('pow_ne_zero 3', 'pow_ne_zero 4')])
    s = s.replace('t5L3p', f't5L{k}p').replace('t5L3q', f't5L{k}q').replace('t5Lat3', f't5Lat{k}').replace('pow3', f'pow{k}')
    marker = '/-- The lattice sum with its central term is `2`-periodic. -/'
    s = s.replace(marker, zero_lemma(k) + marker)
    if k == 2:
        s = s.rstrip('\n') + '\n\n' + DECAY2
    assert ' 3)' not in s.replace('1 < 3)', '') or k == 4, 'leftover exponent'
    return header(k) + s


outdir = sys.argv[1] if len(sys.argv) > 1 else 'Tower/RV5'
for k in (4, 2):
    open(f'{outdir}/Tw5Lat{k}.lean', 'w', encoding='utf-8').write(make(k))
    print(f'wrote {outdir}/Tw5Lat{k}.lean')
