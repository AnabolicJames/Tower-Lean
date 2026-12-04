import Mathlib
import Tower.C6.AnchorBern

/-!
# The anchor, Ψ-side step 6: the exact decomposition of `Ψ^S(1/3 - s)`

Written by `tools/gen_anchorpsi.py`.  At `t = 1/3 - s` the points are `p₁ = 1·(1/3 - s)`, `p₂ = 2·(1/3 - s)`, `p₃ = 1 - 3s` (soft) and `0`
(level 1).  Splitting every `PiT`/`PiT0` (`PiT_split_gen`, `PiT0_split_gen`) and writing every `M` as its polynomial (`MK_poly_K_n`):

**`psiS_anchor_eq`**: `Ψ^S(1/3 - s) = 4·APqS s + ARegS s + Σ_{K=1}^{5} κ_K(1 - 3s)·AQ_K s + ACS s` for `0 < s < 1/3`,

where `APqS` is the `Pq` part, `ARegS` collects the letters `κ_K(p₁), κ_K(p₂)` with polynomial coefficients, `AQ_K` are the polynomial partners of
the soft letters and `ACS` the level-1 `κ⁰` part.
-/

namespace Tower.C6

open Real Filter Topology Set

theorem PiT_split_gen (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : 2 ≤ n) {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    PiT A B x y n = 4 * Pq A B x y n + 2 * kap A x * MK B y n + 2 * kap B y * MK A x n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact PiT_split i j m hx0 hx1 hy0 hy1

theorem PiT0_split_gen (A B n : ℕ) (hA : Even A) (hA1 : 1 ≤ A) (hB : 1 ≤ B) (hn : A + 2 ≤ n) {y : ℝ} (hy0 : 0 < y)
    (hy1 : y < 1) :
    PiT0 A B y n = 4 * Pq A B 0 y n + 2 * kap0 A * MK B y n + 2 * kap B y * MK A 0 n := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact PiT0_split i j n hA (by omega) hy0 hy1

theorem continuous_Pq_gen (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + B ≤ n) :
    Continuous (fun p : ℝ × ℝ => Pq A B p.1 p.2 n) := by
  obtain ⟨i, rfl⟩ : ∃ i, A = i + 1 := ⟨A - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, B = j + 1 := ⟨B - 1, by omega⟩
  exact continuous_Pq i j n (by omega)

theorem continuous_Pq_comp (A B n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : A + B ≤ n) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun s => Pq A B (f s) (g s) n) := by
  have h := (continuous_Pq_gen A B n hA hB hn).comp (hf.prodMk hg)
  exact h

/-- The `Pq` part of `Ψ^S(1/3 - s)`. -/
noncomputable def APqS (s : ℝ) : ℝ :=
  (110592 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4
  + (-331776 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4
  + (221184 : ℝ) * Pq 1 3 (1 * (1 / 3 - s)) (1 - 3 * s) 4
  + (-110592 : ℝ) * Pq 1 3 (2 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4
  + (221184 : ℝ) * Pq 1 3 (2 * (1 / 3 - s)) (1 - 3 * s) 4
  + (36864 : ℝ) * Pq 1 3 (1 - 3 * s) (1 * (1 / 3 - s)) 4
  + (331776 : ℝ) * Pq 1 3 (1 - 3 * s) (2 * (1 / 3 - s)) 4
  + (-294912 : ℝ) * Pq 2 2 0 (1 * (1 / 3 - s)) 4
  + (18432 : ℝ) * Pq 2 2 0 (2 * (1 / 3 - s)) 4
  + (184320 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 4
  + (-147456 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4
  + (73728 : ℝ) * Pq 2 2 (1 * (1 / 3 - s)) (1 - 3 * s) 4
  + (-9216 : ℝ) * Pq 2 2 (2 * (1 / 3 - s)) (2 * (1 / 3 - s)) 4
  + (-516096 : ℝ) * Pq 2 2 (2 * (1 / 3 - s)) (1 - 3 * s) 4
  + (221184 : ℝ) * Pq 1 5 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6
  + (-147456 : ℝ) * Pq 1 5 (1 * (1 / 3 - s)) (1 - 3 * s) 6
  + (-147456 : ℝ) * Pq 1 5 (2 * (1 / 3 - s)) (1 - 3 * s) 6
  + (-221184 : ℝ) * Pq 1 5 (1 - 3 * s) (2 * (1 / 3 - s)) 6
  + (12288 : ℝ) * Pq 2 4 0 (1 * (1 / 3 - s)) 6
  + (24576 : ℝ) * Pq 2 4 0 (2 * (1 / 3 - s)) 6
  + (10240 : ℝ) * Pq 2 4 0 (1 - 3 * s) 6
  + (294912 : ℝ) * Pq 4 2 0 (1 * (1 / 3 - s)) 6
  + (110592 : ℝ) * Pq 2 4 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6
  + (36864 : ℝ) * Pq 2 4 (1 * (1 / 3 - s)) (1 - 3 * s) 6
  + (184320 : ℝ) * Pq 4 2 0 (2 * (1 / 3 - s)) 6
  + (700416 : ℝ) * Pq 2 4 (2 * (1 / 3 - s)) (1 - 3 * s) 6
  + (-4096 : ℝ) * Pq 4 2 0 (1 - 3 * s) 6
  + (-12288 : ℝ) * Pq 2 4 (1 - 3 * s) (1 * (1 / 3 - s)) 6
  + (749568 : ℝ) * Pq 2 4 (1 - 3 * s) (2 * (1 / 3 - s)) 6
  + ((-14336 : ℝ) / 5) * Pq 2 4 (1 - 3 * s) (1 - 3 * s) 6
  + (-55296 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (1 * (1 / 3 - s)) 6
  + (110592 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6
  + (-73728 : ℝ) * Pq 3 3 (1 * (1 / 3 - s)) (1 - 3 * s) 6
  + (-27648 : ℝ) * Pq 3 3 (2 * (1 / 3 - s)) (2 * (1 / 3 - s)) 6
  + (-1069056 : ℝ) * Pq 3 3 (2 * (1 / 3 - s)) (1 - 3 * s) 6
  + ((-17408 : ℝ) / 5) * Pq 3 3 (1 - 3 * s) (1 - 3 * s) 6

/-- The interior letters `κ_K(p₁)`, `κ_K(p₂)` with their polynomial partners. -/
noncomputable def ARegS (s : ℝ) : ℝ :=
  kap 1 (1 * (1 / 3 - s)) * ((-61440 : ℝ) * zr 7 / π ^ 4
    + (16384 : ℝ) * zr 5 / π ^ 2
    + (2211840 : ℝ) * s * zr 7 / π ^ 4
    + (-423936 : ℝ) * s * zr 5 / π ^ 2
    + (-11612160 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (2267136 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (16588800 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-3428352 : ℝ) * s ^ 3 * zr 5 / π ^ 2)
  + kap 1 (2 * (1 / 3 - s)) * ((-4096 : ℝ) * zr 5 / π ^ 2
    + (1658880 : ℝ) * s * zr 7 / π ^ 4
    + (-350208 : ℝ) * s * zr 5 / π ^ 2
    + (-14929920 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (3041280 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (29859840 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-5861376 : ℝ) * s ^ 3 * zr 5 / π ^ 2)
  + kap 2 (1 * (1 / 3 - s)) * ((34816 : ℝ) * zr 7 / π ^ 3
    + ((-16384 : ℝ) / 3) * zr 5 / π ^ 1
    + (-122880 : ℝ) * s * zr 7 / π ^ 3
    + (49152 : ℝ) * s * zr 5 / π ^ 1
    + (-691200 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (-368640 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (9676800 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (1474560 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-17832960 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (-1990656 : ℝ) * s ^ 4 * zr 5 / π ^ 1)
  + kap 2 (2 * (1 / 3 - s)) * ((110592 : ℝ) * zr 7 / π ^ 3
    + ((-34816 : ℝ) / 5) * zr 5 / π ^ 1
    + (-8192 : ℝ) * s * zr 5 / π ^ 1
    + (-23639040 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (2285568 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (141834240 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (-13934592 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-212751360 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (21123072 : ℝ) * s ^ 4 * zr 5 / π ^ 1)
  + kap 3 (1 * (1 / 3 - s)) * (((-20480 : ℝ) / 3) * zr 7 / π ^ 2
    + ((8192 : ℝ) / 9) * zr 5
    + (68608 : ℝ) * s * zr 7 / π ^ 2
    + ((-16384 : ℝ) / 3) * s * zr 5
    + (307200 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (-40960 : ℝ) * s ^ 2 * zr 5
    + (-5621760 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (417792 : ℝ) * s ^ 3 * zr 5
    + (20044800 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-1179648 : ℝ) * s ^ 4 * zr 5
    + (-21731328 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + (1105920 : ℝ) * s ^ 5 * zr 5)
  + kap 3 (2 * (1 / 3 - s)) * ((5120 : ℝ) * zr 7 / π ^ 2
    + ((-4096 : ℝ) / 3) * zr 5
    + (801792 : ℝ) * s * zr 7 / π ^ 2
    + ((-192512 : ℝ) / 5) * s * zr 5
    + (-184320 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (24576 : ℝ) * s ^ 2 * zr 5
    + (-71884800 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (3022848 : ℝ) * s ^ 3 * zr 5
    + (325969920 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-13492224 : ℝ) * s ^ 4 * zr 5
    + (-392159232 : ℝ) * s ^ 5 * zr 7 / π ^ 2
    + ((80289792 : ℝ) / 5) * s ^ 5 * zr 5)
  + kap 4 (1 * (1 / 3 - s)) * ((27648 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-1244160 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (4478976 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (-4478976 : ℝ) * s ^ 6 * zr 7 / π ^ 1)
  + kap 4 (2 * (1 / 3 - s)) * (((1617920 : ℝ) / 189) * zr 7 / π ^ 1
    + ((20480 : ℝ) / 3) * s * zr 7 / π ^ 1
    + (-1673216 : ℝ) * s ^ 2 * zr 7 / π ^ 1
    + (-40960 : ℝ) * s ^ 3 * zr 7 / π ^ 1
    + (75847680 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + (-273162240 : ℝ) * s ^ 5 * zr 7 / π ^ 1
    + (273272832 : ℝ) * s ^ 6 * zr 7 / π ^ 1)
  + kap 5 (2 * (1 / 3 - s)) * (((57344 : ℝ) / 81) * zr 7
    + ((3481600 : ℝ) / 189) * s * zr 7
    + ((-40960 : ℝ) / 3) * s ^ 2 * zr 7
    + ((-3039232 : ℝ) / 3) * s ^ 3 * zr 7
    + (40960 : ℝ) * s ^ 4 * zr 7
    + (26910720 : ℝ) * s ^ 5 * zr 7
    + (-80658432 : ℝ) * s ^ 6 * zr 7
    + ((483508224 : ℝ) / 7) * s ^ 7 * zr 7)

/-- The partner of the soft letter `κ_1(1 - 3s)`. -/
noncomputable def AQ1 (s : ℝ) : ℝ :=
  (61440 : ℝ) * zr 7 / π ^ 4
    + ((-32768 : ℝ) / 3) * zr 5 / π ^ 2
    + (-552960 : ℝ) * s * zr 7 / π ^ 4
    + (116736 : ℝ) * s * zr 5 / π ^ 2
    + (-3317760 : ℝ) * s ^ 2 * zr 7 / π ^ 4
    + (645120 : ℝ) * s ^ 2 * zr 5 / π ^ 2
    + (13271040 : ℝ) * s ^ 3 * zr 7 / π ^ 4
    + (-2691072 : ℝ) * s ^ 3 * zr 5 / π ^ 2

/-- The partner of the soft letter `κ_2(1 - 3s)`. -/
noncomputable def AQ2 (s : ℝ) : ℝ :=
  ((-678656 : ℝ) / 15) * zr 7 / π ^ 3
    + ((53248 : ℝ) / 15) * zr 5 / π ^ 1
    + (-839680 : ℝ) * s * zr 7 / π ^ 3
    + (81920 : ℝ) * s * zr 5 / π ^ 1
    + (3829248 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + (-331776 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (14441472 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + (-1400832 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (-44057088 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (4091904 : ℝ) * s ^ 4 * zr 5 / π ^ 1

/-- The partner of the soft letter `κ_3(1 - 3s)`. -/
noncomputable def AQ3 (s : ℝ) : ℝ :=
  (30720 : ℝ) * zr 7 / π ^ 2
    + ((-1305088 : ℝ) / 5) * s * zr 7 / π ^ 2
    + ((53248 : ℝ) / 5) * s * zr 5
    + (-2334720 : ℝ) * s ^ 2 * zr 7 / π ^ 2
    + (49152 : ℝ) * s ^ 2 * zr 5
    + (6718464 : ℝ) * s ^ 3 * zr 7 / π ^ 2
    + (-221184 : ℝ) * s ^ 3 * zr 5
    + (23404032 : ℝ) * s ^ 4 * zr 7 / π ^ 2
    + (-552960 : ℝ) * s ^ 4 * zr 5
    + ((-269816832 : ℝ) / 5) * s ^ 5 * zr 7 / π ^ 2
    + ((7299072 : ℝ) / 5) * s ^ 5 * zr 5

/-- The partner of the soft letter `κ_4(1 - 3s)`. -/
noncomputable def AQ4 (s : ℝ) : ℝ :=
  ((-12141568 : ℝ) / 2835) * zr 7 / π ^ 1
    + ((-757760 : ℝ) / 9) * s * zr 7 / π ^ 1
    + ((5221888 : ℝ) / 15) * s ^ 2 * zr 7 / π ^ 1
    + ((6184960 : ℝ) / 3) * s ^ 3 * zr 7 / π ^ 1
    + (-4975104 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + ((-50715648 : ℝ) / 5) * s ^ 5 * zr 7 / π ^ 1
    + ((106933248 : ℝ) / 5) * s ^ 6 * zr 7 / π ^ 1

/-- The partner of the soft letter `κ_5(1 - 3s)`. -/
noncomputable def AQ5 (s : ℝ) : ℝ :=
  ((-991232 : ℝ) / 189) * s * zr 7
    + ((-81920 : ℝ) / 3) * s ^ 2 * zr 7
    + (106496 : ℝ) * s ^ 3 * zr 7
    + (409600 : ℝ) * s ^ 4 * zr 7
    + (-811008 : ℝ) * s ^ 5 * zr 7
    + (-1548288 : ℝ) * s ^ 6 * zr 7
    + ((19021824 : ℝ) / 7) * s ^ 7 * zr 7

/-- The level-1 `κ⁰` part. -/
noncomputable def ACS (s : ℝ) : ℝ :=
  ((704 : ℝ) / 9) * zr 7 / π ^ 3
    + ((-40960 : ℝ) / 1701) * zr 7 / π ^ 1
    + ((-1664 : ℝ) / 9) * zr 5 / π ^ 1
    + ((5120 : ℝ) / 3) * s * zr 7 / π ^ 3
    + ((-1024 : ℝ) / 27) * s * zr 7 / π ^ 1
    + (2048 : ℝ) * s * zr 5 / π ^ 1
    + (17280 : ℝ) * s ^ 2 * zr 7 / π ^ 3
    + ((50048 : ℝ) / 45) * s ^ 2 * zr 7 / π ^ 1
    + (3072 : ℝ) * s ^ 2 * zr 5 / π ^ 1
    + (-211200 : ℝ) * s ^ 3 * zr 7 / π ^ 3
    + ((32768 : ℝ) / 9) * s ^ 3 * zr 7 / π ^ 1
    + (-12288 : ℝ) * s ^ 3 * zr 5 / π ^ 1
    + (385920 : ℝ) * s ^ 4 * zr 7 / π ^ 3
    + (-14720 : ℝ) * s ^ 4 * zr 7 / π ^ 1
    + ((-54528 : ℝ) / 5) * s ^ 5 * zr 7 / π ^ 1
    + ((189696 : ℝ) / 5) * s ^ 6 * zr 7 / π ^ 1

set_option maxHeartbeats 1600000 in
theorem psiS_anchor_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 3) :
    PsiS (1 / 3 - s) = 4 * APqS s + ARegS s + kap 1 (1 - 3 * s) * AQ1 s + kap 2 (1 - 3 * s) * AQ2 s
      + kap 3 (1 - 3 * s) * AQ3 s + kap 4 (1 - 3 * s) * AQ4 s + kap 5 (1 - 3 * s) * AQ5 s + ACS s := by
  have p1a : 0 < 1 * (1 / 3 - s) := by linarith
  have p1b : 1 * (1 / 3 - s) < 1 := by linarith
  have p2a : 0 < 2 * (1 / 3 - s) := by linarith
  have p2b : 2 * (1 / 3 - s) < 1 := by linarith
  have p3a : 0 < 1 - 3 * s := by linarith
  have p3b : 1 - 3 * s < 1 := by linarith
  unfold PsiS
  rw [show (3 : ℝ) * (1 / 3 - s) = 1 - 3 * s by ring]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p1a p1b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p2a p2b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p3a p3b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p2a p2b p1a p1b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p2a p2b p3a p3b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p3a p3b p1a p1b]
  rw [PiT_split_gen 1 3 4 (by norm_num) (by norm_num) (by norm_num) p3a p3b p2a p2b]
  rw [PiT0_split_gen 2 2 4 (by decide) (by norm_num) (by norm_num) (by norm_num) p1a p1b]
  rw [PiT0_split_gen 2 2 4 (by decide) (by norm_num) (by norm_num) (by norm_num) p2a p2b]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p1a p1b]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p2a p2b]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) p1a p1b p3a p3b]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) p2a p2b p2a p2b]
  rw [PiT_split_gen 2 2 4 (by norm_num) (by norm_num) (by norm_num) p2a p2b p3a p3b]
  rw [PiT_split_gen 1 5 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p2a p2b]
  rw [PiT_split_gen 1 5 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p3a p3b]
  rw [PiT_split_gen 1 5 6 (by norm_num) (by norm_num) (by norm_num) p2a p2b p3a p3b]
  rw [PiT_split_gen 1 5 6 (by norm_num) (by norm_num) (by norm_num) p3a p3b p2a p2b]
  rw [PiT0_split_gen 2 4 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p1a p1b]
  rw [PiT0_split_gen 2 4 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p2a p2b]
  rw [PiT0_split_gen 2 4 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p3a p3b]
  rw [PiT0_split_gen 4 2 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p1a p1b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p2a p2b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p3a p3b]
  rw [PiT0_split_gen 4 2 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p2a p2b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p2a p2b p3a p3b]
  rw [PiT0_split_gen 4 2 6 (by decide) (by norm_num) (by norm_num) (by norm_num) p3a p3b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p3a p3b p1a p1b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p3a p3b p2a p2b]
  rw [PiT_split_gen 2 4 6 (by norm_num) (by norm_num) (by norm_num) p3a p3b p3a p3b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p1a p1b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p2a p2b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p1a p1b p3a p3b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p2a p2b p2a p2b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p2a p2b p3a p3b]
  rw [PiT_split_gen 3 3 6 (by norm_num) (by norm_num) (by norm_num) p3a p3b p3a p3b]
  rw [MK_poly_1_4 p1a.le p1b.le]
  rw [MK_poly_1_4 p2a.le p2b.le]
  rw [MK_poly_1_4 p3a.le p3b.le]
  rw [MK_poly_1_6 p1a.le p1b.le]
  rw [MK_poly_1_6 p2a.le p2b.le]
  rw [MK_poly_1_6 p3a.le p3b.le]
  rw [MK_poly_2_4 (le_refl (0 : ℝ)) zero_le_one]
  rw [MK_poly_2_4 p1a.le p1b.le]
  rw [MK_poly_2_4 p2a.le p2b.le]
  rw [MK_poly_2_4 p3a.le p3b.le]
  rw [MK_poly_2_6 (le_refl (0 : ℝ)) zero_le_one]
  rw [MK_poly_2_6 p1a.le p1b.le]
  rw [MK_poly_2_6 p2a.le p2b.le]
  rw [MK_poly_2_6 p3a.le p3b.le]
  rw [MK_poly_3_4 p1a.le p1b.le]
  rw [MK_poly_3_4 p2a.le p2b.le]
  rw [MK_poly_3_4 p3a.le p3b.le]
  rw [MK_poly_3_6 p1a.le p1b.le]
  rw [MK_poly_3_6 p2a.le p2b.le]
  rw [MK_poly_3_6 p3a.le p3b.le]
  rw [MK_poly_4_6 (le_refl (0 : ℝ)) zero_le_one]
  rw [MK_poly_4_6 p1a.le p1b.le]
  rw [MK_poly_4_6 p2a.le p2b.le]
  rw [MK_poly_4_6 p3a.le p3b.le]
  rw [MK_poly_5_6 p2a.le p2b.le]
  rw [MK_poly_5_6 p3a.le p3b.le]
  rw [kap0_two, kap0_four]
  unfold APqS ARegS AQ1 AQ2 AQ3 AQ4 AQ5 ACS
  ring

end Tower.C6
