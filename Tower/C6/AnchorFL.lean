import Mathlib
import Tower.C6.ThirdOdd

/-!
# The anchor, `f_L`-side: `f_L(1/3 - s) - ASing(s)/(8π²) → -96 ζ(5)/π⁵ - (34732/45) ζ(7)/π⁷`

With the decomposition `fL_decomp` (eleven groups), the group limits `G(1/3 - s) - E_G(s) → 0` (`tendsto_GD4` … `tendsto_GDS`,
`tendsto_FH`), the one group with a constant, `GD₃(1/3 - s) - E_{D₃}(s) → (1/2 - 1)(B₂/2) RD₃(1/3) = 96 ζ(5)/π⁵` (`tendsto_GD3`,
`RD3_third`), and the Laurent algebra of the leading functions `Σ E_G(s) - ASing(s)/(8π²) → -192 ζ(5)/π⁵ - (34732/45) ζ(7)/π⁷`
(`tendsto_sumE`): **`fL_anchor_lim`**.
-/

namespace Tower.C6

open Real Filter Topology Set

/-- **The `f_L` side of the anchor.** -/
theorem fL_anchor_lim :
    Tendsto (fun s => fL (1 / 3 - s) - ASing s / (8 * π ^ 2)) (𝓝[>] 0)
      (𝓝 (-96 * zr 5 / π ^ 5 - 34732 / 45 * zr 7 / π ^ 7)) := by
  have h := ((((((((((tendsto_FH.add tendsto_GD3).add tendsto_GD4).add tendsto_GS2).add tendsto_G35).add
    tendsto_GDD).add tendsto_GSD).add tendsto_GTR).add tendsto_G33).add tendsto_G34).add tendsto_GDS).add tendsto_sumE
  have h2 : Tendsto (fun s => fL (1 / 3 - s) - ASing s / (8 * π ^ 2)) (𝓝[>] 0) (𝓝 _) := h.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
    rw [fL_decomp (t := 1 / 3 - s) (by linarith [hs.2]) (by linarith [hs.1])]
    ring)
  convert h2 using 2
  rw [RD3_third, show (3 - 1 : ℕ) = 2 from rfl, bernoulli_two]
  push_cast
  ring

end Tower.C6
