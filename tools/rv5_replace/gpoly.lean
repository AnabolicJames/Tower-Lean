/-- `G(J, H) = (3/8) H⁵ - (15/8) J H⁴ + (5/2) J² H³`: the rotation polynomial for five steps
(`J · G(J, H)` is the six-step polynomial `Tower.RV6.gpoly`). -/
noncomputable def gpoly (J H : ℂ) : ℂ :=
  3 / 8 * H ^ 5 - 15 / 8 * J * H ^ 4 + 5 / 2 * J ^ 2 * H ^ 3
