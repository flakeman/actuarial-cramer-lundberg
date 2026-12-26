import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace ActuarialScience

/-- Cramér–Lundberg discrete surplus parameters over `ℝ`. -/
structure SurplusParams where
  u0 : ℝ         -- initial reserve ≥ 0
  premium : ℝ    -- premium income per step > 0
  hu0 : 0 ≤ u0
  hp : 0 < premium

/-- One-step surplus update: `U' = U + premium - claim`. -/
def nextSurplus (u premium claim : ℝ) : ℝ :=
  u + premium - claim

/-- End-to-end solvency theorem:
if `u ≥ 0` and `claim ≤ premium`, then the reserve strictly avoids ruin
and never decreases (`u ≤ nextSurplus` and `0 ≤ nextSurplus`). -/
theorem cramer_lundberg_solvency_e2e (p : SurplusParams) (u claim : ℝ)
    (hu : 0 ≤ u) (hclaim : claim ≤ p.premium) :
    u ≤ nextSurplus u p.premium claim ∧
    0 ≤ nextSurplus u p.premium claim := by
  dsimp only [nextSurplus]
  exact ⟨by linarith, by linarith⟩

#print axioms cramer_lundberg_solvency_e2e

end ActuarialScience
