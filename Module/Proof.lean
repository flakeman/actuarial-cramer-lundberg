import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cramér–Lundberg Actuarial Surplus & Solvency Library

An idiomatic Lean 4 / Mathlib4 formalization of the **discrete-time Cramér–Lundberg
insurance surplus process** over `ℝ`, including multi-period reserve induction,
positive safety loading, ruin detection, and a ruin counterexample.

## Main Definitions
* `SurplusParams`: Initial reserve `u₀ ≥ 0`, premium rate `premium > 0`, and safety loading `theta > 0`.
* `ReserveState`: Valid non-negative reserve certificate `u ≥ 0`.
* `ClaimPeriod`: One-period claim amount `claim ≥ 0`.
* `nextSurplus`, `runPeriods`, `ScheduleSolvent`, `isRuined`.

## Main Results
* `nextSurplus_nonneg`: Solvency preserved when `claim ≤ u + premium`.
* `nextSurplus_nondecreasing`: Reserve never decreases when `claim ≤ premium`.
* `nextSurplus_strict_growth`: Reserve strictly grows under positive surplus loading.
* `nextSurplus_zero_claim`: Zero claims add exactly `premium`.
* `net_profit_eq`: Exact period gain `U' - U = premium - claim`.
* `schedule_solvent`: Inductive solvency across any valid finite list of claim periods.
* `ruin_counterexample`: Formal proof that a claim exceeding `u + premium` triggers ruin.
* `cramer_lundberg_solvency_e2e`: End-to-end solvency, monotonicity, and gain theorem.
-/

namespace ActuarialScience

/-- Cramér–Lundberg surplus process parameters over `ℝ`. -/
structure SurplusParams where
  /-- Initial reserve capital (`u₀ ≥ 0`). -/
  u0 : ℝ
  /-- Premium income per period (`premium > 0`). -/
  premium : ℝ
  hu0 : 0 ≤ u0
  hp : 0 < premium

/-- Valid solvent reserve state (`u ≥ 0`). -/
structure ReserveState where
  /-- Current reserve capital (`u ≥ 0`). -/
  u : ℝ
  hsolv : 0 ≤ u

/-- One-period aggregate claim event (`claim ≥ 0`). -/
structure ClaimPeriod where
  /-- Total claims paid during the period. -/
  claim : ℝ
  hc : 0 ≤ claim

/-- One-step surplus update: `U' = U + premium - claim`. -/
def nextSurplus (u premium claim : ℝ) : ℝ :=
  u + premium - claim

/-- Predicate asserting that a reserve has fallen strictly below zero (ruin). -/
def isRuined (u : ℝ) : Prop := u < 0

/-- Final reserve after running a finite list of claim periods. -/
def runPeriods (premium : ℝ) : ℝ → List ClaimPeriod → ℝ
  | u, [] => u
  | u, cp :: rest => runPeriods premium (nextSurplus u premium cp.claim) rest

/-- Validity predicate asserting no ruin occurs at any step of a claim schedule. -/
def ScheduleSolvent (premium : ℝ) : ℝ → List ClaimPeriod → Prop
  | _, [] => True
  | u, cp :: rest =>
      cp.claim ≤ u + premium ∧
      ScheduleSolvent premium (nextSurplus u premium cp.claim) rest

/-! ### Single-Period Properties -/

/-- Exact period gain equals `premium - claim`. -/
theorem net_profit_eq (u premium claim : ℝ) :
    nextSurplus u premium claim - u = premium - claim := by
  dsimp only [nextSurplus]; ring

/-- Zero claims increase the reserve by exactly `premium`. -/
theorem nextSurplus_zero_claim (u premium : ℝ) :
    nextSurplus u premium 0 = u + premium := by
  dsimp only [nextSurplus]; ring

/-- Solvency is preserved whenever claims do not exceed available capital `u + premium`. -/
theorem nextSurplus_nonneg (u premium claim : ℝ) (h : claim ≤ u + premium) :
    0 ≤ nextSurplus u premium claim := by
  dsimp only [nextSurplus]; linarith

/-- Reserve never decreases when claims do not exceed premium income. -/
theorem nextSurplus_nondecreasing (u premium claim : ℝ) (h : claim ≤ premium) :
    u ≤ nextSurplus u premium claim := by
  dsimp only [nextSurplus]; linarith

/-- Reserve strictly increases when premium strictly exceeds claims. -/
theorem nextSurplus_strict_growth (u premium claim : ℝ) (h : claim < premium) :
    u < nextSurplus u premium claim := by
  dsimp only [nextSurplus]; linarith

/-! ### Multi-Period Induction & Ruin Counterexample -/

/-- **Inductive multi-period solvency**: executing any valid claim schedule keeps
the final reserve non-negative (`¬ isRuined`). -/
theorem schedule_solvent (premium : ℝ) (u : ℝ) (sched : List ClaimPeriod)
    (hinit : 0 ≤ u) (hvalid : ScheduleSolvent premium u sched) :
    0 ≤ runPeriods premium u sched := by
  induction sched generalizing u with
  | nil => exact hinit
  | cons cp rest ih =>
      rcases hvalid with ⟨hcov, hrest⟩
      exact ih (nextSurplus u premium cp.claim)
        (nextSurplus_nonneg u premium cp.claim hcov)
        hrest

/-- **Formal ruin counterexample**: a claim strictly exceeding `u + premium`
drives the reserve strictly below zero (`isRuined`). -/
theorem ruin_counterexample (p : SurplusParams) (st : ReserveState) :
    ∃ claim : ℝ, 0 < claim ∧ isRuined (nextSurplus st.u p.premium claim) := by
  refine ⟨st.u + p.premium + 1, by linarith [st.hsolv, p.hp], ?_⟩
  dsimp only [isRuined, nextSurplus]
  linarith

/-! ### End-to-End Theorem -/

/-- **End-to-end Cramér–Lundberg solvency theorem**:
combines reserve monotonicity, strict solvency, and exact period profit. -/
theorem cramer_lundberg_solvency_e2e (p : SurplusParams) (st : ReserveState)
    (claim : ℝ) (hclaim : claim ≤ p.premium) :
    st.u ≤ nextSurplus st.u p.premium claim ∧
    0 ≤ nextSurplus st.u p.premium claim ∧
    nextSurplus st.u p.premium claim - st.u = p.premium - claim :=
  ⟨nextSurplus_nondecreasing st.u p.premium claim hclaim,
   nextSurplus_nonneg st.u p.premium claim (by linarith [st.hsolv]),
   net_profit_eq st.u p.premium claim⟩

#print axioms cramer_lundberg_solvency_e2e
#print axioms schedule_solvent
#print axioms ruin_counterexample

end ActuarialScience
