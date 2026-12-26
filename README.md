# Cramér–Lundberg Actuarial Surplus & Solvency Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25656155.svg)](https://doi.org/10.5281/zenodo.25656155)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of the **discrete-time Cramér–Lundberg insurance surplus process** (`leanprover/lean4:v4.38.0-rc2`), including multi-period solvency induction and a formal ruin counterexample.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Statistics Signals & Finance / `Actuarial Science`

## Library Overview (`ActuarialLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `SurplusParams`, `ReserveState`, `ClaimPeriod`.

**8 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
- `net_profit_eq` — exact period gain `U' - U = premium - claim`.
- `nextSurplus_zero_claim` — zero claims add exactly `premium`.
- `nextSurplus_nonneg` / `nextSurplus_nondecreasing` / `nextSurplus_strict_growth`
- `schedule_solvent` — inductive multi-period solvency across `List ClaimPeriod`.
- `ruin_counterexample` — formal proof that a claim exceeding `u + premium` triggers ruin.
- **`cramer_lundberg_solvency_e2e`** — end-to-end solvency, monotonicity, and profit theorem.

### Verification Status (`lean_toolbox.py`)
- `tier`: **`LIBRARY-V2`** (`112` lines, `3` structures, `8` theorems, `19` docstrings)
- `exit_code`: **`0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`, `non_std_axioms = []`)

## Citation
```bibtex
@software{kulanov2026_actuarial_cramer_lundberg,
  author = {Kulanov, Vladimir},
  title = {Cramer-Lundberg Actuarial Surplus and Solvency Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25656155},
  url = {https://github.com/flakeman/actuarial-cramer-lundberg}
}
```
