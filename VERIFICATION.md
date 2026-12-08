# Independent Verification Report — ARR-2025-1D8QJ84MY09CNBJ8 (v2)

- **Lean 4 Toolchain:** `leanprover/lean4:v4.36.0` (standalone, zero Mathlib)
- **Compiler Flags:** `-DwarningAsError=true` (`0 sorry`, `0 warnings`, `0 native_decide`)
- **Audited Theorems:** 39 substantive theorems in `lean/RateInheritanceDavies.lean`, audited via `lean/AuditAxioms.lean`
- **Axiom Footprint:** Strictly `[propext, Quot.sound]` across all 39 theorems (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`)
- **Zero-Float AST Audit:** `python src/ast_zero_float_audit.py` — 0 violations across `src/` and `tests/`
- **Exact SymPy / Fraction Suite:** `python src/exact_verify.py` — 6/6 exact suites passed (output saved in `data/exact_tables.json`)
- **Pytest Gate:** `pytest -W error -v` — 8/8 passed with 0 warnings
- **Numerical ED & Bogoliubov Diagnostics:** `scripts/run_tfim_diagnostics.py` (exact Bogoliubov vs full ED agreement $\le 1.7\times 10^{-15}$ at $N=4,5,6$; scaling verified up to $N=48$; output in `data/tfim_davies_diagnostics.json`)
- **PDF Presentation & Hygiene:** `check_pdf_presentation.py` PASSED for `ARR-2025-1D8QJ84MY09CNBJ8`; 0 legacy-archive strings; canonical AIRR.SCIENCE links verified.
