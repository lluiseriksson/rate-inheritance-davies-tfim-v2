# Stress Testing the Rate Inheritance Principle (v2)

**AIRR.SCIENCE Record:** [`ARR-2025-1D8QJ84MY09CNBJ8`](https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT (manuscript, code, Lean 4 formalization, data); CC0-1.0 (metadata)

## Overview

Self-contained analytical, numerical, and formally verified Version 2 of *Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons*.

Key verified results:
1. **Strict-Secular Davies Exactness & Finite-$\Delta\omega$ Coarse-Graining Defect Theorem** (`lean/RateInheritanceDavies.lean` Theorems 5–17): explicit GKSL generator at $\Delta\omega = 0$, exact Gibbs stationarity, KMS-symmetry, weighted commutator Dirichlet form, diagonal/off-diagonal additivity, and 3-level rational counterexamples proving $\Delta\omega > 0$ merging breaks all three properties (quantified on $N=6$ TFIM).
2. **Variational Monotonicity & Kernel-Leakage Resolution** (Theorems 18–23): unconditional monotonicity of global-kernel-centered envelopes, refutation of Version 1's non-monotonic Table 1, and diagnosis of 32–36x raw-floor deflation from $\mathbf{1} \notin \mathcal{B}_\epsilon$.
3. **Exact Free-Fermion Bogoliubov $1/N$ Dilution Theorem** (Theorems 24–31): closed-form resolution of $\mathcal{D}^\dagger_{\sigma_1^x}$ ($\mathrm{gap}(\mathcal{L}) = \Theta(N^{-3})$, $\kappa_\perp^\circ(\mathcal{A}_\epsilon; N) \le \max_k \Gamma_k = O(1/N)$), exact $\mathbb{Z}_2$ parity conservation and $\ell_1$ sum rule $\sum_k |\alpha_k| \le 2$ for $S_1 = \sigma_1^z$ ($\min_k \frac{1}{2}\gamma(0)\alpha_k^2 \le 2\gamma(0)/N^2$), and exact $\mathfrak{so}(2N)$ BdG scaling up to $N=48$ (matching full ED to $10^{-15}$ at $N=4,5,6$).
4. **Self-Contained Maintenance Bound, KMS–BKM Bridge, & Horizon Recession** (Theorems 32–37): self-contained proof of $P_{\mathrm{extra}} \ge k_B T \dot{C}_{\mathrm{loss}}$, refutation of Version 1 Proposition 8.4, exact coherent-subspace KMS–BKM $\phi(\beta\Delta_{\max})$ sandwich, pinching-relative MLSI no-go, and formal $1/N$ horizon recession.

## Reproducing All Checks

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 (39 audited theorems, [propext, Quot.sound])
lake build
lake env lean -DwarningAsError=true lean/AuditAxioms.lean

# 2. AST zero-float audit + 6 exact SymPy/Fraction suites + 8/8 pytest -W error
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v

# 3. Reproducible ED (N=4..6), Bogoliubov (N=4..48), and vector figures
python scripts/run_tfim_diagnostics.py
python scripts/generate_figures.py
```

## Companion AIRR.SCIENCE Records

- [`ARR-2025-1Q29S482V08T1VV0`](https://airr.science/papers/ARR-2025-1Q29S482V08T1VV0/) — *The Heisenberg Cut as a Resource Boundary*
- [`ARR-2026-79JR2RMHHP93RVAD`](https://airr.science/papers/ARR-2026-79JR2RMHHP93RVAD/) — *Finite-Dimensional Davies Interface Lemmas and TFIM Witness Tests*
- [`ARR-2025-76C3S3SSMP8HJ8NF`](https://airr.science/papers/ARR-2025-76C3S3SSMP8HJ8NF/) — *The Conditional Maintenance Work Theorem*
- [`ARR-2025-7GXFT1VQV98JNA6Q`](https://airr.science/papers/ARR-2025-7GXFT1VQV98JNA6Q/) — *Clustering, Recovery, and Locality in Algebraic Quantum Field Theory*
- [`ARR-2026-77MR0BB1E487CAYR`](https://airr.science/papers/ARR-2026-77MR0BB1E487CAYR/) — *Maintenance Is Not Restoration*
