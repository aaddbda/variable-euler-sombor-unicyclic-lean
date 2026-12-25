# Variable Euler–Sombor Phase Transitions on Chemical Unicyclic Graphs (`Lean 4.36.0`)

- **Author**: Wangchaohong Ke (East China University of Science and Technology, Shanghai, China)
- **Email**: kewangchaohong@gmail.com
- **ORCID**: https://orcid.org/0009-0005-2875-719X
- **Date**: December 25, 2026
- **License**: Apache-2.0
- **DOI**: [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25626233.svg)](https://doi.org/10.5281/zenodo.25626233) (`10.5281/zenodo.25626233`)

## Overview

For a simple graph $G = (V, E)$ and real parameter $\lambda \in (-2, 2)$, the **variable Euler–Sombor index** is
$$EUS_\lambda(G) = \sum_{uv \in E(G)} \sqrt{d_u^2 + d_v^2 + \lambda\, d_u d_v}.$$
This generalizes the Albertson-type irregularity boundary ($\lambda = -2$), Sombor ($\lambda = 0$), and Euler–Sombor ($\lambda = 1$) indices.

On chemical trees ($\Delta \le 4$), our prior work (`10.5281/zenodo.25622462`) established a single exact phase transition at $\lambda_c = (-459 + 24\sqrt{14})/188 \approx -1.96383$. This repository shows that **chemical unicyclic graphs with prescribed girth** $\mathcal{U}_{n, g}$ exhibit a qualitatively richer landscape: multiple distinct flip mechanisms with critical thresholds penetrating deeply into $(-2, 0)$ — all the way to $\lambda_c^{(3)} \approx -1.00035$.

## Formal Lean 4 Theorems (`UnicyclicEUSFlip.lean`)

All theorems below are proved unconditionally in `Lean 4.36.0` + `Mathlib v4.36.0` with zero floating-point arithmetic, zero `sorry`, zero `native_decide`, zero warnings, and 100% of public declarations strictly within `[propext, Classical.choice, Quot.sound]`:

1. **Family #1 (`g = 4`, `n = 12 + 3m`, `unicyclic_g4Fam_exact_phase_transition`)**: exact phase transition at
   $$\lambda_c^{(1)} = \frac{-85 + 8\sqrt{22}}{28} \in \left(-\frac{169560}{100000},\, -\frac{169559}{100000}\right)$$
   with edge-type delta `{'m14': -2, 'm24': 6, 'm44': -4}`.
2. **Family #2 (`g = 3`, `n = 11 + 3m`, `unicyclic_g3Fam_exact_phase_transition`)**: exact phase transition at
   $$\lambda_c^{(2)} = \frac{-66 + 6\sqrt{29}}{23} \in \left(-\frac{146474}{100000},\, -\frac{146473}{100000}\right)$$
   with edge-type delta `{'m14': -1, 'm24': 4, 'm34': -3}`.
3. **Family #3 (`g = 4`, `n = 11 + 3m`, `unicyclic_g4n11Fam_flip_bracket`)**: sharp flip bracket strictly inside `(-10004/10000, -10003/10000)` (approaching $\lambda = -1$!) with edge-type delta `{'m13': -1, 'm24': 4, 'm34': -2, 'm44': -1}`.
4. **Positive half-line stability (`unicyclic_all_three_stable_on_nonneg`)**: all three swaps remain strictly negative on $\lambda \ge 0$ (including Sombor $\lambda = 0$ and Euler–Sombor $\lambda = 1$).

## Empirical Exact DP Scan (Distinct from Lean 4 Theorems)

- `scripts/unicyclic_eus_dp.cpp` (C++17, zero `std::fabsl`, `-O3 -pthread -Wall -Wextra`) scans all chemical unicyclic graphs $\mathcal{U}_{n, g}$ for `n ∈ [5, 35]`, `g ∈ [3, 12]`, `99` values of $\lambda \in (-2, 2)$ (`285` `(n, g)` pairs, `56,430` exact DP evaluations).
- Result (`receipts/unicyclic_eus_dp_results.json`, SHA-256 `bd715fee54d6b61b1192307eafd30f93f3e4a91bb8180a6372f2083594ab91cc`):
  - **184 flipping `(n, g)` MAX pairs** (all strictly for $\lambda < -1$; **0 flips for $\lambda \ge 0$**), spanning only 5 primitive edge-type delta vectors (plus `2×` of Family #1).
  - **0 flipping `(n, g)` MIN pairs** across all `n ∈ [5, 35], g ∈ [3, 12], λ ∈ (-2, 2)`.
- Independently verified at 60-digit `mpmath` precision (`scripts/unicyclic_eus_verify.py`, `receipts/unicyclic_eus_verify.log`).

Note: The DP scan provides empirical computational evidence and is **not** claimed as a Lean 4 theorem.

## Reproduction

```bash
lake build
lake env lean verify_axioms.lean
g++ -std=c++17 -O3 -pthread -Wall -Wextra scripts/unicyclic_eus_dp.cpp -o /tmp/unicyclic_eus_dp
/tmp/unicyclic_eus_dp 35 12 /tmp/dp.json
python scripts/unicyclic_eus_verify.py receipts/unicyclic_eus_dp_results.json
sha256sum -c SHA256SUMS.txt
```
