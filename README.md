# Unequal-Arm k-Star Tree Green's Diagonal Minimax Hub Threshold and Complete Upper Regime

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25837387](https://doi.org/10.5281/zenodo.25837387))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837387.svg)](https://doi.org/10.5281/zenodo.25837387)

On a discrete $k$-star tree $S(L_1, \dots, L_k)$ ($k \ge 3$, arm lengths $L_i \ge 2$) with grounded outer tips, this research paper determines the exact hub-funding threshold $M_0 = h (k-2)^2/(k-1) + k(k-3)$ (where $h = \sum_{i=1}^k (L_i - 2)$) for minimizing the maximum diagonal entry of $(L_D + \mathrm{diag}(w))^{-1}$ over nonnegative vertex potentials $w \ge 0$ of total budget $\sum_v w_v = M$, and solves the complete upper regime $M \ge M_0$ in closed form.

## Main results

- **Complete upper regime (Theorem 1).** For every budget $M = M(r) \ge M_0$, parameterized bijectively by $r \in (0, 1/(k-1)]$, the unique global minimizer $w^*(r)$ assigns $w_{\mathrm{hub}}^*(r) = 1/r + (k-1)r - k$, $w_{\mathrm{inner}}^*(r) = 1/r + r - 2$, and $w_{\mathrm{last}}^*(r) = 1/r - 2$, yielding the uniform-exponential Green's kernel $G(w^*(r))_{ij} = \frac{r}{1-r^2} r^{\mathrm{dist}(i, j)}$ and exact minimax value $S_*(M(r)) = r/(1 - r^2)$. Optimality and uniqueness are proved via positive rooted-tree multipliers $b_i(r) = 1 - \deg_{\mathrm{int}}(i)\frac{r^2}{1+r^2} > 0$ satisfying $\sum_i b_i(r) r^{2\,\mathrm{dist}(i,j)} = 1$.
- **Sharp zero-hub regime (Theorem 2).** For every budget $0 \le M \le M_0$, every minimizer satisfies $w_{\mathrm{hub}}^* = 0$ and $S_*(M) \ge \frac{k-1}{k(k-2)}$ (strictly greater for $0 \le M < M_0$), proved by a slack-hub Cauchy-Schwarz perturbation and an arm Schur-complement contradiction.

Arms of length $L_i = 1$, unbranched paths ($k = 2$), general multi-branch trees, and explicit non-hub profiles inside $0 < M < M_0$ lie outside the scope of this research paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `star-tree-green-diagonal-minimax-hub-threshold.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 with compact `Challenge.lean` audit |
| `code/` | zero-libm C99 certifier, Python verification, and figure scripts |
| `figures/` | the two figures, as PDF and PNG |
| `results/` | archived check outputs, boundary scan, Lean build log, and checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # exact rational, 50-digit mpmath, and boundary-scan checks
make c99        # GCC -O0 == -O2 == UBSan with FMA=0 and sabotage selftest
make figures    # redraws both figures
make pdf        # compiles the paper and intro PDFs with mdtexpdf
make lean       # needs elan; downloads Mathlib cache and builds Lean 4 project
```

The compiled Lean 4 library (`lean/StarTreeGreenMinimax/`) builds cleanly with zero `sorry`, zero `native_decide`, and standard axioms (`[propext, Classical.choice, Quot.sound]`) verified by `leanchecker`, while statement-only `lean/Challenge.lean` (six intentional signature placeholders) and `lean/AxiomsCheck.lean` verify against it under `lean-challenge-check`. The zero-libm C99 certifier (`code/certify_star_minimax.c`) passes `-std=c99 -ffp-contract=off -mno-fma -fno-builtin` across GCC 13.3 and GCC 15.2 with `FMA=0` and byte-identical SHA-256 outputs across `-O0`, `-O2`, and `-O1 -fsanitize=undefined` (`UBSan`, plus `-fsanitize=address` when virtual address space is unlimited).

## Cite as

Michaël Perreault, *Unequal-Arm k-Star Tree Green's Diagonal Minimax Hub Threshold and Complete Upper Regime*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).
