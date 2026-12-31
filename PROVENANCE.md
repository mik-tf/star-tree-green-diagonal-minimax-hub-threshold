# Provenance

This file records how the paper was made, how its checks can be reproduced, and how independent cross-family verification was performed.

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date | Step |
|:--|:--|
| 2026-12-30 | Literature and priority searches across 6 scholarly/open-code sources (arXiv, OpenAlex, Crossref, Zenodo, GitHub, Hexagon; zbMATH not searched), direct Crossref DOI lookups, Zulip archives, and PDF proof inspection. |
| 2026-12-30 | Zero-libm C99 exact rational certifier (`code/certify_star_minimax.c`) compiled and checked across GCC 13.3 and GCC 15.2 (`-O0 == -O2 == UBSan`, with ASan when virtual memory is unlimited, `FMA=0`, paired sabotage `--selftest`). |
| 2026-12-30 | Pure-Python 50-digit `mpmath`, exact `Fraction`, IEEE-754 `numpy`, projected-FISTA sweeps, and `MT-425` adversarial boundary scan (`code/verify.py`, `results/verify.txt`, `results/boundary_scan.txt`), plus publication figures (`figures/`). |
| 2026-12-30 | Standalone Lean 4 library `lean/StarTreeGreenMinimax/` compiled on Mathlib v4.36.0 (`18258` jobs, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, replayed with `leanchecker`), and audited against statement-only `lean/Challenge.lean` (6 signature placeholders checked by `lean-challenge-check`). |
| 2026-12-30 | Hostile mathematical, MT-45 writing, and MT-433 priority audits (`--tier astra`, ChatGPT / OpenAI), followed by fixes and PDF rebuilds via `mdtexpdf`. |

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status | Independent Referee |
|:--|:--|:--|
| Lemma 1 (`lem:spd`): quadratic-form SPD, strict entrywise positivity $G(w)_{uv} > 0$ via irreducible symmetric $M$-matrix / Stieltjes property | cited (`[Bap14]`, `[DMS14]`) | ChatGPT (OpenAI) |
| Lemma 2 (`lem:inverse`) & Theorem 1 upper-regime feasibility & bijection: nonnegativity $w^*(r) \ge 0$ on $(0, r_0]$, $M'(r) < 0$, and smooth bijectivity onto $[M_0, \infty)$ | new | ChatGPT (OpenAI) |
| Theorem 1 star specialization, strict gap, and uniqueness: specializing the conditional quadratic bound with (19) on unequal-arm $k$-stars, strictness for $M < M(r)$, and uniqueness from equality in (24)-(25) | new | ChatGPT (OpenAI) |
| Lemma 5 (`lem:slack`): compactness existence, continuity of $w \mapsto G(w)_{vv}$ for attainment and common perturbation step, and first-order derivative (28)-(29) via Cauchy-Schwarz | new | ChatGPT (OpenAI) |
| Lemma 6 (`lem:schur`): arm principal-submatrix elimination reducing $G(w^*)_{ii}$ along neighbor $i$ of $0$ to $G(w^*)_{ii} = t_i + D t_i^2$ | new | ChatGPT (OpenAI) |
| Lemmas 5-7 & Theorem 2 zero-hub assembly: existence and uniqueness of $r \in (0, 1)$ for $D > 0$, hub row $1/D = k + w_0 - \sum t_i$, and final deduction $w^*_{\mathrm{hub}} = 0$ on $[0, M_0]$ | new | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

Auditor model family: ChatGPT (OpenAI)
Verdict: CLEAR (inspected proof literature only; MathSciNet, zbMATH, proprietary citation indexes unsearched and paywalled `[DMS14]` chapters beyond chapter-2 preview excluded)

Checked proofs in `[Bap14]`, `[BDX04]`, `[BLP06]` (Proposition 3.3), `[CY00]`, `[GBS08]` (Section 8, p. 65), `[RC18]`, `[RH25]`, `[Wan26]`, and Zenodo record 25593502, inspecting proof bodies and intermediate estimates beyond title/abstract keyword searches (`[DMS14]` inspected at chapter-2 publisher preview only, stated explicitly in the manuscript and news check). Within the inspected material, `[BLP06]` Proposition 3.3 proves the exponential distance matrix inverse and its multiplier row sums on trees, while no inspected proof establishes feasibility $w^*(r) \ge 0$, minimax optimality and uniqueness on $[M_0, \infty)$, or the sharp zero-hub threshold $M_0 = h(k-2)^2/(k-1) + k(k-3)$ on unequal-arm star trees.

## Not done

- No human referee has examined the proof.
- Optimal potential profiles inside the lower regime $0 < M < M_0$ beyond the strict zero-hub theorem $w_{\mathrm{hub}}^* = 0$ are not determined in closed form.
- Finite checks in `code/` cover sample $k$-star configurations and supplement, rather than replace, the general proof and Lean 4 formalization.

## Authorship

The author is Michaël Perreault. The use of AI is stated in the paper.
