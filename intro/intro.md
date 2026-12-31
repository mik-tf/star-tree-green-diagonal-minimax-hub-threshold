---
title: "Why a branching hub waits for funding: an introduction to minimax Green's diagonals on star trees"
description: "A plain-language introduction to the paper: on a discrete star network with grounded outer tips, every optimal placement leaves the central hub unfunded until a sharp total budget M_0, after which a uniform exponential law takes over."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Why a branching hub waits for funding"
---

**Abstract.** Picture a star-shaped network of resistors whose outer tips are wired to ground, and suppose we have a fixed budget $M$ of extra grounding conductances to place on the interior nodes so that the worst peak voltage at any node is as small as possible. Intuition suggests reinforcing the central hub right away, where all arms meet. On a discrete tree with arms of three or more steps, or with four or more arms, that intuition fails completely: every optimal placement leaves the hub completely unfunded until the budget crosses an exact threshold $M_0$ that depends only on the number of arms and their total length. Above $M_0$, an exact exponential law makes every interior node share the same peak voltage. This text explains the mechanism with simple resistor arithmetic and accompanies a research paper containing the full proofs.

**Keywords.** resistor networks; discrete Green's function; star trees; minimax optimization; threshold phenomenon.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837387](https://doi.org/10.5281/zenodo.25837387). Preprint. This text is licensed under CC BY 4.0.*

# A resistor star with grounded tips {#sec.star}

Take $k \ge 3$ paths of unit resistors meeting at a single central junction, called the *hub*. Each arm has $L_i \ge 2$ edges, and its far outer tip is tied to zero voltage (ground). At every interior node $v$, we are allowed to attach one extra resistor to ground of conductance $w_v \ge 0$, subject to a total conductance budget $\sum_v w_v = M$.

If we inject one ampere of current at node $v$, the resulting voltage at $v$ is the diagonal entry $G(w)_{vv}$ of the network's Green's matrix [CY00]. Our goal is to minimize the *worst* self-voltage across all interior nodes over nonnegative conductances $w_v \ge 0$:
$$S_*(M) = \min_{w \ge 0,\; \sum_v w_v = M} \max_v G(w)_{vv}.$$
In a star, the central hub connects to every arm, so one might expect optimal protection to fund the hub immediately. On a discrete tree with three or more steps on at least one arm, or four or more arms, that expectation fails: even though adding conductance at the hub would lower voltages slightly everywhere, the highest peak sits out on a longer arm, so every optimal placement allocates zero weight to the hub up to a sharp threshold $M_0$.

# Why the arms suffer more than the hub {#sec.arms}

When $M = 0$, the voltage at node $v$ under one ampere of injected current equals the effective resistance from $v$ to ground [GBS08]. From the hub, current can escape to ground down $k$ parallel arms of lengths $L_1, \dots, L_k$, so its resistance to ground is $\bigl(\sum_{i=1}^k 1/L_i\bigr)^{-1}$. If all arms have equal length $L$, the hub sees resistance $L/k$.

Now look at the first interior step along one arm. To escape toward its own tip takes $L - 1$ steps; to escape back through the hub takes one step to the hub plus $L/(k-1)$ through the remaining $k-1$ arms. Combining those two parallel paths gives a resistance of $(L-1)(L+k-1)/(kL)$, which exceeds the hub's resistance $L/k$ whenever $(k - 2)L > k - 1$. That inequality holds for every arm length $L \ge 3$ when $k \ge 3$, and even for $L = 2$ when $k \ge 4$.

Because the peak voltage sits out on the arms rather than at the hub, putting early budget on the hub wastes conductance where the voltage is already lower. Instead, optimal placement pours all budget into the arms until every arm vertex is damped down to match the hub. Writing $h := \sum_{i=1}^k (L_i - 2)$ for the total inner-arm excess, Table 1 shows that the threshold budget $M_0$ depends only on $k$ and $h$, never on how those extra steps are distributed among the arms.

| Star tree | $k$ | Excess $h$ | Threshold $M_0$ | Minimax at $M_0$ |
|:---|:---:|:---:|:---:|:---:|
| $S(2, 2, 2)$ | 3 | 0 | $0$ | $2/3$ |
| $S(5, 3, 2)$ | 3 | 4 | $2$ | $2/3$ |
| $S(2, 2, 2, 2)$ | 4 | 0 | $4$ | $3/8$ |
| $S(6, 4, 4, 2)$ | 4 | 8 | $44/3$ | $3/8$ |
| $S(7, 5, 3, 2)$ | 4 | 9 | $16$ | $3/8$ |

: Hub-funding threshold $M_0$ and minimax diagonal value $S_*(M_0)$ across symmetric and asymmetric stars.

Plotting these minimax values and hub weights across budget $M$ highlights the sharp transition at $M_0$.

![Minimax Green's diagonal $S_*(M)$ (left) and optimal hub weight $w_{\mathrm{hub}}^*(M)$ (right) for $S(5, 3, 2)$ ($M_0 = 2$) and $S(4, 3, 2, 2)$ ($M_0 = 8$). Circular markers sit at $(M_0, S_*(M_0))$ in the left panel and $(M_0, 0)$ in the right panel; positive hub funding begins strictly above $M_0$.](../figures/fig1_threshold_and_regimes.png){width=96%}

<!-- audio-description
Figure 1 shows two curves versus budget M from 0 to 12 for S(5,3,2) in blue and S(4,3,2,2) in dashed orange. On the left panel S_*(M) decreases across both regimes and hits the threshold dots at (2, 2/3) and (8, 3/8). On the right panel w_hub^*(M) stays flat at zero on [0, M_0] before rising strictly above M_0.
-->

Strictly above the critical budget, the optimal allocations follow a uniform exponential rule.

# The threshold and the uniform exponential law {#sec.exponential}

Once the budget reaches
$$M_0 = h\,\frac{(k - 2)^2}{k - 1} + k(k - 3),$$
every interior node in the network reaches the same critical diagonal value $S_*(M_0) = \frac{k-1}{k(k-2)}$. From $M_0$ upward, the optimal solution follows one clean formula parameterized by a decay factor $r \in (0, 1/(k-1)]$:

- each tip-adjacent node receives weight $\frac{1}{r} - 2$;
- each inner arm node receives weight $\frac{1}{r} + r - 2$;
- the hub receives weight $\frac{1}{r} + (k - 1)r - k$.

Under these weights, a unit current at any node $j$ produces a voltage that decays purely exponentially with graph distance, $G_{ij} = \frac{r}{1 - r^2}\, r^{\mathrm{dist}(i,j)}$, so every single interior node experiences the exact same self-voltage $r/(1 - r^2)$. To certify that no competing conductance allocation with budget $M$ can push every self-voltage strictly below $r/(1 - r^2)$, we assign positive rooted-tree weights $b_i(r) = 1 - \deg_{\mathrm{int}}(i)\frac{r^2}{1 + r^2} > 0$ to each interior node's diagonal excess; because $\sum_i b_i(r) r^{2\,\mathrm{dist}(i, j)} = 1$, their weighted average forces the maximum diagonal to stay at or above $r/(1 - r^2)$. Figure \ref{fig:introprofile} shows this equalization on $S(5, 3, 2)$ and the positivity of the multipliers $b_i(r)$.

![Diagonal equalization on $S(5, 3, 2)$ at $M = 0$, $M = M_0 = 2$, and $M = 9$ (left), and positive dual multipliers $b_i(r)$ across vertex degrees (right).](../figures/fig2_exponential_profile.png){#fig:introprofile width=96%}

<!-- audio-description
Figure 2 has two panels. Left: bar chart of Green's diagonals at the eight interior vertices of S(5,3,2) showing arm peaks exceeding the hub at M = 0 and complete equalization at M = 2 and M = 9. Right: dual multipliers b_i(r) plotted against r on (0, r_0], all strictly positive.
-->

Even at the critical endpoint $r_0$, all multipliers remain strictly positive and lock the upper-regime formula cleanly at $M = M_0$.

# Why the hub stays off below threshold {#sec.below}

Two short arguments explain why no minimizer can ever fund the hub for $M \le M_0$. First, if the hub carries positive weight while its own voltage is strictly below the maximum voltage elsewhere, moving a tiny amount of weight evenly from the hub to its $k$ neighbors strictly lowers every other diagonal by Cauchy-Schwarz. So a funded hub would have to sit at the worst voltage $D$.

Second, cutting the edge between the hub and any arm relates that neighbor's diagonal to the hub voltage through $G_{ii} = t_i + D t_i^2 \le D$, where $t_i = G_{0i}/D$. That forces $t_i \le r$ (where $D = r/(1 - r^2)$), and the hub current-balance equation then forces $r < 1/(k-1)$, which means $D$ would have to beat the threshold ceiling $(k-1)/(k(k-2))$, impossible when $M \le M_0$.

# Scope {#sec.scope}

The theorems apply to discrete $k$-star trees with $k \ge 3$ arms of edge lengths $L_i \ge 2$ and grounded outer tips. Arms of unit length $L_i = 1$, unbranched paths ($k = 2$), general multi-branch trees, and the explicit non-hub arm profiles inside $0 < M < M_0$ lie outside the scope of this work.

# Concluding remarks {#sec.concluding}

Branching on a discrete star pushes the highest voltage out onto the arms, locking the hub conductance at zero up to an invariant threshold $M_0$. Beyond $M_0$, an exact exponential Green's kernel equalizes every diagonal across the tree.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Fan Chung and Shing-Tung Yau, whose formulation of discrete Green's functions in *Discrete Green's Functions*, *Journal of Combinatorial Theory, Series A*, led us to the grounded-Laplacian analysis on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Unequal-Arm k-Star Tree Green's Diagonal Minimax Hub Threshold and Complete Upper Regime*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, full proofs, Lean 4 formalization, and C99 and Python verification scripts.

# References {#sec.refs .unnumbered}

- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
