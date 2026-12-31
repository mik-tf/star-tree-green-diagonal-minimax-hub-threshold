---
title: "Unequal-Arm k-Star Tree Green's Diagonal Minimax Hub Threshold and Complete Upper Regime"
description: "For discrete unequal-arm k-star trees with grounded tips, we determine the exact hub-funding threshold M_0 below which every minimax vertex potential sets hub weight to zero, and solve the complete upper regime above M_0 in closed form with a uniform-exponential Green's kernel."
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
header_title: "Star-tree Green's diagonal minimax"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $S(L_1,\dots,L_k)$ be a discrete $k$-star tree ($k \ge 3$) with arm edge lengths $L_i \ge 2$ and outer tips grounded at zero. On the interior vertices $V_{\mathrm{int}}$, the grounded Laplacian $L_D$ perturbed by a nonnegative vertex potential $w : V_{\mathrm{int}} \to [0,\infty)$ of total budget $\sum_v w_v = M$ has Green's matrix $G(w) = (L_D + \mathrm{diag}(w))^{-1}$. We study the minimax diagonal problem $S_*(M) := \min_{w \ge 0,\,\sum w_v = M} \max_{v \in V_{\mathrm{int}}} G(w)_{vv}$. Writing $h := \sum_{i=1}^k (L_i - 2)$ for the total inner-arm excess and $r_0 := 1/(k-1)$, we identify the sharp hub-funding threshold $M_0 := h(k-2)^2/(k-1) + k(k-3)$. For every $M \ge M_0$, parameterized bijectively by $r \in (0, r_0]$, the unique global minimizer $w^*(r)$ yields the uniform-exponential Green's kernel $G(w^*(r))_{ij} = \frac{r}{1-r^2} r^{\mathrm{dist}(i,j)}$ with equal diagonal $S_*(M(r)) = r/(1-r^2)$. Optimality and uniqueness are proved via explicit positive rooted-tree multipliers $b_i = 1 - \deg_{\mathrm{int}}(i)\frac{r^2}{1+r^2} > 0$ that satisfy a universal telescoping sum. Below threshold ($0 \le M \le M_0$), every minimizer satisfies $w_{\mathrm{hub}}^* = 0$ and $S_*(M) \ge (k-1)/(k(k-2))$, strictly for $M < M_0$, proved by a slack-hub Cauchy-Schwarz perturbation and a hub-Schur contradiction. Noticeably, $M_0$ depends only on $k$ and $h$, invariant under how arm lengths are distributed.

**Keywords.** discrete Green's function, grounded Laplacian, minimax optimization, star tree, M-matrices, effective resistance.

**MSC 2020.** 05C50 (primary); 05C05, 15B48, 31C20, 90C47 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25837387](https://doi.org/10.5281/zenodo.25837387). Preprint. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Grounded-Laplacian minimax and the branching obstruction {#sec.problem}

Let $S(L_1, \dots, L_k)$ be a discrete $k$-star tree with $k \ge 3$ arms of edge lengths $L_1, \dots, L_k \ge 2$ joined at a central hub vertex $0$. On arm $i \in \{1, \dots, k\}$, the vertices along the arm are indexed by step $j = 0, 1, \dots, L_i$, where $j = 0$ is the hub, $j = 1, \dots, L_i - 1$ are interior arm vertices, and $j = L_i$ is the grounded outer tip carrying a homogeneous Dirichlet boundary condition $u_{\mathrm{tip}} = 0$. The set of interior vertices is therefore
$$V_{\mathrm{int}} = \{0\} \cup \bigcup_{i=1}^k \{ (i, j) : 1 \le j \le L_i - 1 \}, \qquad |V_{\mathrm{int}}| = 1 + \sum_{i=1}^k (L_i - 1). \tag{1}$$
We distinguish two types of interior arm vertices: the $h := \sum_{i=1}^k (L_i - 2)$ inner arm vertices at steps $1 \le j \le L_i - 2$, each having two interior neighbors ($\deg_{\mathrm{int}} = 2$), and the $k$ tip-adjacent vertices at steps $j = L_i - 1$, each having one interior neighbor ($\deg_{\mathrm{int}} = 1$) and one edge to its grounded tip. Let $L_D$ be the Dirichlet (grounded) combinatorial Laplacian on $V_{\mathrm{int}}$, defined by $(L_D u)_0 = k u_0 - \sum_{i=1}^k u_{(i,1)}$ at the hub and $(L_D u)_{(i,j)} = 2 u_{(i,j)} - u_{(i,j-1)} - u_{(i,j+1)}$ on each arm with $u_{(i,0)} := u_0$ and $u_{(i, L_i)} := 0$.

Given a nonnegative vertex potential $w : V_{\mathrm{int}} \to [0, \infty)$ with total budget $\sum_{v \in V_{\mathrm{int}}} w_v = M$, the perturbed operator $A(w) := L_D + \mathrm{diag}(w)$ is symmetric positive definite (Lemma \ref{lem:spd}) with entrywise-positive inverse $G(w) := A(w)^{-1}$, the discrete Dirichlet Green's matrix. Its diagonal entry $G(w)_{vv}$ measures the peak voltage at $v$ under a unit current injection at $v$ when the tips are grounded and each interior vertex $u$ leaks current to ground through conductance $w_u$. We study the minimax diagonal problem
$$S_*(M) := \min_{\substack{w : V_{\mathrm{int}} \to [0, \infty) \\ \sum_{v \in V_{\mathrm{int}}} w_v = M}} \max_{v \in V_{\mathrm{int}}} G(w)_{vv}. \tag{2}$$

At zero budget ($M = 0$), discrete star trees exhibit a branching obstruction absent on paths and cycles. By series-parallel electrical network reduction, the unperturbed hub diagonal is $G(0)_{00} = \bigl(\sum_{i=1}^k L_i^{-1}\bigr)^{-1}$, whereas at vertex $(i, j)$ on arm $i$ the diagonal is
$$G(0)_{(i,j),(i,j)} = \left( \frac{1}{L_i - j} + \frac{1}{j + \bigl(\sum_{m \neq i} L_m^{-1}\bigr)^{-1}} \right)^{-1}. \tag{3}$$
For uniform arms $L_i = L$, this simplifies to $G(0)_{00} = L/k$ versus $G(0)_{(i,1),(i,1)} = (L-1)(L+k-1)/(kL)$, so
$$G(0)_{(i,1),(i,1)} - G(0)_{00} = \frac{(k-2)L - (k-1)}{kL}. \tag{4}$$
When $L \ge 3$ (or when $k \ge 4$ and $L = 2$), some interior arm vertices strictly exceed the hub diagonal already at $M = 0$ (even though shorter arms on an asymmetric star can fall below the hub). Consequently, an optimal allocation of small potential budget $M$ withholds funding from the hub altogether until the arm peaks are pushed down to match the hub. This branching threshold disappears on unbranched paths ($k = 2$).

## Main theorems {#sec.results}

To state the complete solution, define the critical decay parameter and hub-funding threshold
$$r_0 := \frac{1}{k - 1}, \qquad M_0 := h\,\frac{(k - 2)^2}{k - 1} + k(k - 3), \qquad h := \sum_{i=1}^k (L_i - 2). \tag{5}$$
For $r \in (0, r_0]$, define the potential profile $w^*(r) : V_{\mathrm{int}} \to [0, \infty)$ by
$$w^*_{\mathrm{hub}}(r) = \frac{1}{r} + (k - 1)r - k, \qquad w^*_{\mathrm{inner}}(r) = \frac{1}{r} + r - 2, \qquad w^*_{\mathrm{last}}(r) = \frac{1}{r} - 2, \tag{6}$$
assigned respectively to the hub $0$, to each of the $h$ inner arm vertices ($1 \le j \le L_i - 2$), and to each of the $k$ tip-adjacent vertices ($j = L_i - 1$). Its total budget is
$$M(r) := \left(\frac{1}{r} + (k - 1)r - k\right) + h\left(\frac{1}{r} + r - 2\right) + k\left(\frac{1}{r} - 2\right). \tag{7}$$

```{=latex}
\begin{theorem}[Complete upper regime $M \ge M_0$]\label{thm:upper}
```

Let $k \ge 3$ and $L_1, \dots, L_k \ge 2$. The function $M : (0, r_0] \to [M_0, \infty)$ in (7) is a strictly decreasing smooth bijection satisfying $M(r_0) = M_0$. For every budget $M = M(r) \ge M_0$ with $r \in (0, r_0]$, the potential $w^*(r)$ defined in (6) is nonnegative and is the unique global minimizer of (2). Its Green's matrix is the uniform-exponential kernel
$$G(w^*(r))_{ij} = \frac{r}{1 - r^2}\, r^{\mathrm{dist}(i, j)} \qquad \text{for all } i, j \in V_{\mathrm{int}}, \tag{8}$$
where $\mathrm{dist}(i, j)$ is the graph distance in $S(L_1, \dots, L_k)$, and the exact minimax value is
$$S_*(M(r)) = \frac{r}{1 - r^2}, \qquad \text{with threshold value } S_*(M_0) = \frac{r_0}{1 - r_0^2} = \frac{k - 1}{k(k - 2)}. \tag{9}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.upper
label: PROVED
-->

Below the threshold $M_0$, the hub receives zero potential in every optimal solution.

```{=latex}
\begin{theorem}[Sharp zero-hub regime $0 \le M \le M_0$]\label{thm:zerohub}
```

Let $k \ge 3$ and $L_1, \dots, L_k \ge 2$. For every budget $M \in [0, M_0]$, every minimizer $w^*$ of (2) satisfies $w^*_{\mathrm{hub}} = 0$, and the minimax value satisfies
$$S_*(M) \ge \frac{k - 1}{k(k - 2)}, \qquad \text{with strict inequality whenever } 0 \le M < M_0. \tag{10}$$
In particular, for $k = 3$ one has $M_0 = \frac{1}{2}\sum_{i=1}^3 (L_i - 2)$ and $S_*(M_0) = \frac{2}{3}$, while for uniform minimal arms $L_i = 2$ ($h = 0$) one has $M_0 = k(k - 3)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.zerohub
label: PROVED
-->

Two structural features of Theorems \ref{thm:upper} and \ref{thm:zerohub} stand out. First, the threshold $M_0$ and the entire upper-regime curve $M \mapsto S_*(M)$ depend on the arm lengths $L_1, \dots, L_k$ exclusively through their sum $h = \sum_{i=1}^k (L_i - 2)$: reallocating edges from one arm to another while keeping $k$ and $h$ fixed leaves $M_0$ and $S_*(M)$ for all $M \ge M_0$ completely unchanged, even though the lower-regime value $S_*(M)$ for $M < M_0$ depends sensitively on arm asymmetry. Second, when $k \ge 4$, the tip-adjacent weights at threshold are $w^*_{\mathrm{last}}(r_0) = k - 3 > 0$, whereas for $k = 3$ they vanish ($w^*_{\mathrm{last}}(1/2) = 0$) and only the $h$ inner arm vertices carry positive weight $1/2$ at $M = M_0$.

## Relation to earlier work {#sec.related}

Explicit discrete Green's functions obtained by subtracting boundary data and expanding in Dirichlet eigenfunctions, together with explicit formulas on paths and weighted distance-layer graphs, were developed by Chung and Yau [CY00], and the matrix-algebraic theory of Laplacian minors and resistance matrices of trees is treated in Bapat [Bap14]. Crucially, Bapat, Lal and Pati [BLP06, Proposition 3.3] derived the closed-form inverse of the exponential distance matrix $(q^{\mathrm{dist}(i, j)})$ on arbitrary trees via pendant-vertex block elimination; dividing their inverse at $q = r \in (0, r_0]$ by $d = r/(1 - r^2)$ yields $A^*(r)$ in Lemma \ref{lem:inverse}, and evaluating row sums at $q = r^2$ produces the rooted-tree identity in Lemma \ref{lem:telescoping}. Inverse M-matrices on trees and their potential-theoretic framework are treated in Dellacherie, Martinez and San Martin [DMS14]. On the optimization side, Ghosh, Boyd and Saberi [GBS08, Section 8, p. 65] noted semidefinite-programming representability for minimizing worst-case pair effective resistance over all vertex pairs via edge conductances (whereas in (2) every node pairs with ground and only vertex shunts $w \ge 0$ vary), and Boyd, Diaconis and Xiao [BDX04] optimized Markov mixing rates on symmetric graphs; more recent work by Rosa and Harman [RH25] treats information-function criteria on edge-weighted Laplacians, Roverato and Castelo [RC18] examine path weights in Gaussian tree inverse matrices, and Wang [Wan26] analyzes principal minors of effective-resistance matrices. Within the proofs inspected from our 2026-12-30 searches across arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon (excluding unsearched zbMATH, MathSciNet, Google Scholar, and paywalled chapters of [DMS14] beyond the publisher chapter-2 preview), no prior proof establishes feasibility ($w^*(r) \ge 0$), closed-form minimax optimality and uniqueness over nonnegative grounded vertex potentials $w \ge 0$ in the upper regime $M \ge M_0$, or the sharp zero-hub suppression threshold $M_0 = h(k-2)^2/(k-1) + k(k-3)$ on unequal-arm star trees.

# Upper regime and uniform-exponential Green's kernel {#sec.upper}

## Exact matrix inversion on unequal-arm stars {#sec.inverse}

We first record positivity and invertibility of $A(w) = L_D + \mathrm{diag}(w)$ for arbitrary nonnegative potentials.

```{=latex}
\begin{lemma}[Positive definiteness and kernel positivity]\label{lem:spd}
```

For every $k \ge 3$, $L_1, \dots, L_k \ge 2$, and $w : V_{\mathrm{int}} \to [0, \infty)$, the matrix $A(w) = L_D + \mathrm{diag}(w)$ is symmetric positive definite, and its inverse $G(w) = A(w)^{-1}$ satisfies $G(w)_{uv} > 0$ for all $u, v \in V_{\mathrm{int}}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.spd
label: PROVED
-->

*Proof.* For any vector $u : V_{\mathrm{int}} \to \mathbb{R}$, extending $u$ by $u_{\mathrm{tip}} = 0$ at the $k$ grounded tips gives the quadratic form
$$u^T A(w) u = \sum_{\{x, y\} \in E(S)} (u_x - u_y)^2 + \sum_{v \in V_{\mathrm{int}}} w_v u_v^2 \ge 0. \tag{11}$$
If $u^T A(w) u = 0$, then $u_x = u_y$ across every edge of $S(L_1, \dots, L_k)$. Because every interior vertex is connected by a path to a grounded tip where $u_{\mathrm{tip}} = 0$, we obtain $u = 0$. Hence $A(w) \succ 0$. Moreover, $A(w)$ has strictly positive diagonal entries, nonpositive off-diagonal entries, and connected (irreducible) off-diagonal support on $V_{\mathrm{int}}$. Thus $A(w)$ is an irreducible Stieltjes (nonsingular symmetric M-) matrix, so every entry of $G(w) = A(w)^{-1}$ is strictly positive. $\square$

Next we show that $w^*(r)$ produces the uniform-exponential Green's kernel (8) on $(0, r_0]$.

```{=latex}
\begin{lemma}[Uniform-exponential inverse identity]\label{lem:inverse}
```

For every $r \in (0, r_0]$, the weights $w^*(r)$ in (6) are nonnegative, with $w^*_{\mathrm{hub}}(r_0) = 0$ and $w^*_{\mathrm{hub}}(r) > 0$ for $r \in (0, r_0)$. The matrix $G^*(r)$ defined by $G^*(r)_{ij} = \frac{r}{1-r^2} r^{\mathrm{dist}(i, j)}$ satisfies $(L_D + \mathrm{diag}(w^*(r))) G^*(r) = I$, and the total budget $M(r)$ in (7) is a strictly decreasing smooth bijection from $(0, r_0]$ onto $[M_0, \infty)$ with $M(r_0) = M_0$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.inverse
label: PROVED
-->

*Proof.* Since $k \ge 3$ and $r \in (0, 1/(k-1)]$, we have $r \le 1/2$, whence $w^*_{\mathrm{last}}(r) = 1/r - 2 \ge 0$ and $w^*_{\mathrm{inner}}(r) = (1 - r)^2 / r > 0$. At the hub,
$$w^*_{\mathrm{hub}}(r) = \frac{1 - kr + (k - 1)r^2}{r} = \frac{(1 - r)(1 - (k - 1)r)}{r} \ge 0, \tag{12}$$
with equality at $r = r_0$ and strict positivity for $r < r_0$. Evaluating (7) at $r = r_0 = 1/(k-1)$ gives $w^*_{\mathrm{hub}}(r_0) = 0$, $w^*_{\mathrm{inner}}(r_0) = k - 1 + 1/(k-1) - 2 = (k-2)^2/(k-1)$, and $w^*_{\mathrm{last}}(r_0) = k - 3$, so $M(r_0) = M_0$. Differentiating (7) on $(0, r_0]$ gives
$$M'(r) = \left(-\frac{1}{r^2} + k - 1\right) + h\left(-\frac{1}{r^2} + 1\right) - \frac{k}{r^2} < 0, \tag{13}$$
because $r \le 1/(k-1)$ implies $1/r^2 \ge (k-1)^2 > k - 1$ for $k \ge 3$. Since $\lim_{r \to 0^+} M(r) = +\infty$, $M$ maps $(0, r_0]$ bijectively onto $[M_0, \infty)$.

To verify $A^*(r) G^*(r) = I$ where $A^*(r) := L_D + \mathrm{diag}(w^*(r))$, observe from (6) that every vertex $i \in V_{\mathrm{int}}$ obeys the single diagonal identity
$$A^*(r)_{ii} = (L_D)_{ii} + w^*(r)_i = \frac{1}{r} + (\deg_{\mathrm{int}}(i) - 1)r, \tag{14}$$
because $(L_D)_{00} = k$ with $\deg_{\mathrm{int}}(0) = k$, $(L_D)_{ii} = 2$ with $\deg_{\mathrm{int}}(i) = 2$ on inner arm vertices, and $(L_D)_{ii} = 2$ with $\deg_{\mathrm{int}}(i) = 1$ on tip-adjacent vertices. Put $d := r/(1 - r^2)$. For $i = j$, each of the $\deg_{\mathrm{int}}(i)$ interior neighbors $n$ of $i$ has $\mathrm{dist}(n, i) = 1$, so
$$(A^*(r) G^*(r))_{ii} = \left(\frac{1}{r} + (\deg_{\mathrm{int}}(i) - 1)r\right) d - \deg_{\mathrm{int}}(i)\, d r = d\left(\frac{1}{r} - r\right) = 1. \tag{15}$$
For $i \neq j$, the unique neighbor $n_*$ of $i$ on the tree path from $i$ to $j$ satisfies $\mathrm{dist}(n_*, j) = \mathrm{dist}(i, j) - 1$, while the remaining $\deg_{\mathrm{int}}(i) - 1$ interior neighbors $n$ satisfy $\mathrm{dist}(n, j) = \mathrm{dist}(i, j) + 1$. Writing $\delta := \mathrm{dist}(i, j)$, we obtain
$$(A^*(r) G^*(r))_{ij} = \left(\frac{1}{r} + (\deg_{\mathrm{int}}(i) - 1)r\right) d r^\delta - d r^{\delta - 1} - (\deg_{\mathrm{int}}(i) - 1) d r^{\delta + 1} = 0. \tag{16}$$
Hence $A^*(r) G^*(r) = I$, completing the proof. $\square$

## Positive rooted-tree multipliers and telescoping identity {#sec.multipliers}

To certify global optimality and uniqueness in the upper regime, define for each $i \in V_{\mathrm{int}}$ the multiplier
$$b_i(r) := 1 - \deg_{\mathrm{int}}(i)\, \frac{r^2}{1 + r^2}. \tag{17}$$

```{=latex}
\begin{lemma}[Strict multiplier positivity]\label{lem:positivity}
```

For $k \ge 3$ and $r \in (0, r_0]$, every multiplier satisfies $b_i(r) > 0$. Specifically, $b_i(r) \ge \frac{k - 2}{(k - 1)(1 + r^2)} > 0$ for all $i \in V_{\mathrm{int}}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.positivity
label: PROVED
-->

*Proof of Lemma \ref{lem:positivity}.* Every interior vertex has $\deg_{\mathrm{int}}(i) \le k$. Since $k \ge 3$ and $r \le 1/(k - 1) \le 1/2$, we have $(k - 1) r \le 1$ and hence $(k - 1) r^2 \le r \le 1/(k - 1) < 1$. Therefore
$$b_i(r) \ge 1 - \frac{k r^2}{1 + r^2} = \frac{1 - (k - 1)r^2}{1 + r^2} \ge \frac{1 - 1/(k - 1)}{1 + r^2} = \frac{k - 2}{(k - 1)(1 + r^2)} > 0. \quad \square \tag{18}$$

The next identity holds on any finite tree, and in particular on $V_{\mathrm{int}}$.

```{=latex}
\begin{lemma}[Rooted-tree telescoping identity]\label{lem:telescoping}
```

For every root $j \in V_{\mathrm{int}}$, the polynomial identity $\sum_{i \in V_{\mathrm{int}}} b_i(r)\, r^{2\,\mathrm{dist}(i, j)} = 1$ holds for all $r > 0$. Consequently, for $0 < r \le r_0$,
$$\sum_{i \in V_{\mathrm{int}}} b_i(r)\, \bigl(G^*(r)_{ij}\bigr)^2 = \left(\frac{r}{1 - r^2}\right)^2. \tag{19}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.telescoping
label: PROVED
-->

*Proof of Lemma \ref{lem:telescoping}.* Root the finite tree $V_{\mathrm{int}}$ at $j$. Let $C(i)$ denote the set of children of $i$ in this $j$-rooted tree. The root satisfies $|C(j)| = \deg_{\mathrm{int}}(j)$, whereas every non-root vertex $i \neq j$ has one parent and therefore $|C(i)| = \deg_{\mathrm{int}}(i) - 1$. Multiplying $b_i(r)$ by $1 + r^2$ yields
$$(1 + r^2) b_j(r) = 1 + r^2 - \sum_{c \in C(j)} r^2, \qquad (1 + r^2) b_i(r) = 1 - \sum_{c \in C(i)} r^2 \quad (i \neq j). \tag{20}$$
Using $\mathrm{dist}(j, j) = 0$ and $\mathrm{dist}(c, j) = \mathrm{dist}(i, j) + 1$ for $c \in C(i)$, summing over $i \in V_{\mathrm{int}}$ gives
$$(1 + r^2) \sum_{i \in V_{\mathrm{int}}} b_i(r)\, r^{2\,\mathrm{dist}(i, j)} = r^2 + \sum_{i \in V_{\mathrm{int}}} \left( r^{2\,\mathrm{dist}(i, j)} - \sum_{c \in C(i)} r^{2\,\mathrm{dist}(c, j)} \right). \tag{21}$$
Every vertex $v \neq j$ appears once with $+r^{2\,\mathrm{dist}(v, j)}$ (for $i = v$) and once with $-r^{2\,\mathrm{dist}(v, j)}$ (as a child $c = v$ of its unique parent), while $j$ appears only with $+r^0 = 1$. The sum on the right therefore equals $r^2 + 1$. Dividing by $1 + r^2$ gives the first identity in (19), and multiplying by $d^2 = (r/(1 - r^2))^2$ gives the second. $\square$

## Variational lower bound and uniqueness {#sec.uniqueness}

We now assemble the proof of Theorem \ref{thm:upper} using a purely algebraic positive-definite quadratic inequality.

*Proof of Theorem \ref{thm:upper}.* Fix $r \in (0, r_0]$, set $d := r/(1 - r^2)$, $w^* := w^*(r)$, $A_* := L_D + \mathrm{diag}(w^*)$, and $G^* := G^*(r) = A_*^{-1}$ (Lemma \ref{lem:inverse}). Let $w : V_{\mathrm{int}} \to [0, \infty)$ be any admissible potential with budget $\sum_{v \in V_{\mathrm{int}}} w_v = M \le M(r)$, and write $A := L_D + \mathrm{diag}(w)$ and $G := A^{-1}$. Fix $i \in V_{\mathrm{int}}$ and let $z := G_{\cdot, i}$ and $y := G^*_{\cdot, i}$ be the $i$-th columns of $G$ and $G^*$, so $A z = e_i$ and $A_* y = e_i$. Because $A \succ 0$ (Lemma \ref{lem:spd}),
$$0 \le (z - y)^T A (z - y) = z^T A z - 2 z^T A y + y^T A y. \tag{22}$$
Using $z^T A z = z_i = G_{ii}$, $z^T A y = y^T (A z) = y_i = d$, and $A = A_* + \mathrm{diag}(w - w^*)$, we find
$$y^T A y = y^T A_* y + \sum_{v \in V_{\mathrm{int}}} (w_v - w^*_v) y_v^2 = d + \sum_{v \in V_{\mathrm{int}}} (G^*_{vi})^2 (w_v - w^*_v). \tag{23}$$
Substituting into (22) yields the pointwise tangent identity
$$G_{ii} - d = (z - y)^T A (z - y) - \sum_{v \in V_{\mathrm{int}}} (G^*_{vi})^2 (w_v - w^*_v) \ge - \sum_{v \in V_{\mathrm{int}}} (G^*_{vi})^2 (w_v - w^*_v), \tag{24}$$
with equality if and only if $z = y$, i.e., $A y = A_* y = e_i$, which holds if and only if $(w_v - w^*_v) G^*_{vi} = 0$ for all $v \in V_{\mathrm{int}}$. Since $G^*_{vi} = d r^{\mathrm{dist}(v, i)} > 0$ for all $v, i$, equality in (24) at any single vertex $i$ forces $w = w^*$ directly. Writing $x_i := z - y$, multiplying (24) by $b_i(r) > 0$ (Lemma \ref{lem:positivity}) and summing over $i \in V_{\mathrm{int}}$ gives, via Lemma \ref{lem:telescoping},
$$\sum_{i \in V_{\mathrm{int}}} b_i(r)\, (G_{ii} - d) = \sum_{i \in V_{\mathrm{int}}} b_i(r)\, x_i^T A x_i + d^2 \bigl(M(r) - M\bigr) \ge d^2 \bigl(M(r) - M\bigr) \ge 0. \tag{25}$$
Because $\sum_{i \in V_{\mathrm{int}}} b_i(r) > 0$, we conclude immediately that
$$\max_{i \in V_{\mathrm{int}}} G_{ii} - d \ge \frac{d^2 \bigl(M(r) - M\bigr)}{\sum_{i \in V_{\mathrm{int}}} b_i(r)} \ge 0. \tag{26}$$
When $M = M(r)$, the upper bound $\max_i G(w^*)_{ii} = d$ is achieved by $w^*(r)$ (Lemma \ref{lem:inverse}), so $S_*(M(r)) = d = r/(1 - r^2)$. Any minimizer $w$ at $M = M(r)$ must achieve equality in (25), which by $b_i(r) > 0$ forces equality in (24) for every $i$, and hence forces $w = w^*(r)$ uniquely. Moreover, taking $r = r_0$ in (26) shows that $S_*(M) > d_0 = r_0/(1 - r_0^2)$ strictly whenever $0 \le M < M_0$. $\square$

The transition between the zero-hub lower regime and the closed-form upper regime is illustrated in Figure \ref{fig:regimes} for the two asymmetric stars $S(5, 3, 2)$ ($M_0 = 2$) and $S(4, 3, 2, 2)$ ($M_0 = 8$).

![Minimax Green's diagonal $S_*(M)$ (left) and optimal hub potential $w_{\mathrm{hub}}^*(M)$ (right) for $S(5, 3, 2)$ (solid blue, $M_0 = 2$) and $S(4, 3, 2, 2)$ (dashed orange, $M_0 = 8$). Circular markers indicate the threshold $(M_0, S_*(M_0))$ in the left panel and $(M_0, 0)$ in the right panel; positive hub funding begins strictly above $M_0$.](figures/fig1_threshold_and_regimes.png){#fig:regimes width=96%}

<!-- audio-description
Figure 1 has two panels showing S_*(M) (left) and w_hub^*(M) (right) versus potential budget M from 0 to 12 for S(5,3,2) (blue solid curve, threshold M_0 = 2) and S(4,3,2,2) (orange dashed curve, threshold M_0 = 8). On the left panel, S_*(M) decreases strictly with M across the translucent green region M <= 2 and passes through dots at (2, 2/3) and (8, 3/8). On the right panel, w_hub^*(M) remains identically zero on [0, M_0] and increases strictly linearly-asymptotically above M_0.
-->

Figure \ref{fig:profile} displays the diagonal equalization mechanism on $S(5, 3, 2)$ together with the strict positivity of the dual multipliers $b_i(r)$ over $(0, r_0]$.

![Vertex Green's diagonals $G_{vv}(w)$ on $S(5, 3, 2)$ at $M = 0$, $M = M_0 = 2$, and $M = 9$ (left), and dual multipliers $b_i(r)$ across vertex degrees on $(0, r_0]$ (right, circular markers at $r_0$).](figures/fig2_exponential_profile.png){#fig:profile width=96%}

<!-- audio-description
Figure 2 has two panels. Left panel: grouped bar chart of Green's diagonals across the eight interior vertices of S(5,3,2) (Hub, A1, A2, A3, A4*, B1, B2*, C1*). At M = 0 (orange bars), inner arm vertices A1, A2, A3, B1 exceed the hub; at M = M_0 = 2 (blue bars) all diagonals equalize to 2/3; at M = 9 (green bars) all equalize to 3/8. Right panel: dual multipliers b_i(r) versus r on (0, r_0] for tip-adjacent (deg=1, green solid), inner arm (deg=2, blue dashed), k=3 hub (orange dash-dot ending at (1/2, 0.4)), and k=4 hub (purple dotted ending at (1/3, 0.6)).
-->

Even at budget $M = M_0$, every multiplier $b_i(r_0)$ stays strictly bounded away from zero, locking in the global minimax optimality certificate right down to the critical hub-off endpoint.

# Sharp zero-hub regime {#sec.zerohub}

## Slack-hub impossibility {#sec.slack}

We first establish existence of a minimizer and exclude the possibility that a minimizer allocates positive weight to the hub while leaving the hub diagonal strictly below the minimax ceiling $S$.

```{=latex}
\begin{lemma}[Existence and slack-hub impossibility]\label{lem:slack}
```

For every $M \ge 0$, problem (2) admits at least one global minimizer $w^*$. Moreover, if $w$ is a minimizer of (2) with $w_0 > 0$, then necessarily $G(w)_{00} = \max_{v \in V_{\mathrm{int}}} G(w)_{vv}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.slack
label: PROVED
-->

*Proof.* For $M \ge 0$, the budget simplex $\mathcal{W}_M := \{ w \in [0, \infty)^{V_{\mathrm{int}}} : \sum_v w_v = M \}$ is compact. Because $A(w) = L_D + \mathrm{diag}(w) \succ 0$ on $\mathcal{W}_M$ (Lemma \ref{lem:spd}), the map $w \mapsto \max_{v \in V_{\mathrm{int}}} G(w)_{vv}$ is continuous on $\mathcal{W}_M$ and therefore attains its minimum.

Suppose for contradiction that $w \in \mathcal{W}_M$ is a minimizer with $w_0 > 0$ and $G(w)_{00} < S := \max_{v \in V_{\mathrm{int}}} G(w)_{vv}$. Since $L_i \ge 2$ for every arm $i$, all $k$ neighbors $N(0) = \{(1, 1), \dots, (k, 1)\}$ of the hub belong to $V_{\mathrm{int}}$. For $0 < \varepsilon \le w_0$, define the feasible perturbation
$$w(\varepsilon) := w - \varepsilon e_0 + \frac{\varepsilon}{k} \sum_{i \in N(0)} e_i \in \mathcal{W}_M. \tag{27}$$
Using the identity $\frac{d}{d\varepsilon} G(w(\varepsilon)) = -G(w(\varepsilon)) (\mathrm{diag}\, \dot{w}) G(w(\varepsilon))$ at $\varepsilon = 0$, every vertex $j \in V_{\mathrm{int}}$ satisfies
$$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} G(w(\varepsilon))_{jj} = G_{j0}^2 - \frac{1}{k} \sum_{i \in N(0)} G_{ji}^2, \qquad G := G(w). \tag{28}$$
For any $j \neq 0$, the $(0, j)$ entry of $A(w) G = I$ reads $(k + w_0) G_{0j} - \sum_{i \in N(0)} G_{ij} = 0$. Since $G$ is symmetric and entrywise positive (Lemma \ref{lem:spd}), we have $G_{0j} > 0$ and $\sum_{i \in N(0)} G_{ji} = (k + w_0) G_{j0}$. Applying Cauchy-Schwarz to this sum yields
$$\frac{1}{k} \sum_{i \in N(0)} G_{ji}^2 \ge \frac{1}{k^2} \left( \sum_{i \in N(0)} G_{ji} \right)^2 = \left(\frac{k + w_0}{k}\right)^2 G_{j0}^2 > G_{j0}^2, \tag{29}$$
where the strict inequality holds because $w_0 > 0$ and $G_{j0} > 0$. Consequently, $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} G(w(\varepsilon))_{jj} < 0$ for every $j \neq 0$. By continuity of $w \mapsto G(w)_{00}$ and finiteness of $V_{\mathrm{int}}$, choosing $\varepsilon > 0$ sufficiently small yields $G(w(\varepsilon))_{00} < S$ and $G(w(\varepsilon))_{jj} < S$ for every $j \neq 0$, so $\max_v G(w(\varepsilon))_{vv} < S$, contradicting optimality of $w$. $\square$

## Hub-Schur complement and threshold contradiction {#sec.schur}

When a funded hub achieves the minimax diagonal $D = G_{00} = S$, cutting the single edge connecting the hub to each arm yields an exact quadratic relation between the neighbor diagonal $G_{ii}$ and the hub-to-neighbor ratio $t_i := G_{0i}/D$.

```{=latex}
\begin{lemma}[Arm Schur-complement identity]\label{lem:schur}
```

Let $w : V_{\mathrm{int}} \to [0, \infty)$ satisfy $G(w)_{00} =: D$. For each first neighbor $i \in N(0)$ (supported on arm $m$ of length $L_m \ge 2$), set $t_i := G(w)_{0, i} / D > 0$. Then
$$G(w)_{ii} = t_i + D\, t_i^2. \tag{30}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.schur
label: PROVED
-->

*Proof.* Write $G := G(w)$ and $A := A(w) = L_D + \mathrm{diag}(w)$. Let $V_m := \{(m, 1), \dots, (m, L_m - 1)\}$ be the nonempty interior vertex set of arm $m$ (which contains $i = (m, 1)$), and let $A_m$ be the principal submatrix of $A$ on $V_m$. Since $A \succ 0$, its principal submatrix $A_m$ is symmetric positive definite and hence invertible. In $A$, the subset $V_m$ couples to $V_{\mathrm{int}} \setminus V_m$ solely through the single entry $A_{i, 0} = -1$. Restricting the $0$-th column equation $A G_{\cdot, 0} = e_0$ to the rows of $V_m$ gives
$$A_m G_{V_m, 0} - G_{00} e_i^{(V_m)} = 0 \implies G_{V_m, 0} = D\, A_m^{-1} e_i^{(V_m)}, \tag{31}$$
where $e_i^{(V_m)}$ is the coordinate unit vector at $i$ in $\mathbb{R}^{V_m}$. Evaluating the $i$-th component yields $(A_m^{-1})_{ii} = G_{i0}/D = t_i$ (using symmetry $G_{i0} = G_{0i}$). Likewise, restricting the $i$-th column equation $A G_{\cdot, i} = e_i$ to the rows of $V_m$ gives
$$A_m G_{V_m, i} - G_{0i} e_i^{(V_m)} = e_i^{(V_m)} \implies G_{V_m, i} = (1 + G_{0i})\, A_m^{-1} e_i^{(V_m)}. \tag{32}$$
Evaluating the $i$-th component yields $G_{ii} = (1 + D t_i)(A_m^{-1})_{ii} = (1 + D t_i) t_i = t_i + D t_i^2$. $\square$

```{=latex}
\begin{lemma}[Scalar hub-Schur contradiction]\label{lem:contradiction}
```

Let $k \ge 3$, $w_0 > 0$, $r \in (0, 1)$, $D = r / (1 - r^2)$, and $t_1, \dots, t_k \ge 0$ satisfy $t_i + D t_i^2 \le D$ for all $i = 1, \dots, k$ together with $1/D = k + w_0 - \sum_{i=1}^k t_i$. Then $r < 1/(k - 1)$ and $D < \frac{k - 1}{k(k - 2)}$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.contradiction
label: PROVED
-->

*Proof.* Substituting $D = r/(1 - r^2)$ into $t_i + D t_i^2 \le D$ and multiplying by $1 - r^2 > 0$ gives
$$(1 - r^2) t_i + r t_i^2 \le r \iff (t_i - r)(r t_i + 1) \le 0. \tag{33}$$
Since $r > 0$ and $t_i \ge 0$, we have $r t_i + 1 > 0$, which forces $t_i \le r$ for every $i = 1, \dots, k$. Summing over $i$ and substituting $1/D = (1 - r^2)/r$ into the row identity yields
$$\frac{1 - r^2}{r} = k + w_0 - \sum_{i=1}^k t_i \ge k + w_0 - k r > k(1 - r), \tag{34}$$
strictly because $w_0 > 0$. Dividing by $1 - r > 0$ gives $(1 + r)/r > k$, i.e., $1/r > k - 1$, so $r < 1/(k - 1) = r_0$. Because $s \mapsto s/(1 - s^2)$ is strictly increasing on $(0, 1)$, we obtain $D < r_0 / (1 - r_0^2) = \frac{k - 1}{k(k - 2)}$. $\square$

*Proof of Theorem \ref{thm:zerohub}.* Let $M \in [0, M_0]$ and let $w^*$ be any minimizer of (2) at budget $M$ (which exists by Lemma \ref{lem:slack}). By Theorem \ref{thm:upper} applied at $r = r_0$ (specifically inequality (26)), $S_*(M) \ge \frac{r_0}{1 - r_0^2} = \frac{k - 1}{k(k - 2)}$, with strict inequality whenever $0 \le M < M_0$. Suppose for contradiction that $w^*_0 > 0$. By Lemma \ref{lem:slack}, we must have $D := G(w^*)_{00} = S_*(M)$. Parameterizing $D = r/(1 - r^2)$ by the unique $r \in (0, 1)$, Lemma \ref{lem:schur} and optimality $G(w^*)_{ii} \le D$ imply $t_i + D t_i^2 \le D$ for all $i \in N(0)$, where $t_i = G(w^*)_{0i}/D > 0$. Moreover, the $(0, 0)$ entry of $A(w^*) G(w^*) = I$ gives $(k + w^*_0) D - \sum_{i \in N(0)} G(w^*)_{i0} = 1$, i.e., $1/D = k + w^*_0 - \sum_{i \in N(0)} t_i$. Applying Lemma \ref{lem:contradiction} forces $D < \frac{k - 1}{k(k - 2)}$, contradicting $S_*(M) \ge \frac{k - 1}{k(k - 2)}$. Thus $w^*_{\mathrm{hub}} = 0$. $\square$

Table \ref{tab:examples} records exact thresholds and numerical values across five representative stars, illustrating that $M_0$ depends only on $k$ and $h$ while $S_*(0)$ depends on the arm lengths.

| Star tree | $k$ | $h$ | $M_0$ | $S_*(M_0)$ | $G(0)_{00}$ | $S_*(0)$ |
|:---|:---:|:---:|---:|---:|---:|---:|
| $S(2, 2, 2)$ | 3 | 0 | $0$ | $2/3$ | $0.666667$ | $0.666667$ |
| $S(5, 3, 2)$ | 3 | 4 | $2$ | $2/3$ | $0.967742$ | $1.548387$ |
| $S(2, 2, 2, 2)$ | 4 | 0 | $4$ | $3/8$ | $0.500000$ | $0.625000$ |
| $S(6, 4, 4, 2)$ | 4 | 8 | $44/3$ | $3/8$ | $0.857143$ | $1.714286$ |
| $S(7, 5, 3, 2)$ | 4 | 9 | $16$ | $3/8$ | $0.850202$ | $1.991903$ |

: Threshold $M_0$, threshold minimax value $S_*(M_0)$, and unperturbed $M = 0$ diagonals on symmetric and asymmetric star trees.\label{tab:examples}

Note that in every case with $h \ge 1$ or $k \ge 4$, the unperturbed maximum diagonal $S_*(0)$ strictly exceeds both $G(0)_{00}$ and $S_*(M_0)$.

# Verification, formalization and scope {#sec.verify}

## Formalization in Lean 4 {#sec.lean}

The algebraic core of Theorems \ref{thm:upper} and \ref{thm:zerohub} is formalized in Lean 4 (Mathlib v4.36.0), where six statement signatures in the challenge specification are checked against a compiled, sorry-free library using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`:

1. **Multiplier positivity:** $b_i(r) > 0$ for all $k \ge 3$, $\deg_{\mathrm{int}}(i) \le k$, and $r \in (0, 1/(k-1)]$.
2. **Star telescoping identity:** $\sum_{i \in V_{\mathrm{int}}} b_i(r) r^{2\,\mathrm{dist}(i, j)} = 1$ for every vertex $j$ on an arbitrary unequal-arm $k$-star.
3. **Exponential kernel inverse:** $(L_D + \mathrm{diag}(w^*(r))) G^*(r) = I$.
4. **Threshold budget identity:** $M(1/(k-1)) = M_0$.
5. **Conditional quadratic lower bound:** $d \le S$ given an admissible inverse, the weighted quadratic sum identity, and the diagonal ceiling.
6. **Scalar hub-Schur implication:** assuming a funded hub ($w_0 > 0$), Schur inequalities $t_i + D t_i^2 \le D$, and the hub row equation $1/D = k + w_0 - \sum t_i$, one obtains $r < 1/(k-1)$ and $D < (k-1)/(k(k-2))$.

The remaining analytic, topological, and assembly steps remain in paper prose: nonnegativity feasibility of $w^*(r)$ on $(0, r_0]$, strict monotonicity and bijectivity of $r \mapsto M(r)$, existence and uniqueness of $r \in (0, 1)$ for $D > 0$, compactness existence of a minimizer, continuity of $w \mapsto G(w)_{vv}$ for attainment and common perturbation steps, strict entrywise positivity $G(w)_{uv} > 0$ (Lemmas \ref{lem:spd} and \ref{lem:slack}), the first-order derivative formula (28) (Lemma \ref{lem:slack}), the arm principal-submatrix restriction (31)-(32) (Lemma \ref{lem:schur}), star specialization and strictness of (26) for $M < M(r)$, uniqueness from equality in (24)-(25), and final assembly of Theorem \ref{thm:upper} with Lemmas \ref{lem:slack}-\ref{lem:contradiction} to deduce $w^*_{\mathrm{hub}} = 0$ in Theorem \ref{thm:zerohub}. All prose steps are verified line by line above and supported on sample instances by exact and numerical checks.

## Zero-libm C99 and numerical verification {#sec.c99}

An independent zero-libm C99 certifier performs exact checked 64-bit integer rational arithmetic without `math.h` or floating-point rounding. Across $S(2,2,2)$, $S(5,3,2)$, $S(2,2,2,2)$, $S(6,4,4,2)$, and $S(7,5,3,2)$ at three rational $r$ values each, it verifies $(L_D + \mathrm{diag}(w^*(r))) G^*(r) = I$, $b_i > 0$, telescoping sums, $M_0$, the hub-Schur witness, and a four-mutant selftest suite. Complementing the exact certifier, a numerical suite verifies exact rational arithmetic, 50-digit multi-precision inverses ($< 10^{-45}$), IEEE-754 double-precision inverses ($< 10^{-14}$), projected-FISTA minimax sweeps on $[0, 2.5 M_0]$ confirming $w_{\mathrm{hub}}^* = 0$ on $[0, M_0]$, and boundary-hypothesis scans.

## Scope {#sec.scope}

The theorems proved here cover discrete $k$-star trees $S(L_1, \dots, L_k)$ ($k \ge 3$, $L_i \ge 2$) with grounded outer tips and $w \ge 0$. Arms with $L_i = 1$ (reducing the hub interior degree), unbranched paths ($k = 2$), general multi-branch trees, and explicit non-hub profiles inside $0 < M < M_0$ lie outside the scope of this article.

# Concluding remarks {#sec.concluding}

Branching on a discrete star tree pushes at least one interior arm diagonal strictly above the hub diagonal at zero potential whenever $L_i \ge 3$ or $k \ge 4$. Because a slack funded hub can always be improved by distributing mass equally to its $k$ interior neighbors and a worst-case funded hub is ruled out below $M_0$ by the arm Schur complement, every optimal allocation withholds hub funding entirely up to $M_0 = h(k-2)^2/(k-1) + k(k-3)$. Above $M_0$, the exact uniform-exponential Green's kernel takes over and its optimality is certified globally by the positive rooted-tree multipliers $b_i(r)$.

# Code and data {#sec.code}

The Lean 4 formalization (`lean/`, with statement-only audit `lean/Challenge.lean`, axiom check `lean/AxiomsCheck.lean`, and compiled library `lean/StarTreeGreenMinimax/`), C99 certifier (`code/certify_star_minimax.c`, compiled across GCC 13.3 and GCC 15.2 with `-std=c99 -ffp-contract=off -mno-fma -fno-builtin`, producing `FMA=0` and byte-identical SHA-256 digests across `-O0`, `-O2`, and `-O1 -fsanitize=undefined` (`UBSan`; adding `-fsanitize=address` when virtual address space is unlimited)), Python checks and figure scripts (`code/verify.py`, `code/make_figures.py`), and archived verification logs (`results/`, including `results/boundary_scan.txt`) accompany this paper (`make check`, `make c99`, `make figures`, `make lean`). The code and data are archived at https://github.com/mik-tf/star-tree-green-diagonal-minimax-hub-threshold (DOI: 10.5281/zenodo.25837387).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Fan Chung and Shing-Tung Yau, whose formulation of discrete Green's functions in *Discrete Green's Functions*, *Journal of Combinatorial Theory, Series A* [CY00], is the starting point of the grounded-Laplacian analysis developed here.

# Use of AI {#sec.ai .unnumbered}

Gemini (Google) and ChatGPT (OpenAI) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search, refereeing, figures and drafting.

# References {#sec.refs .unnumbered}

- **[Bap14]** R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer, London, 2014, doi:10.1007/978-1-4471-6569-9.
- **[BDX04]** S. Boyd, P. Diaconis, L. Xiao, *Fastest mixing Markov chain on a graph*, SIAM Rev. **46** (2004), no. 4, 667-689, doi:10.1137/s0036144503423264.
- **[BLP06]** R. B. Bapat, A. K. Lal, S. Pati, *A q-analogue of the distance matrix of a tree*, Linear Algebra Appl. **416** (2006), no. 2-3, 799-814, doi:10.1016/j.laa.2005.12.023.
- **[CY00]** F. Chung, S.-T. Yau, *Discrete Green's functions*, J. Combin. Theory Ser. A **91** (2000), no. 1-2, 191-214, doi:10.1006/jcta.2000.3094.
- **[DMS14]** C. Dellacherie, S. Martinez, J. San Martin, *Inverse M-Matrices and Ultrametric Matrices*, Lecture Notes in Mathematics **2118**, Springer, Cham, 2014, doi:10.1007/978-3-319-10298-6.
- **[GBS08]** A. Ghosh, S. Boyd, A. Saberi, *Minimizing effective resistance of a graph*, SIAM Rev. **50** (2008), no. 1, 37-66, doi:10.1137/050645452.
- **[RC18]** A. Roverato, R. Castelo, *Differential networking with path weights in Gaussian trees*, Proc. Mach. Learn. Res. **72** (2018), 404-415.
- **[RH25]** S. Rosa, R. Harman, *Laplacian network optimization via information functions*, arXiv:2512.19279 (2025).
- **[Wan26]** G. Wang, *Principal minors of effective-resistance matrices and local resistance radii*, arXiv:2606.18061 (2026).
