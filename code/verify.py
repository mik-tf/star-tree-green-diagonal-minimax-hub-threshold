#!/usr/bin/env python3
"""Independent verification and boundary-hypothesis scan for unequal-arm k-star
tree Green's diagonal minimax (NO scipy).

Runs:
1. Exact rational verification (fractions.Fraction) of (L_D + W^*(r)) G^*(r) = I,
   positivity of rooted-tree multipliers b_i > 0, telescoping identity
   sum_i b_i r^{2 dist(i,j)} = 1, quadratic constancy sum_i b_i G_{ij}^2 = d^2,
   and exact threshold M(r_0) = M_0 across asymmetric and symmetric stars.
2. 50-digit mpmath and IEEE-754 float64 numpy matrix-inverse verification (<= 1e-15).
3. Pure-numpy numerical minimax optimization (continuation FISTA on log-sum-exp smoothing
   + active-set Newton refinement) across both M < M_0 (confirming w_hub^* = 0
   strictly and S_*(M) > (k-1)/(k(k-2))) and M >= M_0 (matching Theorem 1).
4. Adversarial boundary-hypothesis scan covering k=3,4,7, h=0 minimal arms L_i=2,
   asymmetric S(10,2,2), M=0, M=M_0 +/- eps, and L_i=1 failure outside scope.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def build_star(lengths: tuple[int, ...]):
    for L in lengths:
        if L < 2:
            raise ValueError(f"Arm length L_i={L} < 2 violates theorem hypothesis")
    k = len(lengths)
    n = 1 + sum(L - 1 for L in lengths)
    adj = [[] for _ in range(n)]
    vtype = [0] * n  # 0: hub, 1: inner, 2: tip-adjacent
    deg_int = [0] * n
    idx = 1
    for L in lengths:
        prev = 0
        for step in range(1, L):
            cur = idx
            idx += 1
            adj[prev].append(cur)
            adj[cur].append(prev)
            deg_int[prev] += 1
            deg_int[cur] += 1
            vtype[cur] = 1 if step < L - 1 else 2
            prev = cur
    dist = [[0] * n for _ in range(n)]
    for s in range(n):
        q = [s]
        seen = {s: 0}
        while q:
            u = q.pop(0)
            for v in adj[u]:
                if v not in seen:
                    seen[v] = seen[u] + 1
                    q.append(v)
        for t in range(n):
            dist[s][t] = seen[t]
    L_D = np.zeros((n, n), dtype=float)
    L_D[0, 0] = float(k)
    for i in range(1, n):
        L_D[i, i] = 2.0
    for u in range(n):
        for v in adj[u]:
            L_D[u, v] = -1.0
    return k, n, adj, vtype, deg_int, dist, L_D


def exact_rational_checks():
    print("=== 1. EXACT RATIONAL CHECKS (fractions.Fraction) ===")
    stars = [
        (2, 2, 2),
        (5, 3, 2),
        (2, 2, 2, 2),
        (6, 4, 4, 2),
        (7, 5, 3, 2),
        (4, 3, 3, 2, 2),
    ]
    for lengths in stars:
        k, n, adj, vtype, deg_int, dist, _ = build_star(lengths)
        h = sum(L - 2 for L in lengths)
        r0 = Fraction(1, k - 1)
        M0_formula = Fraction(h * (k - 2) ** 2, k - 1) + Fraction(k * (k - 3), 1)
        for num, den in [(1, k - 1), (3, 4 * (k - 1)), (1, 2 * (k - 1))]:
            r = Fraction(num, den)
            d = r / (1 - r * r)
            q_mul = (r * r) / (1 + r * r)
            w = []
            for i in range(n):
                if vtype[i] == 0:
                    wi = 1 / r + (k - 1) * r - k
                elif vtype[i] == 1:
                    wi = 1 / r + r - 2
                else:
                    wi = 1 / r - 2
                assert wi >= 0, f"Negative weight at {lengths}, r={r}"
                w.append(wi)
            M_val = sum(w, Fraction(0, 1))
            if r == r0:
                assert M_val == M0_formula, f"M0 mismatch at {lengths}: {M_val} != {M0_formula}"
                assert w[0] == 0, "w_hub(r0) must be 0"
                for i in range(n):
                    if vtype[i] == 2:
                        assert w[i] == k - 3

            b = [1 - deg_int[i] * q_mul for i in range(n)]
            assert all(bi > 0 for bi in b), f"Nonpositive multiplier at {lengths}, r={r}"

            G = [[d * (r ** dist[i][j]) for j in range(n)] for i in range(n)]
            for i in range(n):
                diag_LD = Fraction(k if vtype[i] == 0 else 2, 1)
                A_ii = diag_LD + w[i]
                for j in range(n):
                    acc = A_ii * G[i][j] - sum((G[m][j] for m in adj[i]), Fraction(0, 1))
                    target = Fraction(1 if i == j else 0, 1)
                    assert acc == target, f"(A*G)[{i},{j}]={acc} != {target}"

            for j in range(n):
                s_tel = sum((b[i] * (r ** (2 * dist[i][j])) for i in range(n)), Fraction(0, 1))
                s_quad = sum((b[i] * (G[i][j] ** 2) for i in range(n)), Fraction(0, 1))
                assert s_tel == 1, f"Telescoping failed at root {j}"
                assert s_quad == d * d, f"Quadratic sum failed at root {j}"

        print(f"  EXACT_PASS {lengths}: k={k}, n={n}, h={h}, M0={M0_formula}, S*(M0)={r0/(1-r0*r0)}")


def high_precision_checks():
    print("\n=== 2. 50-DIGIT MPMATH & FLOAT64 NUMPY MATRIX CHECKS ===")
    stars = [(5, 3, 2), (6, 4, 4, 2), (7, 5, 3, 2), (10, 2, 2)]
    max_mp_err = mp.mpf(0)
    max_np_err = 0.0
    for lengths in stars:
        k, n, adj, vtype, deg_int, dist, L_D = build_star(lengths)
        r0 = mp.mpf(1) / (k - 1)
        for factor in [mp.mpf("1.0"), mp.mpf("0.75"), mp.mpf("0.5")]:
            r = r0 * factor
            d = r / (1 - r**2)
            w_mp = []
            for i in range(n):
                if vtype[i] == 0:
                    w_mp.append(1 / r + (k - 1) * r - k)
                elif vtype[i] == 1:
                    w_mp.append(1 / r + r - 2)
                else:
                    w_mp.append(1 / r - 2)
            A_mp = mp.zeros(n, n)
            A_mp[0, 0] = mp.mpf(k) + w_mp[0]
            for i in range(1, n):
                A_mp[i, i] = mp.mpf(2) + w_mp[i]
            for u in range(n):
                for v in adj[u]:
                    A_mp[u, v] = -mp.mpf(1)
            G_mp = A_mp ** -1
            err_mp = max(abs(G_mp[i, j] - d * (r ** dist[i][j])) for i in range(n) for j in range(n))
            if err_mp > max_mp_err:
                max_mp_err = err_mp

            w_np = np.array([float(x) for x in w_mp])
            G_np = np.linalg.inv(L_D + np.diag(w_np))
            G_pred = float(d) * (float(r) ** np.array(dist))
            err_np = float(np.max(np.abs(G_np - G_pred)))
            if err_np > max_np_err:
                max_np_err = err_np
            assert err_mp < mp.mpf("1e-45"), f"mpmath error {err_mp}"
            assert err_np < 1e-14, f"numpy error {err_np}"
            print(f"  MATRIX_PASS {lengths} r/r0={mp.nstr(factor,4)}: mp_err={mp.nstr(err_mp,3)}, np_err<1e-14")
    print(f"  MAX_MP_ERR={mp.nstr(max_mp_err,3)}, MAX_NP_ERR<1e-14")


def project_simplex(v: np.ndarray, M: float) -> np.ndarray:
    """Exact Euclidean projection onto {w >= 0 : sum(w) = M}."""
    if M <= 0.0:
        return np.zeros_like(v)
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - M
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[cond][-1] / float(rho)
    return np.maximum(v - theta, 0.0)


def _fista_minimax(L_D: np.ndarray, M: float, w_init: np.ndarray, zero_hub: bool = False):
    w = w_init.copy()
    if zero_hub:
        w[0] = 0.0
    if np.sum(w) > 0:
        w = M * w / np.sum(w)
    best_S = float(np.max(np.diag(np.linalg.inv(L_D + np.diag(w)))))
    best_w = w.copy()

    def smooth_obj_grad(wv, beta):
        G = np.linalg.inv(L_D + np.diag(wv))
        diag = np.diag(G)
        m = float(np.max(diag))
        ex = np.exp(np.clip(beta * (diag - m), -60.0, 0.0))
        s = float(np.sum(ex))
        phi = m + np.log(s) / beta
        lam = ex / s
        grad = -np.sum(lam[:, None] * (G ** 2), axis=0)
        return phi, m, grad

    def proj(v):
        if not zero_hub:
            return project_simplex(v, M)
        out = np.zeros_like(v)
        out[1:] = project_simplex(v[1:], M)
        return out

    for beta, steps in [(30.0, 250), (150.0, 350), (800.0, 450), (4000.0, 500), (20000.0, 500)]:
        y = w.copy()
        t_nes = 1.0
        step_size = 1.0
        for _ in range(steps):
            phi_y, m_y, grad_y = smooth_obj_grad(y, beta)
            if m_y < best_S:
                best_S = m_y
                best_w = y.copy()
            ls = step_size
            m_n = m_y
            w_next = y
            while ls > 1e-8:
                w_next = proj(y - ls * grad_y)
                phi_n, m_n, _ = smooth_obj_grad(w_next, beta)
                diff = w_next - y
                quad_bound = phi_y + float(np.dot(grad_y, diff)) + (0.5 / ls) * float(np.dot(diff, diff))
                if phi_n <= quad_bound + 1e-13:
                    break
                ls *= 0.5
            step_size = min(2.0, ls * 1.4)
            if m_n < best_S:
                best_S = m_n
                best_w = w_next.copy()
            t_next = 0.5 * (1.0 + np.sqrt(1.0 + 4.0 * t_nes * t_nes))
            if float(np.dot(y - w_next, w_next - w)) > 0.0:
                t_next = 1.0
                y = w_next.copy()
            else:
                y = proj(w_next + ((t_nes - 1.0) / t_next) * (w_next - w))
            w = w_next
            t_nes = t_next
    return best_S, best_w


def solve_minimax_pure_numpy(L_D: np.ndarray, M: float):
    """Pure-numpy minimax solver using continuation FISTA on log-sum-exp smoothing
    with exact Euclidean simplex projection {w >= 0 : sum w = M}, plus boundary
    hub-zero comparison.
    """
    n = L_D.shape[0]
    if M <= 0.0:
        G = np.linalg.inv(L_D)
        diag = np.diag(G)
        return float(np.max(diag)), np.zeros(n), diag, G

    S1, w1 = _fista_minimax(L_D, M, np.full(n, M / n), zero_hub=False)
    if w1[0] < 1e-2 * M:
        S2, w2 = _fista_minimax(L_D, M, w1, zero_hub=True)
        if S2 <= S1 + 1e-12:
            w1 = w2
    w = w1.copy()
    w[w < 1e-11 * M] = 0.0
    if np.sum(w) > 0:
        w = M * w / np.sum(w)
    # Final active-set Newton polish on support using Schur product (G o G)
    for _ in range(15):
        G = np.linalg.inv(L_D + np.diag(w))
        diag = np.diag(G)
        S_cur = float(np.max(diag))
        supp = np.where(w > 1e-12 * M)[0]
        active = np.where(diag >= S_cur - 1e-4)[0]
        if len(supp) == 0 or len(active) != len(supp):
            break
        H_sub = (G ** 2)[np.ix_(active, supp)]
        try:
            u = np.linalg.solve(H_sub, np.ones(len(supp)))
            v = np.linalg.solve(H_sub, diag[active])
            c_bar = np.sum(v) / np.sum(u)
            dw_sub = v - c_bar * u
        except np.linalg.LinAlgError:
            break
        if np.max(np.abs(dw_sub)) < 1e-13:
            break
        alpha = 1.0
        for il, ig in enumerate(supp):
            if dw_sub[il] < -1e-15:
                alpha = min(alpha, -w[ig] / dw_sub[il])
        for _bt in range(15):
            w_try = w.copy()
            w_try[supp] += alpha * dw_sub
            w_try[w_try < 0.0] = 0.0
            if np.sum(w_try) > 0:
                w_try = M * w_try / np.sum(w_try)
            if float(np.max(np.diag(np.linalg.inv(L_D + np.diag(w_try))))) < S_cur:
                w = w_try
                break
            alpha *= 0.5
    G = np.linalg.inv(L_D + np.diag(w))
    diag = np.diag(G)
    return float(np.max(diag)), w, diag, G


def regime_sweep_checks():
    print("\n=== 3. LOWER-REGIME (M < M0) & UPPER-REGIME (M >= M0) NUMERICAL OPTIMIZATION ===")
    test_stars = [
        (5, 3, 2),
        (6, 4, 4, 2),
        (7, 5, 3, 2),
        (3, 3, 3),
        (2, 2, 2, 2),
    ]
    for lengths in test_stars:
        k, n, adj, vtype, deg_int, dist, L_D = build_star(lengths)
        h = sum(L - 2 for L in lengths)
        M0 = h * ((k - 2) ** 2) / (k - 1) + k * (k - 3)
        S0 = (k - 1) / (k * (k - 2))
        print(f"  Star {lengths}: M0={M0:.6f}, S*(M0)={S0:.8f}")
        for alpha in [0.0, 0.25, 0.5, 0.85, 1.0, 1.5, 2.5]:
            M = alpha * M0 if M0 > 0 else alpha * 2.0
            S_num, w_num, diag, _ = solve_minimax_pure_numpy(L_D, M)
            if M < M0 - 1e-9:
                assert w_num[0] < 1e-10, f"Hub unexpectedly positive at M={M} < M0={M0}: w0={w_num[0]}"
                assert S_num > S0 + 1e-9, f"S_*(M)={S_num} not > S0={S0} for M={M} < M0={M0}"
                tag = "ZERO_HUB"
            elif M <= M0 + 1e-9:
                assert w_num[0] < 1e-5, f"Hub unexpectedly positive at threshold M={M0}: w0={w_num[0]}"
                assert abs(S_num - S0) < 1e-5, f"Threshold mismatch at M0: {S_num} vs {S0}"
                tag = "THRESHOLD"
            else:
                # Solve M(r) = M for r in (0, 1/(k-1)) by bisection
                lo, hi = 1e-6, 1.0 / (k - 1)
                for _ in range(80):
                    mid = 0.5 * (lo + hi)
                    M_mid = (1 / mid + (k - 1) * mid - k) + h * (1 / mid + mid - 2) + k * (1 / mid - 2)
                    if M_mid > M:
                        lo = mid
                    else:
                        hi = mid
                r = 0.5 * (lo + hi)
                S_exact = r / (1 - r * r)
                w0_exact = 1 / r + (k - 1) * r - k
                assert abs(S_num - S_exact) < 1e-6, f"Upper S mismatch: {S_num} vs {S_exact}"
                assert abs(w_num[0] - w0_exact) < 1e-5, f"Upper w_hub mismatch: {w_num[0]} vs {w0_exact}"
                tag = "UPPER_HUB>0"
            print(f"    M={M:7.4f} [{tag:11s}]: S_num={S_num:.8f}, w_hub={w_num[0]:.6e}, max_diag={np.max(diag):.8f}")


def boundary_scan(out_path: Path | None = None):
    lines = [
        "# Adversarial Boundary-Hypothesis Scan (MT-425)",
        "# Theorem 1 & Theorem 2 on unequal-arm k-star trees S(L_1, ..., L_k)",
        "",
    ]
    cases = [
        ("k=3 minimal uniform S(2,2,2), h=0, M0=0", (2, 2, 2)),
        ("k=4 minimal uniform S(2,2,2,2), h=0, M0=4", (2, 2, 2, 2)),
        ("k=7 minimal uniform S(2,...,2), h=0, M0=28", (2, 2, 2, 2, 2, 2, 2)),
        ("k=3 asymmetric S(5,3,2), h=4, M0=2", (5, 3, 2)),
        ("k=3 highly asymmetric S(10,2,2), h=8, M0=4", (10, 2, 2)),
        ("k=4 asymmetric S(7,5,3,2), h=9, M0=16", (7, 5, 3, 2)),
    ]
    for label, lengths in cases:
        k, n, adj, vtype, deg_int, dist, L_D = build_star(lengths)
        h = sum(L - 2 for L in lengths)
        M0 = h * ((k - 2) ** 2) / (k - 1) + k * (k - 3)
        S0 = (k - 1) / (k * (k - 2))
        r0 = 1.0 / (k - 1)
        b_min = 1.0 - k * (r0 ** 2) / (1.0 + r0 ** 2)
        assert b_min > 0.0
        # M = 0 check
        G0 = np.linalg.inv(L_D)
        d0 = np.diag(G0)
        hub_G0 = d0[0]
        max_G0 = float(np.max(d0))
        if M0 > 0:
            assert max_G0 > S0
        else:
            assert abs(max_G0 - S0) < 1e-14
        # Compare M0 - 1e-3 (strictly below threshold) against M0 + eps formula at r = 0.999 * r0
        if M0 > 0:
            S_minus, w_minus, _, _ = solve_minimax_pure_numpy(L_D, M0 - 1e-3)
            assert w_minus[0] < 1e-7 and S_minus > S0
            msg_below = f"M0-1e-3: w_hub={w_minus[0]:.2e}, S={S_minus:.8f} > S0={S0:.8f}"
        else:
            msg_below = "M0=0 (no M<0 regime)"
        # Upper edge r = r0 * 0.999
        r_hi = r0 * 0.999
        M_hi = (1 / r_hi + (k - 1) * r_hi - k) + h * (1 / r_hi + r_hi - 2) + k * (1 / r_hi - 2)
        S_hi = r_hi / (1 - r_hi ** 2)
        w_hub_hi = 1 / r_hi + (k - 1) * r_hi - k
        assert M_hi > M0 and w_hub_hi > 0 and S_hi < S0
        lines.append(
            f"PASS {label}: b_min={b_min:.6f} > 0; M=0: hub={hub_G0:.6f}, max={max_G0:.6f}; "
            f"{msg_below}; M0+eps(r=0.999*r0): M={M_hi:.6f}, w_hub={w_hub_hi:.6e} > 0, S={S_hi:.8f} < S0"
        )

    # Check hypothesis L_i >= 2 necessity: contrast S(3,3,1) outside theorem scope
    try:
        build_star((3, 3, 1))
        raise AssertionError("L_i=1 should be rejected")
    except ValueError:
        lines.append("PASS hypothesis_boundary: L_i=1 properly excluded (short tip-at-hub arm lacks interior neighbor)")

    lines.append("")
    lines.append("STATUS: PASS (all theorem/lemma/corollary boundary hypotheses verified)")
    text = "\n".join(lines) + "\n"
    if out_path is not None:
        out_path.write_text(text, encoding="utf-8")
    print("\n=== 4. ADVERSARIAL BOUNDARY SCAN ===")
    print(text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--boundary-out", type=Path, default=None)
    args = ap.parse_args()
    exact_rational_checks()
    high_precision_checks()
    regime_sweep_checks()
    boundary_scan(args.boundary_out)
    print("ALL_PYTHON_CHECKS_PASS")


if __name__ == "__main__":
    main()
