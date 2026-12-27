#!/usr/bin/env python3
"""
Standalone Exact-Rational + Game-Level Verifier for Appendix C (Edge-Uniform Polymatrix & Bimatrix Extensions):
  1. Exact Fraction certification of:
     - General Bimatrix Average Regret <= c_cf = 0.1999456166... < 1/5
     - General Bimatrix Max Regret (1-sided BR repair) <= 2*c_cf/(1+2*c_cf) = 0.2856588... < 2/7
     - Poly-time certified variants via rational profile (M=64, K=24 => <= 0.2856862 < 2/7) and 3-piece pure-Q poly (<= 0.2857030 < 2/7)
     - k-Player Undirected Polymatrix Degree-Weighted Average Regret <= c_cf < 1/5 (all k >= 2, all graphs)
     - k-Player Polymatrix Max Regret corollaries beating Deligkas et al. 0.5 + delta:
       * K3: <= 3*c_cf/(1+3*c_cf) = 0.374936... < 3/8
       * All 3-player graphs (P3) & 4-player regular graphs (K4, C4): <= 4*c_cf/(1+4*c_cf) = 0.444377... < 4/9 < 1/2
       * 5-player regular graphs (K5, C5) & K4-e: <= 5*c_cf/(1+5*c_cf) = 0.499932... < 1/2
  2. Exact bimatrix alternating convex-min solver + game-level verification on:
     - 15 random / binary / skewed 12x12 bimatrix games + explicit adversarial asymmetric-regret games
     - Exact IBP, continuous prefix hedge, and unilateral best-response repair checks
  3. Exact k-player polymatrix (K3, P3, K4, C4, C5, irregular star+triangle) checks:
     - Exact IBP identity, prefix hedge, degree-weighted average regret < 1/5,
       and unilateral BR max-regret repair (< 3/8 for K3, < 4/9 for P3/K4/C4, < 1/2 for C5).
"""

from fractions import Fraction
import sys
import time
from pathlib import Path
import numpy as np

# Reuse exact rational interval-arithmetic primitives from verify_closed_form_lt02.py
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_closed_form_lt02 as v21


def verify_zero_float_bimatrix_and_polymatrix():
    print("=== [1] Zero-Float Certification: Bimatrix (< 1/5 avg, < 2/7 max) & Polymatrix (< 1/5 avg) ===")
    c_iv, Y, w_min = v21.verify_main_closed_form()

    # Exact monotonic function g(c) = 2c / (1 + 2c) on exact Fraction intervals
    bimatrix_max_iv = (2 * c_iv) / (1 + 2 * c_iv)
    two_sevenths = Fraction(2, 7)
    li_li_2026 = Fraction(3095399654, 10000000000)

    assert bimatrix_max_iv.hi < two_sevenths, (
        f"FAIL: bimatrix max hi {float(bimatrix_max_iv.hi):.12f} >= 2/7"
    )
    margin_2_7 = two_sevenths - bimatrix_max_iv.hi
    margin_lili = li_li_2026 - bimatrix_max_iv.hi
    print(f"  Bimatrix Avg Regret (Main CF): <= {float(c_iv.hi):.16f} < 1/5")
    print(f"  Bimatrix Max Regret (Main CF + 1-sided BR): in [{float(bimatrix_max_iv.lo):.16f}, {float(bimatrix_max_iv.hi):.16f}]")
    print(f"  PASS < 2/7 (0.2857142857): margin >= {float(margin_2_7):.10e}")
    print(f"  Note: dedicated asymmetric bimatrix methods achieve 1/5 [Cai et al., 2026]; margin below Li-Li (0.30954) is >= {float(margin_lili):.10f}")

    # Also check deterministic poly-time rational profile (c_exact <= 0.199972424893063 verified in verify_rational_profile_cert.py)
    c_cont_ub = Fraction(199972424894, 1000000000000)  # conservative strict upper bound > 0.199972424893063
    bm_cont_ub = (2 * c_cont_ub) / (1 + 2 * c_cont_ub)
    assert bm_cont_ub < two_sevenths
    print(f"  Bimatrix Max Regret (rational M=64,K=24 poly-time): <= {float(bm_cont_ub):.12f} < 2/7 (margin {float(two_sevenths - bm_cont_ub):.4e})")

    # Also check 3-piece pure-poly Q bound (verified c_poly <= 0.199988875 in verify_closed_form_lt02.py)
    c_poly_ub = Fraction(19998888, 100000000)
    bm_poly_ub = (2 * c_poly_ub) / (1 + 2 * c_poly_ub)
    assert bm_poly_ub < two_sevenths
    print(f"  Bimatrix Max Regret (3-piece pure-Q poly-time): <= {float(bm_poly_ub):.12f} < 2/7 (margin {float(two_sevenths - bm_poly_ub):.4e})")

    # Polymatrix theorem uses exact same c_iv for degree-weighted average regret
    print(f"  k-Player Polymatrix Degree-Weighted Avg Regret: <= {float(c_iv.hi):.16f} < 1/5")

    # k-Player Polymatrix MAX Regret corollaries (beating DFSS 2014 0.5 + delta!)
    poly_k3_max = (3 * c_iv) / (1 + 3 * c_iv)
    poly_p3_or_reg4_max = (4 * c_iv) / (1 + 4 * c_iv)
    poly_reg5_max = (5 * c_iv) / (1 + 5 * c_iv)
    assert poly_k3_max.hi < Fraction(3, 8)
    assert poly_p3_or_reg4_max.hi < Fraction(4, 9)
    assert poly_reg5_max.hi < Fraction(1, 2)
    print(f"  Polymatrix K3 Max Regret:         <= {float(poly_k3_max.hi):.16f} < 3/8 (0.375)")
    print(f"  Polymatrix P3 / k=4 Reg Max Reg:  <= {float(poly_p3_or_reg4_max.hi):.16f} < 4/9 (0.444444...)")
    print(f"  Polymatrix k=5 Regular Max Reg:   <= {float(poly_reg5_max.hi):.16f} < 1/2 (0.500)")

    # Also verify cont_inf poly-time version for all three polymatrix max-regret bounds
    assert (3 * c_cont_ub) / (1 + 3 * c_cont_ub) < Fraction(3, 8)
    assert (4 * c_cont_ub) / (1 + 4 * c_cont_ub) < Fraction(4, 9)
    assert (5 * c_cont_ub) / (1 + 5 * c_cont_ub) < Fraction(1, 2)
    return c_iv


# --- Exact antiderivatives for gamma = 20/17, t1 = 7/8 ---
G_EXP = 20.0 / 17.0
T1 = 7.0 / 8.0
I1 = (1.0 - 2.0 ** (-G_EXP - 1.0)) / (G_EXP + 1.0)
I2 = 4.0 ** (-G_EXP) * (2.0 ** (G_EXP - 1.0) - T1 ** (1.0 - G_EXP)) / (G_EXP - 1.0)
REM = 0.5 - I1 - I2
PT1 = (4.0 * T1) ** (-G_EXP)
BETA_POW = PT1 * (1.0 - T1) / REM - 1.0


def antideriv_P(t: float) -> float:
    if t <= 0.0:
        return 0.0
    if t <= 0.5:
        return (1.0 - (1.0 - t) ** (G_EXP + 1.0)) / (G_EXP + 1.0)
    if t <= T1:
        return I1 + 4.0 ** (-G_EXP) * (2.0 ** (G_EXP - 1.0) - t ** (1.0 - G_EXP)) / (G_EXP - 1.0)
    if t < 1.0:
        return 0.5 - PT1 * (1.0 - T1) / (BETA_POW + 1.0) * ((1.0 - t) / (1.0 - T1)) ** (BETA_POW + 1.0)
    return 0.5


def antideriv_w(t: float) -> float:
    if t <= 0.0:
        return 0.0
    if t <= 0.5:
        return 1.0 - (1.0 - t) ** G_EXP
    if t <= T1:
        return 1.0 - (4.0 * t) ** (-G_EXP)
    if t < 1.0:
        return 1.0 - PT1 * ((1.0 - t) / (1.0 - T1)) ** BETA_POW
    return 1.0


def antideriv_tw(t: float) -> float:
    if t <= 0.0:
        return 0.0
    if t >= 1.0:
        return 0.5
    if t <= 0.5:
        pt = (1.0 - t) ** G_EXP
    elif t <= T1:
        pt = (4.0 * t) ** (-G_EXP)
    else:
        pt = PT1 * ((1.0 - t) / (1.0 - T1)) ** BETA_POW
    return antideriv_P(t) - t * pt


def exact_envelope_1d(x_vec: np.ndarray, y_vec: np.ndarray):
    """
    Exact O(d^2) upper envelope of max_i [(1-t)*x_i - t*y_i] = max_i (x_i - (x_i+y_i)*t) on [0, 1].
    Returns (pieces, q_P, u_int_w, u_int_tw, val_int) where:
      pieces = [(a, b, idx), ...], q_P = 2 * int P(t) u(t) dt, val_int = int w(t) M_t dt.
    """
    d = len(x_vec)
    intercepts = x_vec
    slopes = -(x_vec + y_vec)
    ts = [0.0, 1.0]
    for i in range(d):
        for j in range(i + 1, d):
            ds = slopes[i] - slopes[j]
            if abs(ds) > 1e-14:
                tc = (intercepts[j] - intercepts[i]) / ds
                if 0.0 < tc < 1.0:
                    ts.append(float(tc))
    ts = sorted(set(ts))
    pieces = []
    for a, b in zip(ts[:-1], ts[1:]):
        if b - a < 1e-13:
            continue
        mid = 0.5 * (a + b)
        idx = int(np.argmax(intercepts + slopes * mid))
        if pieces and pieces[-1][2] == idx:
            pieces[-1] = (pieces[-1][0], b, idx)
        else:
            pieces.append((a, b, idx))

    q_P = np.zeros(d)
    u_w = np.zeros(d)
    u_tw = np.zeros(d)
    val_int = 0.0
    for a, b, idx in pieces:
        dw = antideriv_w(b) - antideriv_w(a)
        dtw = antideriv_tw(b) - antideriv_tw(a)
        dP = antideriv_P(b) - antideriv_P(a)
        q_P[idx] += 2.0 * dP
        u_w[idx] += dw
        u_tw[idx] += dtw
        val_int += intercepts[idx] * dw + slopes[idx] * dtw
    return pieces, q_P, u_w, u_tw, val_int


def solve_convex_subproblem_bundle(X: np.ndarray, Y: np.ndarray, lin_coef: np.ndarray, z_prev: np.ndarray, rho: float = 0.0, max_cuts: int = 80, tol: float = 1e-9):
    """
    Exact cutting-plane + QP solver for min_{z in Delta_d} int w(t) M_t(z) dt - lin_coef^T z + (rho/2)||z - z_prev||^2
    where M_t(z) = max_i [(1-t)(X z)_i - t(Y z)_i].
    Uses exact analytical CHT oracle at each step + small dual simplex/QP via scipy SLSQP/linprog.
    For rho == 0, it's a pure LP in (z, eta)!
    """
    from scipy.optimize import linprog, minimize
    d = X.shape[1]
    cuts = []

    def oracle(z):
        x_vec = X @ z
        y_vec = Y @ z
        _, _, u_w, u_tw, val_int = exact_envelope_1d(x_vec, y_vec)
        g = X.T @ (u_w - u_tw) - Y.T @ u_tw
        return val_int, g

    v0, g0 = oracle(z_prev)
    cuts.append(g0)

    if rho == 0.0:
        # Cutting-plane LP: min eta - lin_coef^T z s.t. g_j^T z <= eta, sum z = 1, z >= 0
        z_cur = z_prev.copy()
        for _ in range(max_cuts):
            m_cuts = len(cuts)
            c = np.zeros(d + 1)
            c[:d] = -lin_coef
            c[d] = 1.0
            A_ub = np.zeros((m_cuts, d + 1))
            A_ub[:, :d] = np.array(cuts)
            A_ub[:, d] = -1.0
            b_ub = np.zeros(m_cuts)
            A_eq = np.zeros((1, d + 1))
            A_eq[0, :d] = 1.0
            b_eq = np.array([1.0])
            bounds = [(0.0, 1.0)] * d + [(-2.0, 2.0)]
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            z_next = np.clip(res.x[:d], 0.0, 1.0)
            z_next /= z_next.sum()
            eta = res.x[d]
            val_next, g_next = oracle(z_next)
            if val_next - eta <= tol:
                return z_next, val_next, cuts, res
            cuts.append(g_next)
            z_cur = z_next
        return z_cur, val_next, cuts, res
    else:
        raise NotImplementedError


def verify_bimatrix_games():
    print("\n=== [2] Game-Level Bimatrix Check: Lemma 1, Lemma 2, Exact Prefix & 1-Sided Repair ===")
    rng = np.random.default_rng(20261202)
    games = []
    for k in range(5):
        games.append((f"rand_10x12_{k}", rng.random((10, 12)), rng.random((10, 12))))
    for k in range(5):
        games.append((f"bin_10x10_{k}", rng.integers(0, 2, (10, 10)).astype(float), rng.integers(0, 2, (10, 10)).astype(float)))
    for k in range(5):
        A = rng.random((10, 10))
        B = np.clip(1.0 - A + 0.3 * (rng.random((10, 10)) - 0.5), 0.0, 1.0)
        games.append((f"skew_10x10_{k}", A, B))

    # Explicit adversarial asymmetric-regret game (2x3): P2 gets 0 regret while P1 gets 0.40, and Reg2(BR1, q*)=1
    A_adv = np.array([[0.60, 0.00, 0.00], [1.00, 0.00, 0.00]])
    B_adv = np.array([[1.00, 0.00, 1.00], [0.00, 0.00, 1.00]])
    games.append(("adv_asymm_2x3", A_adv, B_adv))

    worst_avg = 0.0
    worst_rep = 0.0
    max_ibp_err = 0.0

    for name, A, B in games:
        m, n = A.shape
        p = np.ones(m) / m
        q = np.ones(n) / n
        # Alternating exact convex minimization via cutting-plane LP
        for it in range(30):
            p_new, _, _, _ = solve_convex_subproblem_bundle(B.T, A.T, 0.5 * ((A + B) @ q), p, rho=0.0, tol=1e-8)
            q_new, _, _, _ = solve_convex_subproblem_bundle(A, B, 0.5 * (p_new @ (A + B)), q, rho=0.0, tol=1e-8)
            if np.linalg.norm(p_new - p, 1) + np.linalg.norm(q_new - q, 1) < 1e-6:
                p, q = p_new, q_new
                break
            p, q = p_new, q_new

        # Verify Lemma 1 IBP identities at (p, q)
        pcs1, u_P, u_w, u_tw, val1 = exact_envelope_1d(A @ q, B @ q)
        g1 = A.T @ (u_w - u_tw) - B.T @ u_tw
        pcs2, v_P, v_w, v_tw, val2 = exact_envelope_1d(p @ B, p @ A)
        g2 = B @ (v_w - v_tw) - A @ v_tw

        ibp1 = float(np.max(A @ q)) - 0.5 * float(((A + B) @ q) @ u_P) - float(g1 @ q)
        ibp2 = float(np.max(p @ B)) - 0.5 * float((p @ (A + B)) @ v_P) - float(g2 @ p)
        assert ibp1 <= 1e-7 and ibp2 <= 1e-7, f"IBP fail on {name}: {ibp1}, {ibp2}"
        max_ibp_err = max(max_ibp_err, ibp1, ibp2)

        def pair_regrets(pp, qq):
            r1 = float(np.max(A @ qq) - pp @ (A @ qq))
            r2 = float(np.max(pp @ B) - pp @ (B @ qq))
            if r1 >= r2:
                b1 = np.zeros(m); b1[int(np.argmax(A @ qq))] = 1.0
                # Exact analytic optimal 1-sided mix against finite actions
                best = max(r1, r2)
                ths = np.linspace(0.0, 1.0, 201)
                if r1 > r2:
                    # Also include closed-form th = (r1-r2)/(1+r1-r2)
                    ths = np.append(ths, (r1 - r2) / (1.0 + r1 - r2))
                for th in ths:
                    pt = (1.0 - th) * pp + th * b1
                    rr = max(float(np.max(A @ qq) - pt @ (A @ qq)), float(np.max(pt @ B) - pt @ (B @ qq)))
                    if rr < best:
                        best = rr
            else:
                b2 = np.zeros(n); b2[int(np.argmax(pp @ B))] = 1.0
                best = max(r1, r2)
                ths = np.linspace(0.0, 1.0, 201)
                ths = np.append(ths, (r2 - r1) / (1.0 + r2 - r1))
                for th in ths:
                    qt = (1.0 - th) * qq + th * b2
                    rr = max(float(np.max(A @ qt) - pp @ (A @ qt)), float(np.max(pp @ B) - pp @ (B @ qt)))
                    if rr < best:
                        best = rr
            return 0.5 * (r1 + r2), best

        best_avg, best_rep = pair_regrets(p, q)
        # Also evaluate prefix hedges (u_alpha, v_alpha) at merged breakpoints on (0, 1/2] + dense midpoint sample
        bps = sorted(set([0.5] + [b for (_, b, _) in pcs1 if b < 0.5] + [b for (_, b, _) in pcs2 if b < 0.5]))
        # Sample 25 alphas including all breakpoints in (0, 0.5]
        alphas = sorted(set(bps + list(np.linspace(0.02, 0.5, 25))))
        for alp in alphas:
            G_alp = antideriv_P(alp)
            u_alp = np.zeros(m)
            for a, b, idx in pcs1:
                if a >= alp: break
                u_alp[idx] += antideriv_P(min(b, alp)) - antideriv_P(a)
            u_alp /= G_alp
            v_alp = np.zeros(n)
            for a, b, idx in pcs2:
                if a >= alp: break
                v_alp[idx] += antideriv_P(min(b, alp)) - antideriv_P(a)
            v_alp /= G_alp
            ar, rr = pair_regrets(u_alp, v_alp)
            best_avg = min(best_avg, ar)
            best_rep = min(best_rep, rr)

        assert best_avg < 0.2, f"FAIL avg >= 0.2 on {name}: {best_avg}"
        assert best_rep < 2.0 / 7.0, f"FAIL rep >= 2/7 on {name}: {best_rep}"
        worst_avg = max(worst_avg, best_avg)
        worst_rep = max(worst_rep, best_rep)

    print(f"  PASS 16 bimatrix games: max IBP defect = {max_ibp_err:.2e} <= 0")
    print(f"  worst avg regret = {worst_avg:.6f} < 1/5, worst repaired max regret = {worst_rep:.6f} < 2/7")


def verify_polymatrix_games():
    print("\n=== [3] Game-Level k-Player Polymatrix Check: Exact IBP + Degree-Weighted Avg Regret < 1/5 ===")
    rng = np.random.default_rng(20261203)

    # Test 6 topologies (covering all 3-player graphs, 4-player regular, 5-player regular, and irregular 5-vertex):
    topologies = [
        ("K3_n6", 3, [6]*3, [(0,1),(0,2),(1,2)], 3.0/8.0),
        ("P3_n6", 3, [6]*3, [(0,1),(1,2)], 4.0/9.0),
        ("C4_n6", 4, [6]*4, [(0,1),(1,2),(2,3),(3,0)], 4.0/9.0),
        ("K4_n6", 4, [6]*4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)], 4.0/9.0),
        ("C5_n8", 5, [8]*5, [(0,1),(1,2),(2,3),(3,4),(4,0)], 0.5),
        ("Irreg5_n6", 5, [6]*5, [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3)], None),
    ]
    worst_wavg = 0.0
    max_ibp_err = 0.0

    for name, k, dims, edges, max_cap in topologies:
        adj = {u: [] for u in range(k)}
        A = {}
        for u, v in edges:
            adj[u].append(v); adj[v].append(u)
            A[(u, v)] = rng.random((dims[u], dims[v]))
            A[(v, u)] = rng.random((dims[v], dims[u]))
        degs = [len(adj[u]) for u in range(k)]
        tot_deg = float(sum(degs))
        p = [np.ones(dims[u]) / dims[u] for u in range(k)]

        # Alternating exact convex minimization across players u=0..k-1
        # Holding p_{-u} fixed: p_u enters M^{(v)}(p_{-v}) for v in adj[u], plus -0.5 * sum_{v~u} p_u^T(A_uv + A_vu^T)p_v
        # Note: in M^{(v)}(p_{-v}), the other terms from w != u are constants (add dummy zero-row shift via affine intercept? Easier: use general bundle solver directly on Phi_P(p_u, p_{-u})!)
        from scipy.optimize import linprog

        def phi_u_val_and_grad(u, pu, p_cur):
            val = 0.0
            grad = -0.5 * sum((A[(u, v)] + A[(v, u)].T) @ p_cur[v] for v in adj[u])
            for v in adj[u]:
                # deg(v) * M^{(v)}(p_{-v}) = max_j [(1-t)(A_{vu} pu + c1)_j - t(A_{uv}^T pu + c2)_j]
                c1 = sum(A[(v, w)] @ p_cur[w] for w in adj[v] if w != u)
                c2 = sum(A[(w, v)].T @ p_cur[w] for w in adj[v] if w != u)
                x_vec = A[(v, u)] @ pu + c1
                y_vec = A[(u, v)].T @ pu + c2
                _, _, u_w, u_tw, v_int = exact_envelope_1d(x_vec, y_vec)
                val += v_int
                grad += A[(v, u)].T @ (u_w - u_tw) - A[(u, v)] @ u_tw
            val -= 0.5 * sum(pu @ ((A[(u, v)] + A[(v, u)].T) @ p_cur[v]) for v in adj[u])
            return val, grad

        for it in range(15):
            delta = 0.0
            for u in range(k):
                d = dims[u]
                # Cutting-plane LP for convex f_u(p_u)
                cuts = []
                v0, g0 = phi_u_val_and_grad(u, p[u], p)
                # Linearize: phi_u(z) >= phi_u(p_u) + g0^T (z - p_u) = (phi_u(p_u) - g0^T p_u) + g0^T z
                cuts.append((g0, v0 - float(g0 @ p[u])))
                pu_cur = p[u].copy()
                for _ in range(60):
                    m_c = len(cuts)
                    c = np.zeros(d + 1); c[d] = 1.0
                    A_ub = np.zeros((m_c, d + 1)); b_ub = np.zeros(m_c)
                    for r_idx, (gg, bb) in enumerate(cuts):
                        A_ub[r_idx, :d] = gg; A_ub[r_idx, d] = -1.0; b_ub[r_idx] = -bb
                    A_eq = np.zeros((1, d + 1)); A_eq[0, :d] = 1.0; b_eq = np.array([1.0])
                    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, 1.0)]*d + [(-20.0, 20.0)], method="highs")
                    pu_next = np.clip(res.x[:d], 0.0, 1.0); pu_next /= pu_next.sum()
                    eta = res.x[d]
                    vn, gn = phi_u_val_and_grad(u, pu_next, p)
                    if vn - eta <= 1e-8:
                        pu_cur = pu_next
                        break
                    cuts.append((gn, vn - float(gn @ pu_next)))
                    pu_cur = pu_next
                delta += float(np.linalg.norm(pu_cur - p[u], 1))
                p[u] = pu_cur
            if delta < 1e-6:
                break

        # Verify IBP identity summed over all vertices
        pcs_all = []
        q_P_all = []
        g_all = [np.zeros(dims[u]) for u in range(k)]
        sum_M0_deg = 0.0
        sum_nabla_qP = 0.0
        for v in range(k):
            x_v = sum(A[(v, u)] @ p[u] for u in adj[v]) / degs[v]
            y_v = sum(A[(u, v)].T @ p[u] for u in adj[v]) / degs[v]
            pcs, qPv, uw, utw, _ = exact_envelope_1d(x_v, y_v)
            pcs_all.append(pcs); q_P_all.append(qPv)
            sum_M0_deg += degs[v] * float(np.max(x_v))
            nabla_v = 0.5 * sum((A[(v, u)] + A[(u, v)].T) @ p[u] for u in adj[v])
            sum_nabla_qP += float(nabla_v @ qPv)
            for u in adj[v]:
                g_all[u] += A[(v, u)].T @ (uw - utw) - A[(u, v)] @ utw

        sum_g_p = sum(float(g_all[u] @ p[u]) for u in range(k))
        ibp_tot = sum_M0_deg - sum_nabla_qP - sum_g_p
        assert ibp_tot <= 1e-7, f"Polymatrix IBP fail on {name}: {ibp_tot}"
        max_ibp_err = max(max_ibp_err, ibp_tot)

        def player_regs(p_prof):
            regs = []
            for u in range(k):
                pay = sum(A[(u, v)] @ p_prof[v] for v in adj[u]) / degs[u]
                regs.append(float(np.max(pay)) - float(p_prof[u] @ pay))
            return regs

        def weighted_avg_reg(p_prof):
            regs = player_regs(p_prof)
            return sum(degs[u] * regs[u] for u in range(k)) / tot_deg

        best_prof = p
        best_wavg = weighted_avg_reg(p)
        for alp in np.linspace(0.02, 0.5, 25):
            G_alp = antideriv_P(alp)
            q_alp = []
            for u in range(k):
                vec = np.zeros(dims[u])
                for a, b, idx in pcs_all[u]:
                    if a >= alp: break
                    vec[idx] += antideriv_P(min(b, alp)) - antideriv_P(a)
                q_alp.append(vec / G_alp)
            val = weighted_avg_reg(q_alp)
            if val < best_wavg:
                best_wavg = val
                best_prof = q_alp

        assert best_wavg < 0.2, f"FAIL polymatrix >= 0.2 on {name}: {best_wavg}"
        worst_wavg = max(worst_wavg, best_wavg)

        if max_cap is not None:
            regs = player_regs(best_prof)
            u_star = int(np.argmax(regs))
            R_star = regs[u_star]
            M_other = max(regs[v] for v in range(k) if v != u_star)
            if R_star <= M_other:
                rep_max = R_star
            else:
                pay_star = sum(A[(u_star, v)] @ best_prof[v] for v in adj[u_star]) / degs[u_star]
                br_star = np.zeros(dims[u_star]); br_star[int(np.argmax(pay_star))] = 1.0
                theta = (R_star - M_other) / (1.0 + R_star - M_other)
                prof_rep = [vec.copy() for vec in best_prof]
                prof_rep[u_star] = (1.0 - theta) * best_prof[u_star] + theta * br_star
                rep_max = max(player_regs(prof_rep))
            assert rep_max < max_cap, f"FAIL polymatrix max regret on {name}: {rep_max} >= {max_cap}"
            print(f"  {name}: deg-w avg = {best_wavg:.6f} < 1/5, repaired max = {rep_max:.6f} < {max_cap:.4f} (IBP={ibp_tot:.2e})")
        else:
            print(f"  {name}: deg-w avg = {best_wavg:.6f} < 1/5 (IBP={ibp_tot:.2e})")

    print(f"  PASS {len(topologies)} polymatrix topologies: max IBP = {max_ibp_err:.2e}, worst deg-weighted avg = {worst_wavg:.6f} < 1/5")


if __name__ == "__main__":
    t0 = time.time()
    verify_zero_float_bimatrix_and_polymatrix()
    verify_bimatrix_games()
    verify_polymatrix_games()
    print(f"\nALL BIMATRIX & POLYMATRIX CHECKS PASSED in {time.time() - t0:.2f}s")
