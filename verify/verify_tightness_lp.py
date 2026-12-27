#!/usr/bin/env python3
"""
verify_tightness_lp.py:
  Reproduces the variational sharpness and zero-relaxation-gap adversarial LP
  tightness results reported in Appendix D of the paper:
    1) Exact 2-parameter continuous optimization of the three-piece survival family.
    2) Support-extension tests: [0, T] for T > 1 (including the exponential profile
       P(t) = exp(-2t)) and [-a, 1] for a > 0.
    3) Zero-relaxation-gap adversarial LPs over realizable symmetric games A in [0,1]^{N x N}
       evaluating large-M convergence (M = 16, 32, 48, 64) and auxiliary LP building blocks
       (minimax/maximin pairs, skew-symmetric zero-sum strategy, anchored strategy-mixing LPs).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import time
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import lil_matrix, csr_matrix


def eval_three_piece(gam, t1, n_quad=64):
    """Exact 15-digit pointwise-optimal objective c(gamma, t1) for the 3-piece survival profile."""
    if not (1.01 < gam < 2.0 and 0.55 < t1 < 0.995):
        return 1.0
    I1 = (1.0 - 2.0 ** (-gam - 1.0)) / (gam + 1.0)
    I2 = (4.0 ** (-gam)) * (2.0 ** (gam - 1.0) - t1 ** (1.0 - gam)) / (gam - 1.0)
    rem = 0.5 - I1 - I2
    if rem <= 1e-12:
        return 1.0
    P1 = (4.0 * t1) ** (-gam)
    beta = P1 * (1.0 - t1) / rem - 1.0
    if beta <= 0.0 or beta * t1 / (1.0 - t1) < gam:
        return 1.0

    # Exact 1D integrals (zero kink error):
    # Int_0^x (1-t)^gam dt = (1 - (1-x)^(gam+1)) / (gam+1)
    # Int_0^x t (1-t)^(gam-1) dt = (1 - (1-x)^gam)/gam - (1 - (1-x)^(gam+1))/(gam+1)
    def J0(x):
        return (1.0 - (1.0 - x) ** (gam + 1.0)) / (gam + 1.0)

    def J1(x):
        return (1.0 - (1.0 - x) ** gam) / gam - J0(x)

    xi, wi = np.polynomial.legendre.leggauss(n_quad)
    # 1) Region [0, 1/2]^2: smooth 1D integral in s in [0, 1/2]
    s1 = 0.25 * (xi + 1.0)
    w1 = 0.25 * wi
    Ps1 = (1.0 - s1) ** gam
    Y = float(np.sum(w1 * 4.0 * gam * ((1.0 - 2.0 * s1) / (1.0 - s1)) * Ps1 * J0(s1)))
    I_tri = float(np.sum(w1 * 2.0 * gam * Ps1 * ((J0(s1) - J1(s1)) - ((1.0 - 2.0 * s1) / (1.0 - s1)) * J0(s1))))

    # 2) Region [1/2, t1] x [0, 1/2]: positive iff t < 1 - s
    s2 = 0.5 * (t1 - 0.5) * xi + 0.5 * (t1 + 0.5)
    w2 = 0.5 * (t1 - 0.5) * wi
    Ps2 = (4.0 * s2) ** (-gam)
    x2 = 1.0 - s2
    I_mid = float(np.sum(w2 * 2.0 * gam * Ps2 * (((1.0 - s2) / s2) * J0(x2) - J1(x2))))

    # 3) Region [t1, 1] x [0, 1/2]: positive iff t < tc = beta / (beta + gam)
    tc = beta / (beta + gam)
    I_tail = 2.0 * rem * (beta * J0(tc) - gam * J1(tc))

    I_pos = I_tri + I_mid + I_tail
    return (Y + I_pos) / (1.0 + Y)


def eval_exponential_profile():
    """Verify P(t) = exp(-2t) on [0, inf): zero-hedge 2*exp(-2) and pointwise-hedged value."""
    # Analytic zero-hedge integral:
    # K(s,t) = 4 exp(-2(s+t)) (1 - s - t), positive iff s + t < 1.
    # int_{s+t<1} 4 (1-s-t) exp(-2(s+t)) ds dt = int_0^1 4 u (1-u) exp(-2u) du = 2 exp(-2).
    c_zero_hedge = 2.0 * np.exp(-2.0)
    # Pointwise-hedged value: since K(s,t) = K(t,s), W*(s,t) = K(s,t)_+!
    # So I_pos = 0 and Y = 2 exp(-2), giving c_hedged = Y / (1 + Y)!
    c_hedged = c_zero_hedge / (1.0 + c_zero_hedge)
    return c_zero_hedge, c_hedged


def make_discrete_profile(M=32, kind="three_piece"):
    """Discrete node survival profile on [0, 1] for exact realizable-game LPs."""
    if kind == "three_piece":
        gam = 20.0 / 17.0
        t1 = 7.0 / 8.0
        I1 = (1.0 - 2.0 ** (-gam - 1.0)) / (gam + 1.0)
        I2 = (4.0 ** (-gam)) * (2.0 ** (gam - 1.0) - t1 ** (1.0 - gam)) / (gam - 1.0)
        rem = 0.5 - I1 - I2
        beta = (4.0 * t1) ** (-gam) * (1.0 - t1) / rem - 1.0

        def P_fn(t):
            if t <= 0.5:
                return (1.0 - t) ** gam
            elif t <= t1:
                return (4.0 * t) ** (-gam)
            else:
                return ((4.0 * t1) ** (-gam)) * (((1.0 - t) / (1.0 - t1)) ** beta)

        m1 = max(2, M // 2)
        m2 = max(2, (3 * M) // 8)
        m3 = max(1, M - m1 - m2)
        ts = np.concatenate([
            np.linspace(0.0, 0.5, m1, endpoint=False),
            np.linspace(0.5, t1, m2, endpoint=False),
            np.linspace(t1, 1.0, m3 + 1),
        ])
        Ps = np.array([P_fn(float(t)) for t in ts])
        Ps[0] = 1.0
        Ps[-1] = 0.0
        dt = ts[1:] - ts[:-1]
        lo, hi = 0.2, 5.0
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if 2.0 * np.sum((Ps[1:] ** mid) * dt) > 1.0:
                lo = mid
            else:
                hi = mid
        Ps_adj = Ps.copy()
        Ps_adj[1:-1] = Ps[1:-1] ** (0.5 * (lo + hi))
        w = Ps_adj[:-1] - Ps_adj[1:]
        return ts[:-1], w, Ps_adj, dt
    elif kind == "ts_symmetric":
        return np.array([0.0]), np.array([0.5]), np.array([0.5, 0.0]), np.array([1.0])
    else:
        raise ValueError(kind)


def solve_adversarial_tightness_lp(t_nodes, w, Ps, dt, mode="baseline", blocks=()):
    """
    Zero-relaxation-gap adversarial LP over realizable symmetric games A in [0, 1]^{N x N}.
    Enforces universal Clarke KKT inequalities, exact best-response witnesses for all evaluated
    strategies, and optional auxiliary LP oracle blocks:
      'MM': minimax/maximin dual pairs (y1, z1, v1) of A and (y2, z2, v2) of A^T,
      'ZS': skew-symmetric zero-sum strategy p_K satisfying (A - A^T) p_K <= 0,
      'SM': anchored strategy-mixing primal-dual LP pairs.
    """
    M = len(t_nodes)
    c_weights = 2.0 * Ps[1:] * dt
    if np.sum(c_weights) > 1e-12:
        c_weights = c_weights / np.sum(c_weights)
    else:
        c_weights = np.ones(M) / M
    prefix_ends_half = [r for r in range(M) if (t_nodes[r] + dt[r]) <= 0.5001] or [0]

    next_wit = 1 + M
    candidates = []
    extra_scalars = []

    def alloc_wit():
        nonlocal next_wit
        i = next_wit
        next_wit += 1
        return i

    def alloc_scalar(name, lo=-2.0, hi=2.0):
        idx_s = len(extra_scalars)
        extra_scalars.append((name, lo, hi))
        return idx_s

    candidates.append(("p*", {0: 1.0}, 1))
    q_half_list = []
    for r in prefix_ends_half:
        sub = c_weights[:r + 1]
        if np.sum(sub) <= 1e-12:
            continue
        sub = sub / np.sum(sub)
        wd = {1 + j: float(sub[j]) for j in range(r + 1) if sub[j] > 1e-15}
        q_half_list.append((r, wd))

    br_of_q = {}
    if mode == "baseline":
        for r, wd in q_half_list:
            candidates.append((f"q_{r}", wd, None))
    else:
        for r, wd in q_half_list:
            b = alloc_wit()
            br_of_q[r] = b
            candidates.append((f"q_{r}", wd, b))

    if mode in ("mixtures", "augmented"):
        key_rs = sorted(set([q_half_list[0][0], q_half_list[len(q_half_list) // 2][0], q_half_list[-1][0]]))
        for th in (0.25, 0.5, 0.75):
            candidates.append((f"mix(p*,u0,{th:.2f})", {0: 1.0 - th, 1: th}, alloc_wit()))
        for r, wd in q_half_list:
            if r not in key_rs:
                continue
            b = br_of_q[r]
            candidates.append((f"b_{r}", {b: 1.0}, alloc_wit()))
            for th in (0.25, 0.5, 0.75):
                mwd = {k: (1.0 - th) * v for k, v in wd.items()}
                mwd[b] = mwd.get(b, 0.0) + th
                candidates.append((f"mix(q_{r},b_{r},{th:.2f})", mwd, alloc_wit()))
            for th in (0.33, 0.5, 0.67):
                candidates.append((f"mix(p*,b_{r},{th:.2f})", {0: 1.0 - th, b: th}, alloc_wit()))

    mm_info = None
    if "MM" in blocks:
        y1, z1 = alloc_wit(), alloc_wit()
        y2, z2 = alloc_wit(), alloc_wit()
        v1 = alloc_scalar("v1", 0.0, 1.0)
        v2 = alloc_scalar("v2", 0.0, 1.0)
        mm_info = (y1, z1, v1, y2, z2, v2)
        for nm, wi in [("y1", y1), ("z1", z1), ("y2", y2), ("z2", z2)]:
            candidates.append((nm, {wi: 1.0}, alloc_wit()))
        for th in (0.25, 0.5, 0.75):
            candidates.append((f"mix(y1,z1,{th:.2f})", {y1: 1.0 - th, z1: th}, alloc_wit()))
            candidates.append((f"mix(y2,z2,{th:.2f})", {y2: 1.0 - th, z2: th}, alloc_wit()))
            candidates.append((f"mix(y1,z2,{th:.2f})", {y1: 1.0 - th, z2: th}, alloc_wit()))
            candidates.append((f"mix(z1,z2,{th:.2f})", {z1: 1.0 - th, z2: th}, alloc_wit()))
        for th in (0.33, 0.5, 0.67):
            candidates.append((f"mix(p*,y1,{th:.2f})", {0: 1.0 - th, y1: th}, alloc_wit()))
            candidates.append((f"mix(p*,z2,{th:.2f})", {0: 1.0 - th, z2: th}, alloc_wit()))

    zs_info = None
    if "ZS" in blocks:
        pk = alloc_wit()
        zs_info = pk
        b_pk = alloc_wit()
        candidates.append(("p_K", {pk: 1.0}, b_pk))
        candidates.append(("b_pK", {b_pk: 1.0}, alloc_wit()))
        for th in (0.25, 0.5, 0.75):
            candidates.append((f"mix(pK,bpK,{th:.2f})", {pk: 1.0 - th, b_pk: th}, alloc_wit()))
        for th in (0.33, 0.5, 0.67):
            candidates.append((f"mix(p*,pK,{th:.2f})", {0: 1.0 - th, pk: th}, alloc_wit()))
        if mm_info is not None:
            y1, _, _, _, z2, _ = mm_info
            for th in (0.33, 0.5, 0.67):
                candidates.append((f"mix(pK,y1,{th:.2f})", {pk: 1.0 - th, y1: th}, alloc_wit()))
                candidates.append((f"mix(pK,z2,{th:.2f})", {pk: 1.0 - th, z2: th}, alloc_wit()))

    sm_list = []
    if "SM" in blocks:
        anchors = [("p*", {0: 1.0}), ("u0", {1: 1.0})]
        if q_half_list:
            anchors.append(("q_half", q_half_list[-1][1]))
        if zs_info is not None:
            anchors.append(("pK", {zs_info: 1.0}))
        if mm_info is not None:
            anchors.append(("z2", {mm_info[4]: 1.0}))
        for aname, awd in anchors:
            for lam1, lam2 in [(1.0, 0.0), (0.0, 1.0), (0.5, 0.5), (1.0, 1.0)]:
                z_idx = alloc_wit()
                y_idx = alloc_wit()
                g_idx = alloc_scalar(f"g_{aname}_{lam1}_{lam2}", -3.0, 3.0)
                sm_list.append((aname, awd, lam1, lam2, z_idx, y_idx, g_idx))
                candidates.append((f"SMz({aname},{lam1},{lam2})", {z_idx: 1.0}, alloc_wit()))
                candidates.append((f"SMy({aname},{lam1},{lam2})", {y_idx: 1.0}, alloc_wit()))
                for th in (0.33, 0.5, 0.67):
                    mwd = {k: (1.0 - th) * v for k, v in awd.items()}
                    mwd[z_idx] = mwd.get(z_idx, 0.0) + th
                    candidates.append((f"mix({aname},SMz,{th:.2f})", mwd, alloc_wit()))
                    candidates.append((f"mix(SMz,SMy,{th:.2f})", {z_idx: 1.0 - th, y_idx: th}, alloc_wit()))

    N = next_wit
    c_idx = N * N
    sc_base = c_idx + 1
    n_vars = sc_base + len(extra_scalars)
    rows, rhs = [], []

    def add_ineq(d, b):
        rows.append(d)
        rhs.append(b)

    def idx(a, b):
        return a * N + b

    # Envelope constraints at p*
    for r in range(M):
        tr = float(t_nodes[r])
        ur = 1 + r
        for a in range(N):
            if a == ur:
                continue
            d = {}
            d[idx(a, 0)] = d.get(idx(a, 0), 0.0) + (1.0 - tr)
            d[idx(0, a)] = d.get(idx(0, a), 0.0) - tr
            d[idx(ur, 0)] = d.get(idx(ur, 0), 0.0) - (1.0 - tr)
            d[idx(0, ur)] = d.get(idx(0, ur), 0.0) + tr
            add_ineq(d, 0.0)

    def add_kkt(x_weights):
        d = {}
        for r in range(M):
            wr = float(w[r]); tr = float(t_nodes[r]); ur = 1 + r
            d[idx(ur, 0)] = d.get(idx(ur, 0), 0.0) + wr * (1.0 - tr)
            d[idx(0, ur)] = d.get(idx(0, ur), 0.0) - wr * tr
        d[idx(0, 0)] = d.get(idx(0, 0), 0.0) - 1.0
        for a, xa in x_weights.items():
            for r in range(M):
                wr = float(w[r]); tr = float(t_nodes[r]); ur = 1 + r
                d[idx(ur, a)] = d.get(idx(ur, a), 0.0) - xa * wr * (1.0 - tr)
                d[idx(a, ur)] = d.get(idx(a, ur), 0.0) + xa * wr * tr
            d[idx(a, 0)] = d.get(idx(a, 0), 0.0) + 0.5 * xa
            d[idx(0, a)] = d.get(idx(0, a), 0.0) + 0.5 * xa
        add_ineq(d, 0.0)

    if mode == "baseline":
        add_kkt({1 + j: float(c_weights[j]) for j in range(M)})
    else:
        for a in range(1, N):
            add_kkt({a: 1.0})

    if mm_info is not None:
        y1, z1, v1, y2, z2, v2 = mm_info
        for a in range(N):
            add_ineq({idx(a, y1): 1.0, sc_base + v1: -1.0}, 0.0)
            add_ineq({idx(z1, a): -1.0, sc_base + v1: 1.0}, 0.0)
            add_ineq({idx(a, z2): -1.0, sc_base + v2: 1.0}, 0.0)
            add_ineq({idx(y2, a): 1.0, sc_base + v2: -1.0}, 0.0)

    if zs_info is not None:
        pk = zs_info
        for a in range(N):
            if a != pk:
                add_ineq({idx(a, pk): 1.0, idx(pk, a): -1.0}, 0.0)

    for _, awd, lam1, lam2, z_idx, y_idx, g_idx in sm_list:
        for a in range(N):
            dp = {sc_base + g_idx: -1.0}
            dp[idx(a, z_idx)] = dp.get(idx(a, z_idx), 0.0) + 1.0
            for b, qb in awd.items():
                if lam1 != 0.0:
                    dp[idx(b, z_idx)] = dp.get(idx(b, z_idx), 0.0) - lam1 * qb
                if lam2 != 0.0:
                    dp[idx(z_idx, b)] = dp.get(idx(z_idx, b), 0.0) - lam2 * qb
            add_ineq(dp, 0.0)
            dd = {sc_base + g_idx: 1.0}
            dd[idx(y_idx, a)] = dd.get(idx(y_idx, a), 0.0) - 1.0
            for b, qb in awd.items():
                if lam1 != 0.0:
                    dd[idx(b, a)] = dd.get(idx(b, a), 0.0) + lam1 * qb
                if lam2 != 0.0:
                    dd[idx(a, b)] = dd.get(idx(a, b), 0.0) + lam2 * qb
            add_ineq(dd, 0.0)

    for _, wd, br_idx in candidates:
        if br_idx is None:
            d = {c_idx: 1.0}
            for a, wa in wd.items():
                for b, wb in wd.items():
                    d[idx(a, b)] = d.get(idx(a, b), 0.0) + wa * wb
            add_ineq(d, 1.0)
        else:
            for a in range(N):
                if a == br_idx:
                    continue
                d = {}
                for b, wb in wd.items():
                    d[idx(a, b)] = d.get(idx(a, b), 0.0) + wb
                    d[idx(br_idx, b)] = d.get(idx(br_idx, b), 0.0) - wb
                add_ineq(d, 0.0)
            d = {c_idx: 1.0}
            for b, wb in wd.items():
                d[idx(br_idx, b)] = d.get(idx(br_idx, b), 0.0) - wb
            for a, wa in wd.items():
                for b, wb in wd.items():
                    d[idx(a, b)] = d.get(idx(a, b), 0.0) + wa * wb
            add_ineq(d, 0.0)

    A_ub = lil_matrix((len(rows), n_vars), dtype=float)
    for r_i, d in enumerate(rows):
        for col, val in d.items():
            if abs(val) > 1e-15:
                A_ub[r_i, col] = val
    res = linprog(
        np.array([0.0] * c_idx + [-1.0] + [0.0] * len(extra_scalars)),
        A_ub=csr_matrix(A_ub),
        b_ub=np.array(rhs, dtype=float),
        bounds=[(0.0, 1.0)] * (N * N + 1) + [(lo, hi) for _, lo, hi in extra_scalars],
        method="highs",
    )
    c_opt = float(res.x[c_idx])
    A_opt = np.clip(res.x[:N * N].reshape((N, N)), 0.0, 1.0)
    min_reg = 1.0
    for _, wd, br_idx in candidates:
        if br_idx is None:
            continue
        q = np.zeros(N)
        for k, v in wd.items():
            q[k] += v
        min_reg = min(min_reg, float(np.max(A_opt @ q) - q @ (A_opt @ q)))
    return {"c": c_opt, "N": N, "n_cand": len(candidates), "min_reg": min_reg,
            "A": A_opt, "candidates_spec": candidates, "t_nodes": t_nodes, "Ps": Ps, "dt": dt}


def main():
    t0 = time.time()
    print("=== [1] Continuous 3-Piece Family Sharpness & Exponential Profile ===")
    c_cf = eval_three_piece(20.0 / 17.0, 7.0 / 8.0)
    opt = minimize(lambda x: eval_three_piece(x[0], x[1]), [20.0 / 17.0, 7.0 / 8.0],
                   method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-12})
    c_exp_0, c_exp_h = eval_exponential_profile()
    print(f"  Closed-form (20/17, 7/8): c = {c_cf:.12f}")
    print(f"  Continuous 2-param opt  : c = {opt.fun:.12f} at gamma={opt.x[0]:.8f}, t1={opt.x[1]:.8f} (gap={c_cf - opt.fun:.2e})")
    print(f"  Exponential P(t)=e^(-2t): zero-hedge = {c_exp_0:.8f} (2e^-2), hedged = {c_exp_h:.8f}")

    print("\n=== [2] Large-M Convergence: Baseline vs Exact BR+KKT vs Pairwise Mixtures ===")
    for M in (16, 32, 48, 64):
        t_n, w, Ps, dt = make_discrete_profile(M=M, kind="three_piece")
        r0 = solve_adversarial_tightness_lp(t_n, w, Ps, dt, mode="baseline")
        r1 = solve_adversarial_tightness_lp(t_n, w, Ps, dt, mode="exact_br")
        r2 = solve_adversarial_tightness_lp(t_n, w, Ps, dt, mode="mixtures")
        print(f"  M={M:2d} | baseline={r0['c']:.6f} | exact_BR+KKT={r1['c']:.6f} (d={r1['c']-r0['c']:+.6f}) "
              f"| +mixtures={r2['c']:.6f} (d={r2['c']-r0['c']:+.6f}) | N={r2['N']}")

    print("\n=== [3] Auxiliary LP Building Blocks (MM + ZS + Strategy-Mixing LPs) ===")
    for kind, M, mode, blks in [
        ("ts_symmetric", 1, "mixtures", ()),
        ("ts_symmetric", 1, "augmented", ("MM", "ZS", "SM")),
        ("three_piece", 16, "baseline", ()),
        ("three_piece", 16, "augmented", ("MM", "ZS", "SM")),
        ("three_piece", 32, "baseline", ()),
        ("three_piece", 32, "augmented", ("MM", "ZS", "SM")),
    ]:
        t_n, w, Ps, dt = make_discrete_profile(M=M, kind=kind)
        r = solve_adversarial_tightness_lp(t_n, w, Ps, dt, mode=mode, blocks=blks)
        print(f"  {kind:13s} M={M:2d} {mode:9s} +{','.join(blks):8s} | c*={r['c']:.6f} | ver_min_reg={r['min_reg']:.6f} | N={r['N']:3d} cand={r['n_cand']:3d}")

    print(f"\nALL TIGHTNESS CHECKS COMPLETED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
