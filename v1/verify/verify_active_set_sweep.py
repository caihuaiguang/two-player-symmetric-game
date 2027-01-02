#!/usr/bin/env python3
"""100% ZERO-FLOAT exact rational verifier for the parametric active-set sweep,
exact polynomial integration against the 3-piece polynomial profile, bit-length
non-compounding, and end-to-end smoothed Frank-Wolfe execution (Section 4 & Appendix B).

Verifies in exact `fractions.Fraction` arithmetic (Python stdlib ONLY):
  1. Simplex projection at t=0 and right-derivative root solver h(sigma)=0 under
     adversarial degeneracies (simultaneous leaves & entries, boundary bounces,
     tied slopes -beta_i = -beta_j, tied intercepts, zero/all-ones/rank-1/skew games).
  2. Strict slope monotonicity sigma*(tau_{r+1}) > sigma*(tau_r), 3-state
     potential decrease Psi(r) <= Psi(r-1) - 1, and piece bound R <= 2n - 1.
  3. Exact KKT optimality (residual == 0) at every breakpoint, midpoint, and
     interior test point of every piece.
  4. Exact algebraic IBP identity:
       f_P^(eta)(p) + <S p, q_P^(eta)(p)> == M_0^(eta)(p)  (residual == 0),
     Euler inequality <nabla f_P^(eta)(p), p> >= f_P^(eta)(p), and atom nonpositivity.
  5. Exact discrete prefix bilinear kernel inequality:
       <g_int(p), q_P^(eta)> - sum_{k=1}^{K-1} y_k q_k^T A q_k <= I_ub + E_K
     using exact polynomial integration on the merged partition (NO Simpson).
  6. Non-compounding bit-length bound: every breakpoint denominator divides or
     is bounded by 2 * n * eta * D_p * D_A (independent of sweep depth r).
  7. End-to-end grid-rounded smoothed Frank-Wolfe execution achieving Reg < 1/5
     on nontrivial symmetric games.
"""

from fractions import Fraction
from math import gcd, lcm
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_poly_profile_cert import (
    GAMMA_0, L1, L2, L3, T1, C1, C2, C3, C_POLY_STRICT_UB,
    poly_add, poly_scale, poly_mul, poly_deriv, poly_int_0_to_u,
    poly_eval, poly_int, eval_P, eval_w, piece_polys_global,
    verify_poly_certificate,
)


# ============================================================================
# Exact rational linear algebra & simplex projection
# ============================================================================

def matvec(A, v):
    n = len(A)
    return [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]


def matTvec(A, v):
    n = len(A)
    return [sum(A[j][i] * v[j] for j in range(n)) for i in range(n)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def regret_exact(A, p):
    Ap = matvec(A, p)
    return max(Ap) - dot(p, Ap)


def project_simplex_exact(v):
    """Exact Euclidean projection onto Delta_n: argmin_{u in Delta_n} ||u - v||^2 / 2.
    Returns (u, tau) satisfying exact KKT: u_i = max(0, v_i - tau), sum u_i = 1.
    """
    n = len(v)
    order = sorted(range(n), key=lambda i: v[i], reverse=True)
    pref = Fraction(0)
    tau = None
    for k in range(1, n + 1):
        pref += v[order[k - 1]]
        cand = (pref - Fraction(1)) / Fraction(k)
        if k == n or v[order[k]] <= cand:
            tau = cand
            break
    assert tau is not None
    u = [max(Fraction(0), vi - tau) for vi in v]
    assert sum(u) == Fraction(1)
    for i in range(n):
        assert u[i] >= 0
        if u[i] > 0:
            assert v[i] - tau == u[i]
        else:
            assert v[i] - tau <= 0
    return u, tau


# ============================================================================
# Exact rational active-set parametric sweep (Appendix B.1)
# ============================================================================

def solve_right_derivative(S_pos, T_tie, beta):
    """Solve h(sigma) = sum_{i in S_pos} (-beta_i - sigma)
                      + sum_{j in T_tie} max(0, -beta_j - sigma) = 0
    in exact `Fraction` arithmetic, handling arbitrary slope ties -beta_i = -beta_j.
    Returns (sigma_star, S_new) where S_new = S_pos union {j in T_tie : -beta_j > sigma_star}.
    """
    assert len(S_pos) >= 1, "Strictly positive active set must be nonempty"
    T_sorted = sorted(T_tie, key=lambda j: -beta[j], reverse=True)
    m = len(T_sorted)
    sum_neg_beta = sum(-beta[i] for i in S_pos)
    cnt = len(S_pos)
    sigma_star = None
    for k in range(m + 1):
        cand = sum_neg_beta / Fraction(cnt)
        left_ok = (k == 0) or (-beta[T_sorted[k - 1]] >= cand)
        right_ok = (k == m) or (-beta[T_sorted[k]] <= cand)
        if left_ok and right_ok:
            sigma_star = cand
            break
        if k < m:
            sum_neg_beta += -beta[T_sorted[k]]
            cnt += 1
    assert sigma_star is not None, "Unique root of strictly decreasing h not found"
    h_val = sum(-beta[i] - sigma_star for i in S_pos) + sum(
        max(Fraction(0), -beta[j] - sigma_star) for j in T_tie
    )
    assert h_val == Fraction(0), f"h(sigma_star) != 0: {h_val}"
    S_new = sorted(set(S_pos) | {j for j in T_tie if -beta[j] > sigma_star})
    assert sigma_star == sum(-beta[i] for i in S_new) / Fraction(len(S_new))
    return sigma_star, S_new


def state_potential(n, S_active, sigma, beta):
    """3-state potential Psi in {1, ..., 2n - 1} proving R <= 2n - 1 under all degeneracies."""
    S_set = set(S_active)
    total = 0
    for i in range(n):
        if i in S_set:
            total += 1
        elif -beta[i] > sigma:
            total += 2
        else:
            total += 0
    return total


def active_set_sweep(A, p, eta):
    """Compute exact piecewise-affine trajectory u_eta(t; p) = Proj_{Delta_n}(eta R_t p)
    on t in [0, 1], where R_t = (1-t) A - t A^T = A - 2 t S and S = (A + A^T)/2.
    Thus a_i(t) = eta (R_t p)_i = alpha_i - beta_i * t with:
      alpha_i = eta * (A p)_i,
      beta_i  = 2 * eta * (S p)_i = eta * ((A + A^T) p)_i.
    """
    n = len(A)
    Ap = matvec(A, p)
    ATp = matTvec(A, p)
    alpha = [eta * Ap[i] for i in range(n)]
    beta = [eta * (Ap[i] + ATp[i]) for i in range(n)]

    u_cur, tau_cur = project_simplex_exact(alpha)
    t_cur = Fraction(0)
    pieces = []
    prev_sigma = None
    prev_psi = None

    while t_cur < Fraction(1):
        S_pos = [i for i in range(n) if u_cur[i] > 0]
        T_tie = [
            i for i in range(n)
            if u_cur[i] == 0 and (alpha[i] - t_cur * beta[i] == tau_cur)
        ]
        sigma, S_active = solve_right_derivative(S_pos, T_tie, beta)

        psi = state_potential(n, S_active, sigma, beta)
        if prev_sigma is not None:
            assert sigma > prev_sigma, f"Slope failed to strictly increase: {sigma} <= {prev_sigma}"
            assert psi <= prev_psi - 1, f"3-state potential failed to decrease: {psi} vs {prev_psi}"
        prev_sigma = sigma
        prev_psi = psi

        S_set = set(S_active)
        du = [(-beta[i] - sigma) if i in S_set else Fraction(0) for i in range(n)]
        assert sum(du) == Fraction(0)

        t_next = Fraction(1)
        # Leaving events: i in S_active with du[i] < 0
        for i in S_active:
            if du[i] < 0:
                t_leave = t_cur - u_cur[i] / du[i]
                assert t_leave > t_cur
                if t_leave < t_next:
                    t_next = t_leave
        # Entering events: j not in S_active with -beta[j] > sigma
        for j in range(n):
            if j not in S_set and -beta[j] > sigma:
                gap = tau_cur - (alpha[j] - t_cur * beta[j])
                assert gap > 0, f"Inactive coordinate {j} not strictly below tau at t={t_cur}"
                t_enter = t_cur + gap / (-beta[j] - sigma)
                assert t_enter > t_cur
                if t_enter < t_next:
                    t_next = t_enter

        dt = t_next - t_cur
        u_next = [u_cur[i] + dt * du[i] for i in range(n)]
        tau_next = tau_cur + dt * sigma

        # Verify closed-form non-compounding formula for tau(t_next) and breakpoint t_next!
        k_act = len(S_active)
        tau_closed = (sum(alpha[i] - t_next * beta[i] for i in S_active) - Fraction(1)) / Fraction(k_act)
        assert tau_next == tau_closed, "Closed-form tau identity failed"

        assert sum(u_next) == Fraction(1)
        for i in range(n):
            assert u_next[i] >= 0

        pieces.append({
            "t0": t_cur,
            "t1": t_next,
            "u0": u_cur,
            "u1": u_next,
            "du": du,
            "tau0": tau_cur,
            "tau1": tau_next,
            "sigma": sigma,
            "S_active": S_active,
            "psi": psi,
        })

        t_cur = t_next
        u_cur = u_next
        tau_cur = tau_next

    assert len(pieces) <= 2 * n - 1, f"Piece count {len(pieces)} > 2n - 1 = {2*n - 1}"
    return pieces, alpha, beta


def verify_trajectory_kkt(pieces, alpha, beta):
    """Verify exact KKT optimality (residual == 0) across every piece."""
    n = len(alpha)
    for pc in pieces:
        t0, t1 = pc["t0"], pc["t1"]
        for frac in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(1)):
            t = t0 + frac * (t1 - t0)
            u = [pc["u0"][i] + (t - t0) * pc["du"][i] for i in range(n)]
            tau = pc["tau0"] + (t - t0) * pc["sigma"]
            a_t = [alpha[i] - t * beta[i] for i in range(n)]
            assert sum(u) == Fraction(1)
            for i in range(n):
                assert u[i] >= 0
                if u[i] > 0:
                    assert a_t[i] - tau == u[i], f"KKT active residual nonzero at t={t}"
                else:
                    assert a_t[i] - tau <= 0, f"KKT inactive violation at t={t}"


def verify_bitlength_bound(A, p, eta, pieces):
    """Verify the closed-form non-compounding denominator bound on every breakpoint tau_r:
    Write alpha_i = eta (A p)_i, beta_i = eta ((A + A^T) p)_i with common denominator D_ab.
    Every interior breakpoint t_next solves:
      |S| (alpha_i - t beta_i) - sum_{j in S} (alpha_j - t beta_j) + 1 = 0
      => t_next = (|S| alpha_i - sum_{j in S} alpha_j + 1) / (|S| beta_i - sum_{j in S} beta_j).
    Multiplying numerator & denominator by D_ab gives integer denominator:
      | D_ab * (|S| beta_i - sum_{j in S} beta_j) | <= 4 * n^2 * eta * D_ab  (since |beta_j| <= 2 eta).
    In fact, since beta_j in [0, 2 eta], | |S| beta_i - sum_{j in S} beta_j | <= 2 * |S| * eta <= 2 * n * eta,
    so t_next.denominator <= 2 * n * eta * D_ab (INDEPENDENT OF SWEEP DEPTH r!).
    """
    n = len(A)
    D_A = 1
    for row in A:
        for val in row:
            D_A = lcm(D_A, val.denominator)
    D_p = 1
    for val in p:
        D_p = lcm(D_p, val.denominator)
    D_ab = D_A * D_p * eta.denominator
    # Since alpha_i, beta_i have denominator dividing D_ab, |S| beta_i - sum beta_j has numerator <= 2 n eta_num * D_A * D_p
    max_denom_bound = 2 * n * eta.numerator * D_A * D_p
    max_observed = 1
    for pc in pieces:
        for t in (pc["t0"], pc["t1"]):
            if Fraction(0) < t < Fraction(1):
                assert t.denominator <= max_denom_bound, (
                    f"Breakpoint denominator {t.denominator} exceeded bound {max_denom_bound}"
                )
                max_observed = max(max_observed, t.denominator)
    return max_observed, max_denom_bound


# ============================================================================
# Exact polynomial integration against 3-piece profile (ZERO Simpson error)
# ============================================================================

PIECE_POLYS = [piece_polys_global(idx) for idx in range(3)]
P1_VAL = eval_P(Fraction(1))


def merge_knots(pieces, extra_knots=()):
    knots = {Fraction(0), L1, T1, Fraction(1)}
    for pc in pieces:
        knots.add(pc["t0"])
        knots.add(pc["t1"])
    for k in extra_knots:
        knots.add(k)
    return sorted(knots)


def piece_index_for_interval(a, b):
    mid = (a + b) / 2
    if mid < L1:
        return 0
    if mid < T1:
        return 1
    return 2


def eval_u_on_subinterval(pieces, a, b):
    mid = (a + b) / 2
    for pc in pieces:
        if pc["t0"] <= mid <= pc["t1"]:
            u_a = [pc["u0"][i] + (a - pc["t0"]) * pc["du"][i] for i in range(len(pc["u0"]))]
            return u_a, pc["du"]
    raise RuntimeError(f"Subinterval [{a}, {b}] not covered")


def evaluate_oracle_exact(A, p, eta, pieces=None):
    """Evaluate exact rational Phi_P^(eta)(p), nabla Phi_P^(eta)(p), q_P^(eta)(p),
    f_P^(eta)(p), g_int(p), g_atom(p), and verify exact IBP & Euler inequalities.
    """
    n = len(A)
    if pieces is None:
        pieces, _, _ = active_set_sweep(A, p, eta)

    Ap = matvec(A, p)
    ATp = matTvec(A, p)
    Sp = [(Ap[i] + ATp[i]) / Fraction(2) for i in range(n)]

    knots = merge_knots(pieces)
    q_P = [Fraction(0)] * n
    int_w_M = Fraction(0)
    int_w1mt_u = [Fraction(0)] * n  # int_0^1 w(t)(1-t) u(t) dt
    int_wt_u = [Fraction(0)] * n    # int_0^1 w(t) t u(t) dt

    one_minus_t = [Fraction(1), Fraction(-1)]
    t_poly = [Fraction(0), Fraction(1)]

    for idx in range(len(knots) - 1):
        a, b = knots[idx], knots[idx + 1]
        pidx = piece_index_for_interval(a, b)
        P_poly, w_poly = PIECE_POLYS[pidx]
        u_a, du = eval_u_on_subinterval(pieces, a, b)
        u_polys = [[u_a[i] - a * du[i], du[i]] for i in range(n)]

        w_1mt = poly_mul(w_poly, one_minus_t)
        w_t = poly_mul(w_poly, t_poly)

        M_poly = [Fraction(0)]
        for i in range(n):
            q_P[i] += Fraction(2) * poly_int(poly_mul(P_poly, u_polys[i]), a, b)
            int_w1mt_u[i] += poly_int(poly_mul(w_1mt, u_polys[i]), a, b)
            int_wt_u[i] += poly_int(poly_mul(w_t, u_polys[i]), a, b)

            # (R_t p)_i = Ap_i - 2 Sp_i * t
            Rtp_i = [Ap[i], -Fraction(2) * Sp[i]]
            term1 = poly_mul(u_polys[i], Rtp_i)
            term2 = poly_scale(-Fraction(1) / (2 * eta), poly_mul(u_polys[i], u_polys[i]))
            M_poly = poly_add(M_poly, poly_add(term1, term2))

        int_w_M += poly_int(poly_mul(w_poly, M_poly), a, b)

    u0 = pieces[0]["u0"]
    u1 = pieces[-1]["u1"]
    M0 = dot(u0, Ap) - dot(u0, u0) / (2 * eta)
    M1 = dot(u1, [-x for x in ATp]) - dot(u1, u1) / (2 * eta)
    f_P = int_w_M + P1_VAL * M1
    Phi = f_P - Fraction(1, 2) * dot(p, Sp)

    # g_int = A^T int_0^1 w(t)(1-t) u(t) dt - A int_0^1 w(t) t u(t) dt
    AT_part = matTvec(A, int_w1mt_u)
    A_part = matvec(A, int_wt_u)
    g_int = [AT_part[i] - A_part[i] for i in range(n)]

    # g_atom = -P(1) A u(1)
    Au1 = matvec(A, u1)
    g_atom = [-P1_VAL * Au1[i] for i in range(n)]
    grad_f = [g_int[i] + g_atom[i] for i in range(n)]
    grad_Phi = [grad_f[i] - Sp[i] for i in range(n)]

    # Verify exact IBP identity: f_P + <S p, q_P> == M_0 (residual == 0)
    ibp_residual = f_P + dot(Sp, q_P) - M0
    assert ibp_residual == Fraction(0), f"IBP residual nonzero: {ibp_residual}"

    # Verify Euler inequality: <grad_f, p> >= f_P
    assert dot(grad_f, p) >= f_P, "Euler inequality violated"

    # Verify atom nonpositivity: <g_atom, q_P> <= 0
    assert dot(g_atom, q_P) <= 0, "Atom nonpositivity violated"

    # Verify q_P in Delta_n
    assert sum(q_P) == Fraction(1)
    assert all(x >= 0 for x in q_P)

    fw_gap = dot(grad_Phi, p) - min(grad_Phi)
    assert fw_gap >= 0

    return {
        "Phi": Phi,
        "f_P": f_P,
        "M0": M0,
        "M1": M1,
        "q_P": q_P,
        "g_int": g_int,
        "g_atom": g_atom,
        "grad_f": grad_f,
        "grad_Phi": grad_Phi,
        "fw_gap": fw_gap,
        "ibp_residual": ibp_residual,
        "pieces": pieces,
    }


def evaluate_prefix_strategies_exact(A, pieces, K):
    """Compute exact uniform-prefix strategies q_1, ..., q_{K-1} on alpha_k = k/(2K)
    and exact rational weights y_k = 2 Z1(alpha_k)^2 (g(alpha_k) - g(alpha_{k+1})).
    Returns (qs, ys, Y_disc, Y_upper, E_K).
    """
    n = len(A)
    P1_poly, w1_poly = PIECE_POLYS[0]
    Z1_poly = poly_int_0_to_u(P1_poly)
    alphas = [Fraction(k, 2 * K) for k in range(K + 1)]

    def g_eval(a):
        return GAMMA_0 - (a * poly_eval(w1_poly, a)) / poly_eval(P1_poly, a)

    gs = [g_eval(a) for a in alphas]
    Zs = [poly_eval(Z1_poly, a) for a in alphas]
    ys = [Fraction(2) * Zs[k] * Zs[k] * (gs[k] - gs[k + 1]) for k in range(1, K)]
    Y_disc = sum(ys, Fraction(0))
    Y_upper = sum(
        (Fraction(2) * (Zs[k] * Zs[k] - Zs[k - 1] * Zs[k - 1]) * gs[k - 1] for k in range(1, K + 1)),
        Fraction(0),
    )
    E_K = Y_upper - Y_disc

    # Accumulate exact integrals int_{alpha_{k-1}}^{alpha_k} P1(t) u(t) dt sequentially
    knots = merge_knots(pieces, extra_knots=alphas)
    pref_vec = [Fraction(0)] * n
    qs = []
    knot_idx = 0
    for k in range(1, K):
        target = alphas[k]
        while knot_idx < len(knots) - 1 and knots[knot_idx + 1] <= target:
            a, b = knots[knot_idx], knots[knot_idx + 1]
            u_a, du = eval_u_on_subinterval(pieces, a, b)
            for i in range(n):
                u_i_poly = [u_a[i] - a * du[i], du[i]]
                pref_vec[i] += poly_int(poly_mul(P1_poly, u_i_poly), a, b)
            knot_idx += 1
        qk = [v / Zs[k] for v in pref_vec]
        assert sum(qk) == Fraction(1)
        assert all(x >= 0 for x in qk)
        qs.append(qk)

    return qs, ys, Y_disc, Y_upper, E_K


# ============================================================================
# Adversarial & degenerate test matrix suite
# ============================================================================

def build_test_cases():
    cases = []

    # 1. All-zeros game (total degeneracy: alpha = beta = 0, full tie at t=0)
    cases.append((
        "all_zeros_n5",
        [[Fraction(0)] * 5 for _ in range(5)],
        [Fraction(1, 5)] * 5,
        Fraction(10),
    ))

    # 2. All-ones game (alpha = eta, beta = 2 eta everywhere: total slope tie)
    cases.append((
        "all_ones_n5",
        [[Fraction(1)] * 5 for _ in range(5)],
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16)],
        Fraction(20),
    ))

    # 3. Simultaneous double leave & double enter with exact slope ties!
    # Construct A and p so multiple coordinates cross tau(t) at the EXACT same rational t!
    # Take symmetric 6x6 with pairs of identical rows (forcing simultaneous pair events)
    A_tie = [
        [Fraction(1), Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1, 4), Fraction(1, 4), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(1, 4), Fraction(1, 4), Fraction(1), Fraction(1)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 3), Fraction(1, 3), Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)],
    ]
    cases.append((
        "simultaneous_pair_ties_n6",
        A_tie,
        [Fraction(1, 6)] * 6,
        Fraction(30),
    ))

    # 4. Crafted simultaneous leave + enter + boundary bounce at t = 1/2!
    # Need a_i(t) = alpha_i - beta_i t with alpha_i = eta (A p)_i, beta_i = eta ((A+A^T)p)_i.
    # Choose p = (1, 0, 0, 0, 0) so (Ap)_i = A_{i,0}, (A^T p)_i = A_{0,i},
    # thus alpha_i = eta A_{i,0} and beta_i = eta (A_{i,0} + A_{0,i})!
    # That gives FULL independent control of (alpha_i, beta_i) in [0, eta] x [alpha_i, alpha_i + eta]!
    # Craft:
    #   coord 0: A_{0,0} = 1/2  => alpha_0 = 5,   beta_0 = 10   (at eta=10)
    #   coord 1: A_{1,0} = 1,   A_{0,1} = 1   => alpha_1 = 10,  beta_1 = 20  (leaves fast!)
    #   coord 2: A_{2,0} = 1,   A_{0,2} = 1   => alpha_2 = 10,  beta_2 = 20  (simultaneous leave!)
    #   coord 3: A_{3,0} = 1/2, A_{0,3} = 0   => alpha_3 = 5,   beta_3 = 5   (enters!)
    #   coord 4: A_{4,0} = 1/2, A_{0,4} = 1/4 => alpha_4 = 5,   beta_4 = 7.5 (boundary bounce/tie!)
    #   coord 5: A_{5,0} = 0,   A_{0,5} = 0   => alpha_5 = 0,   beta_5 = 0   (late enter!)
    A_craft = [[Fraction(0)] * 6 for _ in range(6)]
    A_craft[0][0] = Fraction(1, 2)
    A_craft[1][0] = Fraction(1);     A_craft[0][1] = Fraction(1)
    A_craft[2][0] = Fraction(1);     A_craft[0][2] = Fraction(1)
    A_craft[3][0] = Fraction(1, 2);  A_craft[0][3] = Fraction(0)
    A_craft[4][0] = Fraction(1, 2);  A_craft[0][4] = Fraction(1, 4)
    A_craft[5][0] = Fraction(0);     A_craft[0][5] = Fraction(0)
    cases.append((
        "crafted_simultaneous_leave_enter_bounce_n6",
        A_craft,
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        Fraction(10),
    ))

    # 5. Skew-like Rock-Paper-Scissors (high curvature, many breakpoints at large eta)
    A_rps = [
        [Fraction(1, 2), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1, 2)],
    ]
    cases.append((
        "rps_high_eta_n3",
        A_rps,
        [Fraction(7, 10), Fraction(1, 5), Fraction(1, 10)],
        Fraction(100),
    ))

    # 6. Challenging 5x5 asymmetric payoff matrix (many interior breakpoints)
    A_hard5 = [
        [Fraction(1, 10), Fraction(9, 10), Fraction(1, 5), Fraction(4, 5), Fraction(3, 10)],
        [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(1, 10), Fraction(7, 10)],
        [Fraction(4, 5), Fraction(0), Fraction(1, 5), Fraction(9, 10), Fraction(1, 2)],
        [Fraction(1, 5), Fraction(7, 10), Fraction(0), Fraction(3, 10), Fraction(1)],
        [Fraction(1), Fraction(3, 10), Fraction(4, 5), Fraction(0), Fraction(1, 10)],
    ]
    cases.append((
        "hard_asymmetric_n5",
        A_hard5,
        [Fraction(2, 5), Fraction(1, 5), Fraction(3, 20), Fraction(3, 20), Fraction(1, 10)],
        Fraction(60),
    ))

    # 7. Exact boundary-hitting game engineered for maximum piece count (n=7)
    # Using p = e_0, choose decreasing alpha_i and decreasing beta_i so coordinates enter/leave in cascade!
    n7 = 7
    A_casc = [[Fraction(0)] * n7 for _ in range(n7)]
    A_casc[0][0] = Fraction(1)
    for i in range(1, n7):
        A_casc[i][0] = Fraction(n7 - i, n7)
        A_casc[0][i] = Fraction(max(0, n7 - 2 * i), n7)
    cases.append((
        "cascade_many_breakpoints_n7",
        A_casc,
        [Fraction(1)] + [Fraction(0)] * (n7 - 1),
        Fraction(50),
    ))

    # 8. Ultimate degeneracy torture test (n=8, eta=10, exact simultaneous 6-way event at t=1/3!):
    #   - coords 1,2 leave simultaneously at t = 1/3
    #   - coords 3,4 enter simultaneously at t = 1/3
    #   - coord 5 hits boundary & BOUNCES OFF without entering (-beta_5 = -9 in (-12, -22/3))
    #   - coord 6 hits boundary with EXACT slope tie (-beta_6 = -22/3 == sigma_new), rides boundary until t_2 = 14/33
    #   - coord 7 enters at t_2 = 14/33 < 1, forcing coord 6 strictly below tau!
    A_torture = [[Fraction(0)] * 8 for _ in range(8)]
    A_torture[0][0] = Fraction(1, 2)
    A_torture[1][0] = Fraction(1, 2);   A_torture[0][1] = Fraction(4, 5)
    A_torture[2][0] = Fraction(1, 2);   A_torture[0][2] = Fraction(4, 5)
    A_torture[3][0] = Fraction(4, 15);  A_torture[0][3] = Fraction(1, 3)
    A_torture[4][0] = Fraction(4, 15);  A_torture[0][4] = Fraction(1, 3)
    A_torture[5][0] = Fraction(11, 30); A_torture[0][5] = Fraction(8, 15)
    A_torture[6][0] = Fraction(14, 45); A_torture[0][6] = Fraction(19, 45)
    A_torture[7][0] = Fraction(0);      A_torture[0][7] = Fraction(0)
    cases.append((
        "ultimate_6way_simultaneous_degeneracy_n8",
        A_torture,
        [Fraction(1)] + [Fraction(0)] * 7,
        Fraction(10),
    ))

    # 9. Rank-1 matrix u v^T with mixed non-uniform p
    u_r1 = [Fraction(1, 5), Fraction(2, 5), Fraction(3, 5), Fraction(4, 5), Fraction(1)]
    v_r1 = [Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(1, 4), Fraction(0)]
    A_r1 = [[u_r1[i] * v_r1[j] for j in range(5)] for i in range(5)]
    cases.append((
        "rank1_n5",
        A_r1,
        [Fraction(1, 10), Fraction(3, 10), Fraction(1, 5), Fraction(3, 10), Fraction(1, 10)],
        Fraction(40),
    ))

    return cases


# ============================================================================
# End-to-end exact-rational grid-rounded smoothed Frank-Wolfe demo
# ============================================================================

def grid_round_simplex(p, N_grid):
    """Exact deterministic grid rounding onto Delta_n cap (1/N_grid) Z^n."""
    scaled = [x * N_grid for x in p]
    floors = [int(x) for x in scaled]
    rem = N_grid - sum(floors)
    fracs = [(scaled[i] - floors[i], -i) for i in range(len(p))]
    order = sorted(range(len(p)), key=lambda i: fracs[i], reverse=True)
    for idx in range(rem):
        floors[order[idx]] += 1
    out = [Fraction(c, N_grid) for c in floors]
    assert sum(out) == Fraction(1)
    assert all(x >= 0 for x in out)
    return out


def run_smoothed_fw_demo(A, eta=Fraction(100), N_grid=100000, max_iters=80, K_pref=40):
    """Run exact-rational grid-rounded smoothed Frank-Wolfe and return best candidate regret."""
    n = len(A)
    p = grid_round_simplex([Fraction(1, n)] * n, N_grid)
    L_smooth = Fraction(n) * (Fraction(2) * eta + Fraction(1))  # conservative L-smoothness bound
    best_reg = regret_exact(A, p)
    best_p = p

    for it in range(max_iters):
        res = evaluate_oracle_exact(A, p, eta)
        gap = res["fw_gap"]
        # Check regret of current iterate
        r_p = regret_exact(A, p)
        if r_p < best_reg:
            best_reg, best_p = r_p, p
        if gap <= Fraction(1, 500):
            break
        # Best FW vertex
        gPhi = res["grad_Phi"]
        i_star = min(range(n), key=lambda i: gPhi[i])
        # Step size lambda = min(1, gap / (2 L_smooth))
        lam = min(Fraction(1), gap / (Fraction(2) * L_smooth))
        p_next = [(Fraction(1) - lam) * p[i] + (lam if i == i_star else Fraction(0)) for i in range(n)]
        p = grid_round_simplex(p_next, N_grid)

    # Final hedged prefix evaluation (computed ONCE at termination!)
    final_res = evaluate_oracle_exact(A, p, eta)
    qs, ys, Y_disc, Y_upper, E_K = evaluate_prefix_strategies_exact(A, final_res["pieces"], K_pref)
    for qk in qs:
        rk = regret_exact(A, qk)
        if rk < best_reg:
            best_reg, best_p = rk, qk
    r_p = regret_exact(A, p)
    if r_p < best_reg:
        best_reg, best_p = r_p, p

    return best_reg, final_res["fw_gap"], it + 1


# ============================================================================
# Main test runner
# ============================================================================

def main():
    t0 = time.perf_counter()
    cert = verify_poly_certificate(verbose=False)
    I_ub = cert["I_ub"]
    Y_cont = cert["Y"]

    print("=" * 76)
    print("ZERO-FLOAT ACTIVE-SET SWEEP, IBP, BILINEAR MAJORANT & FW VERIFICATION")
    print("=" * 76)

    cases = build_test_cases()
    K_test = 20
    for name, A, p, eta in cases:
        pieces, alpha, beta = active_set_sweep(A, p, eta)
        verify_trajectory_kkt(pieces, alpha, beta)
        max_den, den_bound = verify_bitlength_bound(A, p, eta, pieces)
        res = evaluate_oracle_exact(A, p, eta, pieces)

        # Verify discrete prefix kernel inequality:
        #   <g_int, q_P> - sum y_k q_k^T A q_k <= I_ub + E_K
        qs, ys, Y_disc, Y_upper, E_K = evaluate_prefix_strategies_exact(A, pieces, K_test)
        g_int_qP = dot(res["g_int"], res["q_P"])
        prefix_quad = sum(
            (yk * dot(qk, matvec(A, qk)) for yk, qk in zip(ys, qs)),
            Fraction(0),
        )
        lhs = g_int_qP - prefix_quad
        rhs = I_ub + E_K
        assert lhs <= rhs, f"{name}: bilinear kernel bound failed: {float(lhs)} > {float(rhs)}"

        # Verify hedged regret closure directly on this iterate!
        min_reg = min([regret_exact(A, p)] + [regret_exact(A, qk) for qk in qs])
        closure_rhs = (Y_upper + I_ub + res["fw_gap"] + Fraction(1) / (2 * eta)) / (1 + Y_disc)
        assert min_reg <= closure_rhs, f"{name}: hedged closure failed!"

        if name == "ultimate_6way_simultaneous_degeneracy_n8":
            assert pieces[0]["t1"] == Fraction(1, 3), f"Expected t1=1/3, got {pieces[0]['t1']}"
            assert pieces[0]["S_active"] == [0, 1, 2]
            assert pieces[1]["S_active"] == [0, 3, 4]
            assert pieces[1]["t1"] == Fraction(14, 33), f"Expected t2=14/33, got {pieces[1]['t1']}"
            assert pieces[0]["psi"] - pieces[1]["psi"] == 8  # 2 leaves + 2 enters + 2 bounces/ties!

        print(
            f"  [PASS] {name:42s} | R={len(pieces):2d}<={2*len(A)-1:2d} | "
            f"IBP=0 | den={max_den}<={den_bound} | lhs={float(lhs):+.5f}<={float(rhs):.5f}"
        )

    # End-to-end smoothed Frank-Wolfe execution on two hard asymmetric games
    print("-" * 76)
    print("  End-to-end exact-rational smoothed Frank-Wolfe tests:")
    demo_games = [
        ("RPS_perturbed_n3", [
            [Fraction(1, 2), Fraction(1, 10), Fraction(1)],
            [Fraction(9, 10), Fraction(1, 2), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(2, 5)],
        ]),
        ("hard_asymmetric_n5", cases[5][1]),
    ]
    for gname, A_g in demo_games:
        best_reg, final_gap, n_it = run_smoothed_fw_demo(A_g, eta=Fraction(40), N_grid=10000, max_iters=60, K_pref=20)
        assert best_reg < Fraction(1, 5), f"{gname}: regret {float(best_reg)} >= 1/5"
        print(
            f"  [PASS] {gname:24s} | iters={n_it:2d} | final_gap={float(final_gap):.5f} | "
            f"best_Reg={float(best_reg):.6f} < 0.200000"
        )

    elapsed = time.perf_counter() - t0
    print("=" * 76)
    print(f"ALL ACTIVE-SET, IBP, BIT-LENGTH & FW CHECKS PASSED in {elapsed:.3f}s (ZERO floats)")
    print("=" * 76)


if __name__ == "__main__":
    main()
