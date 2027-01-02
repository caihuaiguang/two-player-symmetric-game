#!/usr/bin/env python3
"""100% ZERO-FLOAT exact rational verifier for the unified 3-piece polynomial
profile certificate (Theorem 4.4 and Theorem C.1(2)).

Imports ONLY Python stdlib (`fractions.Fraction`, `math.comb`, `time`).
ZERO floating-point arithmetic is used in any certification step; `float(...)`
is used solely for human-readable printing after exact `Fraction` assertions pass.

Profile specification (24 exact rational coefficients on 3 intervals):
  - Piece 1 on J_1 = [0, 1/2],  local coord z = 2s     in [0, 1], degree 6 (7 coeffs)
  - Piece 2 on J_2 = [1/2, 7/8], local coord z = (s - 1/2)/(3/8) in [0, 1], degree 7 (8 coeffs)
  - Piece 3 on J_3 = [7/8, 1],  local coord z = (s - 7/8)/(1/8) in [0, 1], degree 8 (9 coeffs)
  - Hazard target gamma_0 = 20/17, knot t_1 = 7/8.

Certification (10 elementary 1D Bernstein checks, zero 2D subdivision, zero external JSON):
  1. Exact normalization & continuity: P_1(0)=1, w_1(1/2)=2*gamma_0*P_1(1/2),
     C^1 join at s=1/2, C^0 join at s=7/8, int_0^1 P(t) dt = 1/2, P_3(1) > 0.
  2. Piece 1 (K_1=2): w_1 > 0, (s w_1(s))' >= 0, gamma_lo*P_1 <= w_1(1-s) <= gamma_0*P_1.
  3. Piece 2 (K_2=4): w_2 > 0, gamma_0*P_2 <= w_2*s <= gamma_hi*P_2, w_2(1-s) <= gamma_0*P_2.
  4. Piece 3 (K_3=8): w_3 > 0, gamma_0*P_3 <= w_3*s, w_3(1-s) <= beta_Q*P_3, beta_Q <= gamma_0.
  5. Exact polynomial majorant integral bound:
       I_ub = I_11 + I_21_main + I_21_sliver + I_31,
       c_poly = (Y + I_ub) / (1 + Y) < 19997111 / 100000000 < 1/5.
  6. Exact uniform-grid prefix discretization check (Y_cont - Y_disc(K) <= gamma_0 / K).
"""

from fractions import Fraction
from math import comb
import time

# ============================================================================
# Exact 24-coefficient 3-piece polynomial certificate (in local z in [0, 1])
# ============================================================================

GAMMA_0 = Fraction(20, 17)
T1 = Fraction(7, 8)
L1 = Fraction(1, 2)
L2 = Fraction(3, 8)
L3 = Fraction(1, 8)

C1 = [
    Fraction(1, 1),
    Fraction(-58823, 100000),
    Fraction(519, 20000),
    Fraction(177, 50000),
    Fraction(23, 25000),
    Fraction(1, 50000),
    Fraction(2881, 12200000),
]

C2 = [
    Fraction(5397721, 12200000),
    Fraction(-952539, 2440000),
    Fraction(15901, 50000),
    Fraction(-12369, 50000),
    Fraction(8727, 50000),
    Fraction(-9831, 100000),
    Fraction(729, 20000),
    Fraction(-633, 100000),
]

C3 = [
    Fraction(43661, 190625),
    Fraction(-807, 20000),
    Fraction(-4563, 100000),
    Fraction(13913, 50000),
    Fraction(-153343, 100000),
    Fraction(222183, 50000),
    Fraction(-718007, 100000),
    Fraction(599381, 100000),
    Fraction(-869457297, 427000000),
]

GAMMA_LO = Fraction(117643, 100000)
GAMMA_HI = Fraction(117661, 100000)
BETA_Q = Fraction(9127, 50000)
T_HI = BETA_Q / (GAMMA_LO + BETA_Q)  # 18254 / 135897

K1_SUB = 2
K2_SUB = 4
K3_SUB = 8

# Strict rational upper bound reported in Theorem 4.4 / Theorem C.1(2)
C_POLY_STRICT_UB = Fraction(19997111, 100000000)


# ============================================================================
# Pure exact rational polynomial & 1D Bernstein primitives
# ============================================================================

def poly_add(p, q, sign=1):
    n = max(len(p), len(q))
    out = [Fraction(0)] * n
    for i, c in enumerate(p):
        out[i] += c
    for i, c in enumerate(q):
        out[i] += sign * c
    return out


def poly_scale(c, p):
    return [c * x for x in p]


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_deriv(p):
    return [Fraction(k) * p[k] for k in range(1, len(p))]


def poly_int_0_to_u(p):
    return [Fraction(0)] + [c / Fraction(k + 1) for k, c in enumerate(p)]


def poly_eval(p, x):
    s = Fraction(0)
    for c in reversed(p):
        s = s * x + c
    return s


def poly_int(p, a, b):
    P = poly_int_0_to_u(p)
    return poly_eval(P, b) - poly_eval(P, a)


def poly_div_linear(p, r):
    """Exact division of p(z) by (z - r); asserts zero remainder."""
    rem = poly_eval(p, r)
    assert rem == 0, f"Nonzero remainder at root {r}: {rem}"
    d = len(p) - 1
    q = [Fraction(0)] * d
    cur = p[d]
    for k in range(d - 1, -1, -1):
        q[k] = cur
        cur = p[k] + r * cur
    assert cur == 0
    return q


def poly_compose_linear(p, a, b):
    """Compute polynomial q(z) = p(a + b*z)."""
    out = [Fraction(0)]
    pw = [Fraction(1)]
    lin = [a, b]
    for c in p:
        out = poly_add(out, poly_scale(c, pw))
        pw = poly_mul(pw, lin)
    return out


def bernstein_1d_min(p, a, b):
    """Exact minimum 1D Bernstein coefficient of p on [a, b].
    Since p(a + (b-a)u) = sum_{j=0}^d b_j B_j^d(u) with B_j^d(u) >= 0 and sum B_j^d(u) = 1
    for all u in [0, 1], min_j b_j is a rigorous lower bound for min_{x in [a, b]} p(x).
    """
    q = poly_compose_linear(p, a, b - a)
    d = len(q) - 1
    bj = []
    for j in range(d + 1):
        val = Fraction(0)
        for k in range(j + 1):
            val += q[k] * Fraction(comb(j, k), comb(d, k))
        bj.append(val)
    return min(bj)


def sub_bernstein_min(p, K):
    """Minimum 1D Bernstein coefficient of p over K uniform subintervals of [0, 1]."""
    du = Fraction(1, K)
    return min(bernstein_1d_min(p, du * idx, du * (idx + 1)) for idx in range(K))


# ============================================================================
# Piece evaluation helpers (used by active-set verifier as well)
# ============================================================================

def eval_P(t):
    assert Fraction(0) <= t <= Fraction(1)
    if t <= L1:
        return poly_eval(C1, t / L1)
    if t <= T1:
        return poly_eval(C2, (t - L1) / L2)
    return poly_eval(C3, (t - T1) / L3)


def eval_w(t):
    assert Fraction(0) <= t <= Fraction(1)
    if t <= L1:
        w1 = poly_scale(Fraction(-1, 1) / L1, poly_deriv(C1))
        return poly_eval(w1, t / L1)
    if t <= T1:
        w2 = poly_scale(Fraction(-1, 1) / L2, poly_deriv(C2))
        return poly_eval(w2, (t - L1) / L2)
    w3 = poly_scale(Fraction(-1, 1) / L3, poly_deriv(C3))
    return poly_eval(w3, (t - T1) / L3)


def piece_polys_global(piece_idx):
    """Return exact global-coordinate polynomials (P(t), w(t)) on piece 0, 1, or 2."""
    if piece_idx == 0:
        P_t = poly_compose_linear(C1, Fraction(0), Fraction(1) / L1)
    elif piece_idx == 1:
        P_t = poly_compose_linear(C2, -L1 / L2, Fraction(1) / L2)
    elif piece_idx == 2:
        P_t = poly_compose_linear(C3, -T1 / L3, Fraction(1) / L3)
    else:
        raise ValueError(f"Invalid piece index {piece_idx}")
    w_t = poly_scale(Fraction(-1), poly_deriv(P_t))
    return P_t, w_t


# ============================================================================
# Main zero-float certification routine
# ============================================================================

def verify_poly_certificate(verbose=True):
    t0 = time.perf_counter()

    # Derived density polynomials w_i(z) = -(1/L_i) P_i'(z) in local z in [0, 1]
    w1_z = poly_scale(-Fraction(1) / L1, poly_deriv(C1))
    w2_z = poly_scale(-Fraction(1) / L2, poly_deriv(C2))
    w3_z = poly_scale(-Fraction(1) / L3, poly_deriv(C3))

    # --- 1. Exact boundary, join, and mass normalization identities ---
    P1_0 = poly_eval(C1, Fraction(0))
    P1_half = poly_eval(C1, Fraction(1))
    w1_half = poly_eval(w1_z, Fraction(1))
    P2_half = poly_eval(C2, Fraction(0))
    w2_half = poly_eval(w2_z, Fraction(0))
    P2_t1 = poly_eval(C2, Fraction(1))
    P3_t1 = poly_eval(C3, Fraction(0))
    P3_1 = poly_eval(C3, Fraction(1))

    I1 = L1 * poly_int(C1, Fraction(0), Fraction(1))
    I2 = L2 * poly_int(C2, Fraction(0), Fraction(1))
    I3 = L3 * poly_int(C3, Fraction(0), Fraction(1))
    total_mass = I1 + I2 + I3

    assert P1_0 == Fraction(1), f"P1(0) != 1: {P1_0}"
    assert w1_half == 2 * GAMMA_0 * P1_half, "Hazard tie at s=1/2 failed"
    assert P2_half == P1_half, "C^0 join at s=1/2 failed"
    assert w2_half == w1_half, "C^1 join at s=1/2 failed"
    assert P3_t1 == P2_t1, "C^0 join at s=7/8 failed"
    assert total_mass == Fraction(1, 2), f"int_0^1 P != 1/2: {total_mass}"
    assert P3_1 > 0, f"P(1) <= 0: {P3_1}"

    # --- 2. All 10 exact 1D Bernstein polynomial certifications ---
    # Check 1: q1(z) = gamma_0 P1(z) - w1(z)(1 - z/2) = (1 - z) q1_tilde(z) >= 0 on [0, 1]
    q1_z = poly_add(poly_scale(GAMMA_0, C1), poly_mul(w1_z, [Fraction(1), Fraction(-1, 2)]), sign=-1)
    q1_tilde = poly_scale(Fraction(-1), poly_div_linear(q1_z, Fraction(1)))
    m_q1 = sub_bernstein_min(q1_tilde, K1_SUB)
    assert m_q1 >= 0, f"Check 1 failed: {m_q1}"

    # Check 2: w1(z)(1 - z/2) - gamma_lo P1(z) >= 0 on [0, 1]
    q1_lo = poly_add(poly_mul(w1_z, [Fraction(1), Fraction(-1, 2)]), poly_scale(GAMMA_LO, C1), sign=-1)
    m_q1_lo = sub_bernstein_min(q1_lo, K1_SUB)
    assert m_q1_lo >= 0, f"Check 2 failed: {m_q1_lo}"

    # Check 3: w1(z) > 0 on [0, 1]
    m_w1 = sub_bernstein_min(w1_z, 1)
    assert m_w1 > 0, f"Check 3 failed: {m_w1}"

    # Check 4: (s w1(s))' = w1(z) + z w1'(z) >= 0 on [0, 1]
    xw1p_z = poly_add(w1_z, [Fraction(0)] + poly_deriv(w1_z))
    m_xw1p = sub_bernstein_min(xw1p_z, 1)
    assert m_xw1p >= 0, f"Check 4 failed: {m_xw1p}"

    # Check 5: q2_lo(z) = w2(z)(1/2 + L2 z) - gamma_0 P2(z) = z * q2_lo_tilde(z) >= 0
    q2_lo = poly_add(poly_mul(w2_z, [L1, L2]), poly_scale(GAMMA_0, C2), sign=-1)
    q2_lo_tilde = poly_div_linear(q2_lo, Fraction(0))
    m_q2_lo = sub_bernstein_min(q2_lo_tilde, K2_SUB)
    assert m_q2_lo >= 0, f"Check 5 failed: {m_q2_lo}"

    # Check 6: q2_hi(z) = gamma_0 P2(z) - w2(z)(1/2 - L2 z) = z * q2_hi_tilde(z) >= 0
    q2_hi = poly_add(poly_scale(GAMMA_0, C2), poly_mul(w2_z, [L1, -L2]), sign=-1)
    q2_hi_tilde = poly_div_linear(q2_hi, Fraction(0))
    m_q2_hi = sub_bernstein_min(q2_hi_tilde, K2_SUB)
    assert m_q2_hi >= 0, f"Check 6 failed: {m_q2_hi}"

    # Check 7: gamma_hi P2(z) - w2(z)(1/2 + L2 z) >= 0
    q2_sliver = poly_add(poly_scale(GAMMA_HI, C2), poly_mul(w2_z, [L1, L2]), sign=-1)
    m_q2_sliver = sub_bernstein_min(q2_sliver, K2_SUB)
    assert m_q2_sliver >= 0, f"Check 7 failed: {m_q2_sliver}"

    # Check 8: w2(z) > 0 on [0, 1]
    m_w2 = sub_bernstein_min(w2_z, 1)
    assert m_w2 > 0, f"Check 8 failed: {m_w2}"

    # Check 9: w3(z) > 0 and w3(z)(t1 + L3 z) - gamma_0 P3(z) >= 0 on [0, 1]
    m_w3 = sub_bernstein_min(w3_z, K3_SUB)
    assert m_w3 > 0, f"Check 9a failed: {m_w3}"
    q3_lo = poly_add(poly_mul(w3_z, [T1, L3]), poly_scale(GAMMA_0, C3), sign=-1)
    m_q3_lo = sub_bernstein_min(q3_lo, K3_SUB)
    assert m_q3_lo >= 0, f"Check 9b failed: {m_q3_lo}"

    # Check 10: beta_Q P3(z) - w3(z) L3 (1 - z) >= 0 on [0, 1] and beta_Q <= gamma_0
    q3_beta = poly_add(poly_scale(BETA_Q, C3), poly_mul(w3_z, [L3, -L3]), sign=-1)
    m_q3_beta = sub_bernstein_min(q3_beta, K3_SUB)
    assert m_q3_beta >= 0, f"Check 10a failed: {m_q3_beta}"
    assert BETA_Q <= GAMMA_0, f"Check 10b failed: {BETA_Q} > {GAMMA_0}"
    assert Fraction(0) < GAMMA_LO <= GAMMA_0 <= GAMMA_HI

    # --- 3. Exact rational polynomial majorant integrals ---
    # Z1(z) = int_0^{z/2} P1(t) dt,  T1(z) = int_0^{z/2} t w1(t) dt
    Z1_z = poly_scale(L1, poly_int_0_to_u(C1))
    T1_z = poly_scale(L1 * L1, poly_int_0_to_u([Fraction(0)] + w1_z))
    sw1_z = [Fraction(0)] + poly_scale(L1, w1_z)

    # Continuous prefix mass Y = 4 int_0^{1/2} (gamma_0 P1(s) - s w1(s)) Z1(s) ds
    Y = Fraction(2) * poly_int(
        poly_mul(poly_add(poly_scale(GAMMA_0, C1), sw1_z, sign=-1), Z1_z),
        Fraction(0), Fraction(1),
    )

    # Region (1, 1): I_11 = 2 int_0^{1/2} (s w1(s) Z1(s) - P1(s) T1(s)) ds
    I11 = poly_int(
        poly_add(poly_mul(sw1_z, Z1_z), poly_mul(C1, T1_z), sign=-1),
        Fraction(0), Fraction(1),
    )

    # Region (2, 1): main triangle t <= 1 - s + sliver of width delta_0
    Z1_flip = poly_compose_linear(Z1_z, Fraction(1), -2 * L2)
    T1_flip = poly_compose_linear(T1_z, Fraction(1), -2 * L2)
    I21_main = 2 * L2 * poly_int(
        poly_add(poly_mul(poly_mul(w2_z, [L1, -L2]), Z1_flip), poly_mul(C2, T1_flip), sign=-1),
        Fraction(0), Fraction(1),
    )
    delta0 = (GAMMA_HI - GAMMA_LO) / (4 * GAMMA_LO)
    I21_sliver = L2 * delta0 * 2 * P1_half * (GAMMA_HI - GAMMA_LO)

    # Region (3, 1): single constant cutoff t_hi = beta_Q / (gamma_lo + beta_Q) < 1/2
    assert Fraction(0) < T_HI < L1
    z_hi = T_HI / L1
    beta_prime = (GAMMA_0 / GAMMA_LO) * BETA_Q
    I31 = 2 * I3 * (beta_prime * poly_eval(Z1_z, z_hi) - poly_eval(T1_z, z_hi))

    I_ub = I11 + I21_main + I21_sliver + I31
    c_poly = (Y + I_ub) / (1 + Y)

    assert c_poly < C_POLY_STRICT_UB, f"c_poly >= {C_POLY_STRICT_UB}: {float(c_poly):.12f}"
    assert c_poly < Fraction(1, 5), f"c_poly >= 1/5: {float(c_poly):.12f}"

    # --- 4. Verify uniform-grid prefix discretization error Y_cont - Y_disc(K) <= gamma_0 / K ---
    def g_eval(alpha):
        z = alpha / L1
        return GAMMA_0 - (alpha * poly_eval(w1_z, z)) / poly_eval(C1, z)

    for K in (10, 50, 200):
        # y_k = 2 Z1(alpha_k)^2 (g(alpha_k) - g(alpha_{k+1})) for k = 1..K-1
        alphas = [Fraction(k, 2 * K) for k in range(K + 1)]
        gs = [g_eval(a) for a in alphas]
        Zs = [poly_eval(Z1_z, a / L1) for a in alphas]
        assert gs[0] == GAMMA_0 and gs[K] == Fraction(0)
        for k in range(K):
            assert gs[k] >= gs[k + 1], f"g not decreasing at k={k}"
        Y_disc = sum(2 * Zs[k] * Zs[k] * (gs[k] - gs[k + 1]) for k in range(1, K))
        Y_upper = sum(2 * (Zs[k] * Zs[k] - Zs[k - 1] * Zs[k - 1]) * gs[k - 1] for k in range(1, K + 1))
        E_K = Y_upper - Y_disc
        assert Y_disc <= Y <= Y_upper, f"Sandwich failed for K={K}"
        assert E_K <= GAMMA_0 / K, f"Discretization error bound failed for K={K}"

    elapsed = time.perf_counter() - t0
    if verbose:
        print("=" * 76)
        print("ZERO-FLOAT 3-PIECE POLYNOMIAL CERTIFICATE VERIFICATION (24 COEFFICIENTS)")
        print("=" * 76)
        print(f"  Exact identities : P(0)=1, int_0^1 P = 1/2, C^1 at 1/2, C^0 at 7/8  [PASS]")
        print(f"  P(1/2)           : {P1_half} (~{float(P1_half):.10f})")
        print(f"  P(7/8)           : {P2_t1} (~{float(P2_t1):.10f})")
        print(f"  P(1)             : {P3_1} (~{float(P3_1):.10f}) > 0")
        print(f"  I1, I2, I3       : {float(I1):.10f}, {float(I2):.10f}, {float(I3):.10f} (sum = 1/2)")
        print(f"  10 1D Bernstein  : K=(2,4,8), ALL >= 0 / > 0                        [PASS]")
        print(f"    w_min(J1,J2,J3): ({float(m_w1):.6f}, {float(m_w2):.6f}, {float(m_w3):.6f})")
        print(f"    margins        : q1={float(m_q1):.2e}, q1_lo={float(m_q1_lo):.2e}, xw1p={float(m_xw1p):.4f},")
        print(f"                     q2_lo={float(m_q2_lo):.2e}, q2_hi={float(m_q2_hi):.4f}, q2_sl={float(m_q2_sliver):.2e},")
        print(f"                     q3_lo={float(m_q3_lo):.4f}, q3_beta={float(m_q3_beta):.2e}")
        print(f"  Bounds           : gamma_lo={GAMMA_LO}, gamma_hi={GAMMA_HI}, beta_Q={BETA_Q}, t_hi={T_HI}")
        print(f"  Integrals        : Y   = {float(Y):.12f}")
        print(f"                     I11 = {float(I11):.12f}")
        print(f"                     I21 = {float(I21_main):.12f} + {float(I21_sliver):.3e} (sliver)")
        print(f"                     I31 = {float(I31):.12f}")
        print(f"                     Iub = {float(I_ub):.12f}")
        print(f"  c_poly           : {float(c_poly):.15f} < {float(C_POLY_STRICT_UB):.8f} < 1/5")
        print(f"  Margin below 1/5 : {float(Fraction(1, 5) - c_poly):.10e}")
        print(f"  Prefix K-grid    : K in (10, 50, 200) sandwich & E_K <= gamma_0/K   [PASS]")
        print(f"  Verified in      : {elapsed:.4f}s (100% stdlib Fraction, ZERO floats)")
        print("=" * 76)

    return {
        "Y": Y,
        "I11": I11,
        "I21_main": I21_main,
        "I21_sliver": I21_sliver,
        "I31": I31,
        "I_ub": I_ub,
        "c_poly": c_poly,
        "P1_half": P1_half,
        "P2_t1": P2_t1,
        "P3_1": P3_1,
        "w_min": min(m_w1, m_w2, m_w3),
    }


if __name__ == "__main__":
    verify_poly_certificate(verbose=True)
