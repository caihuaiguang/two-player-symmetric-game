#!/usr/bin/env python3
"""
Zero-float exact-rational verification of Sections 5-6, Proposition 7,
and Appendix B (17-stream rank-2 one-sided clipping certificate:
0.166551857 < rho(W) < 0.166551858 < 1/6).

All certification steps use Python's arbitrary-precision fractions.Fraction
and integer square roots with zero floating-point arithmetic.
"""
from fractions import Fraction
import math


def verify_rank2_certificate():
    print("=" * 72)
    print("17-Stream Rank-2 One-Sided Certificate Verification (Sec 5-6 & App B)")
    print("=" * 72)

    T = Fraction(69, 200)
    v = Fraction(3, 10)
    a = (1 - T) * (2 - T) / Fraction(2)
    M = a * (2 - 2 * a - 3 * v + v**2) / (2 * (1 - v) ** 3)
    d = (a - Fraction(1, 2)) / (2 * M)

    assert Fraction(83, 1000) < M < Fraction(84, 1000)
    assert Fraction(250, 1000) < d < Fraction(251, 1000)
    assert 0 < d < v < T
    assert a > Fraction(1, 2)
    # Convexity condition u'' > 0 on [0, d]: (1 - d)(1/4 - M) > 2*d*M
    assert (1 - d) * (Fraction(1, 4) - M) > 2 * d * M
    # Exact algebraic check: 4*d*M = 2*a - 1, so discriminant at 0 is (1 - a)^2 > 0
    assert 4 * d * M == 2 * a - 1 and a < 1

    print(f"T = {T} ({float(T):.6f})")
    print(f"v = {v} ({float(v):.6f})")
    print(f"a = {a} ({float(a):.10f})")
    print(f"M = {M} ({float(M):.10f})")
    print(f"d = {d} ({float(d):.10f})")
    print("[PASS] Parameter ordering, discriminant, and convexity (1-d)(1/4-M) > 2dM")

    # Compute the 17 knots (indices 0..16)
    h, u, vel, P, J = [], [], [], [], []
    for i in range(17):
        if i <= 10:
            ui = Fraction(1, 2) + Fraction(i, 50)
            hi = (ui**2 - a * ui + d * M) / (ui**2 + M)
            assert (1 - hi) * ui**2 - a * ui + (d - hi) * M == 0
            assert 2 * (1 - hi) * ui - a > 0
            vi = (ui**2 + M) / (2 * (1 - hi) * ui - a)
        else:
            hi = Fraction(27, 100) + Fraction(3, 200) * (i - 11)
            ui = a / (1 - hi)
            vi = ui / (1 - hi)
        Pi = ui * (1 - ui) - hi * (2 * ui - 1) * vi / 2
        Ji = hi**3 * (2 * ui - 1) * vi / 2
        # Check F(h^2) = h^2 * u*(1-u) == h^2 * P + J
        assert hi**2 * ui * (1 - ui) == hi**2 * Pi + Ji
        h.append(hi)
        u.append(ui)
        vel.append(vi)
        P.append(Pi)
        J.append(Ji)

    assert h[0] == 0
    assert h[13] == v
    assert h[16] == T
    assert P[0] == Fraction(1, 4)
    assert P[13] == M
    assert P[16] == 0
    assert J[16] == Fraction(1699007484375, 10**14)
    assert h[10] < d < h[11]
    assert u[10] < a / (1 - d)

    for i in range(16):
        assert h[i] < h[i + 1]
        assert u[i] < u[i + 1]
        assert Fraction(1, 2) <= u[i] <= 1
    assert Fraction(1, 2) <= u[16] <= 1
    print("[PASS] All 17 knots strictly ordered, u in [1/2, 1], P_0=1/4, P_13=M, P_16=0, J_16 exact")

    # Break-point h = d one-sided limits
    u_d = a / (1 - d)
    assert (1 - d) * u_d**2 - a * u_d == 0
    v_d_L = (u_d**2 + M) / (2 * (1 - d) * u_d - a)
    v_d_R = u_d / (1 - d)
    P_d_L = u_d * (1 - u_d) - d * (2 * u_d - 1) * v_d_L / 2
    J_d_L = d**3 * (2 * u_d - 1) * v_d_L / 2
    P_d_R = u_d * (1 - u_d) - d * (2 * u_d - 1) * v_d_R / 2
    J_d_R = d**3 * (2 * u_d - 1) * v_d_R / 2

    # Tangent ordering hypotheses across the break [h_10, h_11]
    assert P[11] <= P_d_L <= P[10]
    assert P[11] <= P_d_R <= P[10]
    assert J_d_L >= J[10]
    assert J_d_R >= J[10]

    # Check paper table entries within 10^-6
    table_checks = [
        ("Knot 10",     h[10], P[10], J[10], Fraction(229371, 10**6), Fraction(160976, 10**6), Fraction(2579, 10**6)),
        ("Left limit",  d,     P_d_L, J_d_L, Fraction(250876, 10**6), Fraction(137210, 10**6), Fraction(3954, 10**6)),
        ("Right limit", d,     P_d_R, J_d_R, Fraction(250876, 10**6), Fraction(145873, 10**6), Fraction(3409, 10**6)),
        ("Knot 11",     h[11], P[11], J[11], Fraction(270000, 10**6), Fraction(124612, 10**6), Fraction(4854, 10**6)),
    ]
    for name, hv, Pv, Jv, hp, Pp, Jp in table_checks:
        assert abs(hv - hp) < Fraction(1, 10**6)
        assert abs(Pv - Pp) < Fraction(1, 10**6)
        assert abs(Jv - Jp) < Fraction(1, 10**6)
    print("[PASS] Break-point table at h = d verified (error < 10^-6 per entry) and tangent ordering holds")

    # Differences q_i, s_i and weights k_i (1-indexed: i = 1..16)
    q = [P[i - 1] - P[i] for i in range(1, 17)]
    s = [J[i] - J[i - 1] for i in range(1, 17)]
    d_clip = [d if i >= 14 else Fraction(0) for i in range(1, 17)]
    k = [3 - 2 * a - di for di in d_clip]

    assert all(qi > 0 and si > 0 and ki > 0 for qi, si, ki in zip(q, s, k))
    assert sum(q) == Fraction(1, 4)
    assert sum(q[13:]) == M
    assert sum(ki * qi for ki, qi in zip(k, q)) == 1 - a

    # Verify exact rational endpoint matrix W(0) is nonnegative and row-stochastic
    # Stream 0 is primary, streams 1..16 are auxiliary
    W_end = [[Fraction(0)] * 17 for _ in range(17)]
    W_end[0][0] = a
    for j in range(16):
        W_end[0][j + 1] = k[j] * q[j]
    for i in range(16):
        W_end[i + 1][0] = (1 - d_clip[i]) / k[i]
        for j in range(16):
            W_end[i + 1][j + 1] = 2 * k[j] * q[j] / k[i]
    for row in W_end:
        assert all(val >= 0 for val in row)
        assert sum(row) == 1
    print("[PASS] Rational endpoint matrix W(0) is nonnegative, row-stochastic, and exact over Q")

    # Verify exact rational H(0) = D W(0) - W(0)^T D W(0) matches Eq. (9) at h = 0
    b = Fraction(1) / (1 + sum(ki**2 * qi for ki, qi in zip(k, q)))
    lam = [b] + [b * ki**2 * qi for ki, qi in zip(k, q)]
    assert sum(lam) == 1
    for i in range(17):
        for j in range(17):
            h_ij = lam[i] * W_end[i][j] - sum(lam[r] * W_end[r][i] * W_end[r][j] for r in range(17))
            if i == 0 and j == 0:
                expected = b * (a * (1 - a) - sum((1 - d_clip[r]) ** 2 * q[r] for r in range(16)))
                assert h_ij == expected
            elif i == 0 and j > 0:
                assert h_ij == 0  # h * x_j = 0 at h = 0
            elif i > 0 and j == 0:
                expected = -b * k[i - 1] * q[i - 1] * d_clip[i - 1]
                assert h_ij == expected and h_ij <= 0
            else:
                assert h_ij == 0
    print("[PASS] Exact matrix identity H = DW - W^T DW matches Eq. (9) at endpoint h = 0")

    # Score computation with N = 10^12 integer square root bracketing
    A_plus = b * (Fraction(1, 4) - J[16])
    N = 10**12
    r_int = []
    for qi, si in zip(q, s):
        val = N * N * qi * si
        fl = val.numerator // val.denominator
        ri = math.isqrt(fl)
        assert ri * ri <= fl < (ri + 1) * (ri + 1)
        assert Fraction(ri * ri, N * N) <= qi * si < Fraction((ri + 1) * (ri + 1), N * N)
        r_int.append(ri)

    C_minus = b * sum(ki * ri for ki, ri in zip(k, r_int)) / N
    C_plus = C_minus + b * sum(k) / N
    rho_lo = (A_plus + C_minus) / (1 + A_plus)
    rho_hi = (A_plus + C_plus) / (1 + A_plus)

    assert Fraction(12646296472, 10**11) < A_plus < Fraction(12646296473, 10**11)
    assert Fraction(6115153405, 10**11) < C_minus and C_plus < Fraction(6115153408, 10**11)
    assert Fraction(166551857, 10**9) < rho_lo and rho_hi < Fraction(166551858, 10**9)
    assert rho_hi < Fraction(1, 6)
    # Corollary 2: eps = 8 * 10^-6 gives rho + eps < 0.16656 < 1/6
    assert rho_hi + Fraction(8, 10**6) < Fraction(16656, 10**5) < Fraction(1, 6)

    print(f"[PASS] A_+    = {float(A_plus):.15f} in (0.12646296472, 0.12646296473)")
    print(f"[PASS] B_+    in [{float(C_minus):.15f}, {float(C_plus):.15f}] subset (0.06115153405, 0.06115153408)")
    print(f"[PASS] rho(W) in [{float(rho_lo):.15f}, {float(rho_hi):.15f}] subset (0.166551857, 0.166551858)")
    print(f"[PASS] rho(W) + 8e-6 < 0.16656 < 1/6")
    print("\nALL 17-STREAM RANK-2 CERTIFICATE CHECKS PASSED (ZERO FLOATS).")


if __name__ == "__main__":
    verify_rank2_certificate()
