#!/usr/bin/env python3
"""
Zero-float exact-rational verification of Theorem 5 & Appendix B
(Exact-cancellation barrier: 0.167108 < inf rho(W) < 0.167109).

All certification steps use Python's arbitrary-precision fractions.Fraction
with zero floating-point arithmetic.
"""
from fractions import Fraction


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add(p, q):
    n = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]


def poly_scale(p, c):
    return [a * c for a in p]


def poly_deriv(p):
    return [p[i] * i for i in range(1, len(p))]


def poly_trim(p):
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def neg_log_1_minus_t_bounds(t: Fraction, N: int = 20):
    """Exact rational enclosure [lo, hi] for -log(1 - t) on 0 <= t < 1."""
    assert 0 <= t < 1
    lo = sum(t**j / Fraction(j) for j in range(1, N + 1))
    rem = t**(N + 1) / (Fraction(N + 1) * (1 - t))
    return lo, lo + rem


def A_exact(t: Fraction) -> Fraction:
    b = (1 - t) * (2 - t) / Fraction(2)
    return b / 4 - b**2 * t**3 / (2 * (1 - t))


def B_bounds(t: Fraction, N: int = 20):
    b = (1 - t) * (2 - t) / Fraction(2)
    nl_lo, nl_hi = neg_log_1_minus_t_bounds(t, N)
    rest = -b * t / (1 - t) + t**2 / (2 * (1 - t))
    return b * (nl_lo + rest) / 2, b * (nl_hi + rest) / 2


def g_bounds(t: Fraction, r0: Fraction, N: int = 20):
    nl_lo, nl_hi = neg_log_1_minus_t_bounds(t, N)
    poly = (1 - r0) * (1 + 4 * t**2 - 8 * t**3 + 3 * t**4) + 2 * t**2 - 6 * t
    return poly + 2 * nl_lo, poly + 2 * nl_hi


def verify_exact_cancellation():
    print("=" * 72)
    print("Exact-Cancellation Barrier Verification (Theorem 5 & Appendix B)")
    print("=" * 72)

    # 1. Domain inclusion: (3 - sqrt(5))/2 < 0.382  <=>  5 > (3 - 0.764)^2 = 2.236^2
    assert Fraction(5) > Fraction(2236, 1000) ** 2
    print("[PASS] (3 - sqrt(5))/2 < 0.382  (2.236^2 = 4.999696 < 5)")

    # 2. Exact polynomial derivative identities for A'(t) and B'(t)
    one_m_t = [Fraction(1), Fraction(-1)]
    two_m_t = [Fraction(2), Fraction(-1)]
    p12 = poly_mul(one_m_t, two_m_t)
    p122 = poly_mul(p12, two_m_t)
    t1 = [Fraction(0), Fraction(1)]
    t2 = [Fraction(0), Fraction(0), Fraction(1)]
    t3 = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    fac = [Fraction(-3, 8), Fraction(2, 8)]

    A_poly = poly_add(
        poly_scale(p12, Fraction(1, 8)),
        poly_scale(poly_mul(p122, t3), Fraction(-1, 8)),
    )
    A_prime = poly_trim(poly_deriv(A_poly))
    A_prime_exp = poly_trim(
        poly_mul(fac, [Fraction(1), Fraction(0), Fraction(4), Fraction(-8), Fraction(3)])
    )
    assert A_prime == A_prime_exp

    B_rat = poly_add(
        poly_scale(poly_mul(p122, t1), Fraction(-1, 8)),
        poly_scale(poly_mul(two_m_t, t2), Fraction(1, 8)),
    )
    B_rat_prime_plus_log = poly_trim(
        poly_add(poly_deriv(B_rat), poly_scale(two_m_t, Fraction(1, 4)))
    )
    B_prime_rat_exp = poly_trim(poly_mul(fac, [Fraction(0), Fraction(-6), Fraction(2)]))
    assert B_rat_prime_plus_log == B_prime_rat_exp
    print("[PASS] Exact symbolic identities: f'(t) = (1/8)(2t - 3) g(t)")

    # 3. Strict negativity of g'(t) on [0, 0.382]
    r0 = Fraction(167108, 1000000)
    t_max = Fraction(382, 1000)
    # 12*t^3 <= 5*t^2 on [0, 0.382] since 12*0.382 = 4.584 <= 5
    assert 12 * t_max <= 5
    # 8t - 19t^2 = 16/19 - 19*(t - 4/19)^2 <= 16/19
    # 4t - 6 + 2/(1-t) is strictly increasing on [0, 1), max at t_max:
    tail_max = 4 * t_max - 6 + Fraction(2) / (1 - t_max)
    assert tail_max < Fraction(-123, 100)
    gprime_ub = (1 - r0) * Fraction(16, 19) + tail_max
    assert gprime_ub < 0
    print(
        f"[PASS] g'(t) <= {float(gprime_ub):.6f} < 0 on [0, 0.382] "
        f"(tail_max = {float(tail_max):.6f} < -1.23)"
    )

    # 4. 20-term Taylor rational bounds at t = 0.349 and t = 0.350
    t1_q = Fraction(349, 1000)
    t2_q = Fraction(350, 1000)
    g1_lo, g1_hi = g_bounds(t1_q, r0, 20)
    g2_lo, g2_hi = g_bounds(t2_q, r0, 20)
    assert Fraction(60, 100000) < g1_lo and g1_hi < Fraction(61, 100000)
    assert Fraction(-62, 100000) < g2_lo and g2_hi < Fraction(-61, 100000)

    A2 = A_exact(t2_q)
    B2_lo, B2_hi = B_bounds(t2_q, 20)
    f2_lo = (1 - r0) * A2 + B2_lo - r0
    assert f2_lo > Fraction(5, 10**7)

    # On [0.349, 0.350], |2t-3|/8 <= (3 - 2*0.349)/8 and |g(t)| <= max(g1_hi, -g2_lo)
    max_abs_fprime = ((3 - 2 * t1_q) / 8) * max(g1_hi, -g2_lo)
    assert max_abs_fprime < Fraction(2, 10000)
    min_f_lb = f2_lo - (t2_q - t1_q) * max_abs_fprime
    assert min_f_lb > 0

    rho2_hi = (A2 + B2_hi) / (1 + A2)
    assert rho2_hi < Fraction(167109, 1000000)

    print(f"[PASS] g(0.349) in [{float(g1_lo):.8f}, {float(g1_hi):.8f}] subset (0.00060, 0.00061)")
    print(f"[PASS] g(0.350) in [{float(g2_lo):.8f}, {float(g2_hi):.8f}] subset (-0.00062, -0.00061)")
    print(f"[PASS] f(0.350) >= {float(f2_lo):.9e} > 5e-7")
    print(f"[PASS] max_[0.349,0.350] |f'| <= {float(max_abs_fprime):.8f} < 2e-4")
    print(f"[PASS] min f >= {float(min_f_lb):.9e} > 0  ==>  inf rho(W) > 0.167108")
    print(f"[PASS] rho(0.350) <= {float(rho2_hi):.9f} < 0.167109  ==>  inf rho(W) < 0.167109")

    # 5. Also verify Section 4.1 tangent-interpolation convergence on uniform meshes
    t = t2_q
    b = (1 - t) * (2 - t) / Fraction(2)
    A_t = A_exact(t)
    B_lo_t, B_hi_t = B_bounds(t, 30)
    for m_steps in [10, 40, 160]:
        hs = [t * Fraction(k, m_steps) for k in range(m_steps + 1)]
        Ps = [b * (2 - 2 * b - 3 * h + h**2) / (2 * (1 - h) ** 3) for h in hs]
        Fs = [h**2 * b * (1 - b - h) / (1 - h) ** 2 for h in hs]
        Js = [Fs[k] - hs[k] ** 2 * Ps[k] for k in range(m_steps + 1)]
        assert Ps[0] == b * (1 - b) and Ps[-1] == 0
        qs = [Ps[k - 1] - Ps[k] for k in range(1, m_steps + 1)]
        ss = [Js[k] - Js[k - 1] for k in range(1, m_steps + 1)]
        assert all(q > 0 and s > 0 for q, s in zip(qs, ss))
        # Exact integer isqrt upper bound on sum sqrt(q_i s_i)
        N_s = 10**12
        B_ub = Fraction(0)
        for q, s in zip(qs, ss):
            val = N_s * N_s * q * s
            fl = val.numerator // val.denominator
            # pure-integer Newton isqrt
            r = fl.bit_length()
            x = 1 << ((r + 1) // 2)
            while x * x > fl:
                x = (x + fl // x) // 2
            while (x + 1) * (x + 1) <= fl:
                x += 1
            assert x * x <= fl < (x + 1) * (x + 1)
            B_ub += Fraction(x + 1, N_s)
        rho_ub = (A_t + B_ub) / (1 + A_t)
        print(
            f"[INFO] Sec 4.1 realization at t=0.350, s={m_steps:3d} streams: "
            f"B_+ <= {float(B_ub):.9f} (limit ~ {float(B_hi_t):.9f}), rho <= {float(rho_ub):.9f}"
        )
    assert rho_ub < Fraction(167109, 1000000)
    print("[PASS] 160-stream exact-cancellation realization strictly below 0.167109!")
    print("\nALL EXACT-CANCELLATION BARRIER CHECKS PASSED (ZERO FLOATS).")


if __name__ == "__main__":
    verify_exact_cancellation()
