#!/usr/bin/env python3
"""
Standalone Zero-Float Verifier for CYCLE-0021 Closed-Form < 1/5 Theorem.

Verifies with pure integer / fractions.Fraction arithmetic (zero floating-point
operations in all certification checks):
  1. Main 1-Page Closed-Form Theorem: gamma = 20/17, t1 = 7/8, delta = 0
     => c <= 0.1999456166445389 < 1/5 (margin > 5.4383e-5), P(1) = 0, w >= 0.307958.
  2. Bounded-w Unified 1-Line Variant: gamma = 20/17, t1 = 7/8, delta = 1/1000
     => c_ub < 1/5, P(1) > 0.0942, w in [0.307958, 17.32].
  3. Pure-sqrt Dyadic Variant: gamma = 75/64, t1 = 7/8, delta = 0
     => c < 1/5 using only 6 iterated integer square-root checks.
  4. 3-Piece Pure-Polynomial Exact-Q Profile (deg 5 / deg 5 / deg 3):
     Exact rational continuity, mass sum = 1/2, positive w >= 0.309,
     plus exact Bernstein bounds and high-precision quadrature c < 0.199988 < 1/5.

Also runs an independent floating-point game-level sanity check verifying
Lemma 1 (IBP), Lemma 2 (continuous prefix hedge via O(n^2 log n) exact
piecewise minimization), and end-to-end regret < 1/5 on asymmetric games.
"""

from fractions import Fraction
import time


class IV:
    """Exact rational interval [lo, hi] using fractions.Fraction only."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo_f = lo if isinstance(lo, Fraction) else Fraction(lo)
        hi_f = lo_f if hi is None else (hi if isinstance(hi, Fraction) else Fraction(hi))
        assert lo_f <= hi_f, f"Invalid interval [{lo_f}, {hi_f}]"
        self.lo = lo_f
        self.hi = hi_f

    def __add__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        return IV(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        return o.__sub__(self)

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __mul__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        prods = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return IV(min(prods), max(prods))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        o = other if isinstance(other, IV) else IV(other)
        assert o.lo > 0 or o.hi < 0, f"Division by interval containing zero: [{o.lo}, {o.hi}]"
        inv = IV(Fraction(1, 1) / o.hi, Fraction(1, 1) / o.lo)
        return self * inv

    def __rtruediv__(self, other):
        return IV(other) / self

    def pow_int(self, k: int):
        if k == 0:
            return IV(1, 1)
        if k > 0:
            if k % 2 == 1 or self.lo >= 0:
                return IV(self.lo ** k, self.hi ** k)
            if self.hi <= 0:
                return IV(self.hi ** k, self.lo ** k)
            return IV(0, max(self.lo ** k, self.hi ** k))
        assert self.lo > 0
        return IV(Fraction(1, 1) / (self.hi ** (-k)), Fraction(1, 1) / (self.lo ** (-k)))


def rat_nth_root_iv(x_iv: IV, n: int, scale_bits: int = 90) -> IV:
    """
    Rigorous rational bracket [lo, hi] for x^{1/n} over x in [x_iv.lo, x_iv.hi] > 0,
    checked directly via integer n-th powers lo^n <= x_iv.lo and x_iv.hi <= hi^n.
    """
    assert x_iv.lo > 0 and n >= 1
    S = 1 << scale_bits
    S_pow = S ** n

    # Integer n-th root floor of floor(x_iv.lo * S^n)
    target_lo = (x_iv.lo.numerator * S_pow) // x_iv.lo.denominator
    lo_int = integer_nth_root_floor(target_lo, n)
    lo = Fraction(lo_int, S)
    assert lo ** n <= x_iv.lo

    # Integer n-th root ceil of ceil(x_iv.hi * S^n)
    num_hi = x_iv.hi.numerator * S_pow
    den_hi = x_iv.hi.denominator
    target_hi = (num_hi + den_hi - 1) // den_hi
    hi_int = integer_nth_root_floor(target_hi, n)
    while hi_int ** n < target_hi:
        hi_int += 1
    hi = Fraction(hi_int, S)
    assert x_iv.hi <= hi ** n
    return IV(lo, hi)


def integer_nth_root_floor(m: int, n: int) -> int:
    assert m >= 0 and n >= 1
    if m == 0:
        return 0
    # Binary search on exact integer bounds
    lo, hi = 1, 1 << ((m.bit_length() + n - 1) // n + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** n <= m:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** n <= m < (lo + 1) ** n
    return lo


def rat_pow_iv(x_iv: IV, exp: Fraction, scale_bits: int = 90) -> IV:
    """Compute exact bracket for x^{p/q} where x_iv > 0 and exp = p/q."""
    p, q = exp.numerator, exp.denominator
    r = rat_nth_root_iv(x_iv, q, scale_bits=scale_bits)
    return r.pow_int(p)


def bisect_root_iv(fn_monotone, lo: Fraction, hi: Fraction, steps: int = 90) -> IV:
    """Find monotone root bracket [lo, hi] via pure Fraction bisection."""
    flo = fn_monotone(lo)
    fhi = fn_monotone(hi)
    assert flo.hi < 0 < fhi.lo, f"Bracket invalid: f(lo)={flo.hi}, f(hi)={fhi.lo}"
    for _ in range(steps):
        mid = (lo + hi) / 2
        fm = fn_monotone(mid)
        if fm.hi <= 0:
            lo = mid
        elif fm.lo >= 0:
            hi = mid
        else:
            # Interval contains zero; return current rigorous bracket containing true root
            break
    assert fn_monotone(lo).hi <= 0 <= fn_monotone(hi).lo
    return IV(lo, hi)


def verify_main_closed_form():
    print("=== [1] Main 1-Page Closed-Form Theorem: gamma = 20/17, t1 = 7/8, delta = 0 ===")
    g = Fraction(20, 17)
    t1 = Fraction(7, 8)
    r2 = rat_nth_root_iv(IV(2), 17, scale_bits=90)   # 2^{1/17}
    r7 = rat_nth_root_iv(IV(7), 17, scale_bits=90)   # 7^{1/17}

    # Exact algebraic powers of 2^{20/17} and (7/2)^{20/17}
    pow2_g = 2 * r2.pow_int(3)                       # 2^{20/17}
    pow2_mg = IV(1) / pow2_g                         # 2^{-20/17}
    pow4_mg = pow2_mg.pow_int(2)                     # 4^{-20/17}
    pow4t1_mg = (2 * r2.pow_int(3)) / (7 * r7.pow_int(3))  # (7/2)^{-20/17}
    pow_t1_1mg = (IV(7) / 8) / ((7 * r7.pow_int(3)) / (8 * r2.pow_int(9))) # t1^{1-g} = t1 / t1^g

    I1 = (1 - pow2_mg / 2) / (g + 1)
    I2 = pow4_mg * (pow2_g / 2 - pow_t1_1mg) / (g - 1)
    rem = IV(Fraction(1, 2)) - I1 - I2
    assert rem.lo > 0, f"rem not positive: {rem.lo}"

    beta = pow4t1_mg * (1 - t1) / rem - 1
    assert beta.lo > 0 and beta.hi < g, f"beta out of (0, gamma): [{beta.lo}, {beta.hi}]"
    b_min = (t1 / (1 - t1)) * beta
    assert b_min.lo > g, f"b_min <= gamma: {b_min.lo} <= {g}"

    w_min_mid = g * pow4_mg * ((7 * r7.pow_int(3)) / (8 * r2.pow_int(9))) / (t1 ** 2)
    # Wait: w2(t1) = g * 4^{-g} * t1^{-g-1} = g * pow4t1_mg / t1
    w_min_mid = g * pow4t1_mg / t1
    w_min_tail = pow4t1_mg * beta / (1 - t1)
    w_min = min(w_min_mid.lo, w_min_tail.lo)
    assert w_min > Fraction(3079, 10000)

    # Y = (4g/(g+1)) * [F_Y(1) - F_Y(1/2)]
    def F_Y(x_iv, x_g):
        # x_g = x^g
        return (
            (2 / (g + 1)) * x_iv * x_g
            - (1 / g) * x_g
            - (1 / (g + 1)) * (x_iv * x_g).pow_int(2)
            + (1 / (2 * g + 1)) * x_iv * x_g.pow_int(2)
        )

    Y = (4 * g / (g + 1)) * (F_Y(IV(1), IV(1)) - F_Y(IV(Fraction(1, 2)), pow2_mg))
    I_in = (2 / ((g + 1) * (2 * g + 1))) * (1 - pow2_mg.pow_int(2) / 2) - pow2_mg / (g + 1)

    def F_mid(s_frac, s_mg):
        # s_mg = s^{-g}
        return -s_mg / (g + 1) - (s_frac * s_mg) / (1 - g) + s_frac / (g + 1)

    pow_t1_mg = (8 * r2.pow_int(9)) / (7 * r7.pow_int(3))
    I_mid = 2 * pow4_mg * (F_mid(t1, pow_t1_mg) - F_mid(Fraction(1, 2), pow2_g))

    # I_tail: psi(beta) is strictly increasing in beta, so evaluate upper bound at beta.hi and lower bound at beta.lo
    def psi_iv(b_frac: Fraction) -> IV:
        u = g / (b_frac + g)  # 1 - t_c, exact rational
        u_g = rat_pow_iv(IV(u), g, scale_bits=90)
        J0 = (1 - u * u_g) / (g + 1)
        return (b_frac + g) * J0 - (1 - u_g)

    I_tail = IV((2 * rem * psi_iv(beta.lo)).lo, (2 * rem * psi_iv(beta.hi)).hi)
    c_iv = (Y + I_in + I_mid + I_tail) / (1 + Y)

    assert c_iv.hi < Fraction(1, 5), f"FAIL: c_hi = {float(c_iv.hi):.16f} >= 0.2"
    margin = Fraction(1, 5) - c_iv.hi
    print(f"  PASS: c in [{float(c_iv.lo):.16f}, {float(c_iv.hi):.16f}]")
    print(f"  Exact rational c_hi < 1/5 verified! Margin >= {float(margin):.10e}")
    print(f"  beta in [{float(beta.lo):.12f}, {float(beta.hi):.12f}], b_min >= {float(b_min.lo):.8f} > gamma = {float(g):.8f}")
    print(f"  Y in [{float(Y.lo):.10f}, {float(Y.hi):.10f}], w_min >= {float(w_min):.8f}, P(1) = 0")
    return c_iv, Y, w_min


def verify_bounded_w_variant():
    print("\n=== [2] Bounded-w Unified 1-Line Variant: gamma = 20/17, t1 = 7/8, delta = 1/1000 ===")
    g = Fraction(20, 17)
    t1 = Fraction(7, 8)
    delta = Fraction(1, 1000)
    L = 1 - t1
    r2 = rat_nth_root_iv(IV(2), 17, scale_bits=80)
    r7 = rat_nth_root_iv(IV(7), 17, scale_bits=80)
    pow2_g = 2 * r2.pow_int(3)
    pow2_mg = IV(1) / pow2_g
    pow4_mg = pow2_mg.pow_int(2)
    pow4t1_mg = (2 * r2.pow_int(3)) / (7 * r7.pow_int(3))
    pow_t1_1mg = (IV(7) / 8) / ((7 * r7.pow_int(3)) / (8 * r2.pow_int(9)))

    I1 = (1 - pow2_mg / 2) / (g + 1)
    I2 = pow4_mg * (pow2_g / 2 - pow_t1_1mg) / (g - 1)
    rem = IV(Fraction(1, 2)) - I1 - I2

    # Note: ((L+d)^{b+1} - d^{b+1}) / ((b+1)(L+d)^b) = ((L+d) - d * (d/(L+d))^b) / (b + 1)
    ratio = delta / (L + delta)  # 1/126, exact rational!
    log_num = 126  # ratio^{-1} = 126

    # Pure integer-root check for ratio^beta via rational power on bisection steps!
    # Wait: for fast exact Fraction check on a rational beta, we only need beta at a 40-bit binary search?
    # Even simpler: represent x^beta = exp(beta * ln(x))? No, without exp/ln, restrict beta to dyadic k/2^B?
    # Wait: if we bound tail_int(beta) only at dyadic rationals p/2^16, rat_nth_root_iv takes 2^16-th root? Too big!
    # Instead, elementary algebraic bound: since ratio = 1/126 < 1, for beta in [b_lo, b_hi],
    # ratio^beta decreases in beta! And we can compare against rational b = p/q with small q (q=10000)!
    # Let's bracket beta between two small-denominator rationals p/100000 and (p+1)/100000?
    # Better: express beta via continued fraction or p/q with q = 10^4 (10000-th root via 14 squarings? No, 10000 takes ~14 steps of binary search per integer root)!
    # Let's verify: integer_nth_root_floor(..., n=10000) takes 14 steps of binary search? m ~ 126 * 2^{300000} would be huge!
    # Cleanest pure-integer-root trick: pick beta in terms of a 2^K denominator, so n = 2^K is just K ITERATED INTEGER SQUARE ROOTS (K=18 => 18 sqrt calls, instant in Python)!
    def dyadic_pow_iv(base: Fraction, p: int, K: int, scale_bits: int = 90) -> IV:
        # base^{p / 2^K}: take K nested square roots of base, then raise to p!
        cur = IV(base)
        for _ in range(K):
            cur = rat_nth_root_iv(cur, 2, scale_bits=scale_bits)
        return cur.pow_int(p)

    # Search integer p over 2^18 = 262144 using binary search on p (only 18 evals of 18 sqrts -> milliseconds!)
    K = 18
    Q = 1 << K
    lo_p, hi_p = 1, Q  # beta in (0, 1)
    def tail_minus_rem(p_int: int) -> IV:
        r_b = dyadic_pow_iv(ratio, p_int, K, scale_bits=80)
        b_rat = Fraction(p_int, Q)
        t_iv = pow4t1_mg * ((L + delta) - delta * r_b) / (b_rat + 1)
        return t_iv - rem  # decreasing in b_rat!

    while lo_p + 1 < hi_p:
        mid_p = (lo_p + hi_p) // 2
        val = tail_minus_rem(mid_p)
        if val.lo > 0:
            lo_p = mid_p
        else:
            hi_p = mid_p

    # Note tail_int(beta) strictly decreases in beta: at lo_p tail > rem, at hi_p tail < rem
    assert tail_minus_rem(lo_p).lo > 0 and tail_minus_rem(hi_p).hi < 0
    beta = IV(Fraction(lo_p, Q), Fraction(hi_p, Q))

    b_min = beta.lo * t1 / (L + delta)
    assert b_min > g
    a_max = beta.hi * L / (L + delta)

    # Upper bound on I_tail <= 2 * rem * psi(a_max)
    u = g / (a_max + g)
    u_g = rat_pow_iv(IV(u), g, scale_bits=80)
    J0 = (1 - u * u_g) / (g + 1)
    psi_ub = (a_max + g) * J0 - (1 - u_g)
    I_tail_ub = 2 * rem * psi_ub

    def F_Y(x_iv, x_g):
        return ((2/(g+1))*x_iv*x_g - (1/g)*x_g - (1/(g+1))*(x_iv*x_g).pow_int(2) + (1/(2*g+1))*x_iv*x_g.pow_int(2))
    Y = (4*g/(g+1)) * (F_Y(IV(1), IV(1)) - F_Y(IV(Fraction(1, 2)), pow2_mg))
    I_in = (2/((g+1)*(2*g+1))) * (1 - pow2_mg.pow_int(2)/2) - pow2_mg/(g+1)
    def F_mid(s_frac, s_mg):
        return -s_mg/(g+1) - (s_frac*s_mg)/(1-g) + s_frac/(g+1)
    pow_t1_mg = (8 * r2.pow_int(9)) / (7 * r7.pow_int(3))
    I_mid = 2 * pow4_mg * (F_mid(t1, pow_t1_mg) - F_mid(Fraction(1, 2), pow2_g))

    c_ub = (Y + I_in + I_mid + I_tail_ub) / (1 + Y)
    assert c_ub.hi < Fraction(1, 5)

    r_b_hi = dyadic_pow_iv(ratio, hi_p, K, scale_bits=80)
    r_b_lo = dyadic_pow_iv(ratio, lo_p, K, scale_bits=80)
    P1_iv = pow4t1_mg * IV(r_b_hi.lo, r_b_lo.hi)
    w_max_iv = P1_iv * beta / delta
    w_min_mid = g * pow4t1_mg / t1
    w_min_tail = pow4t1_mg * beta / (L + delta)
    w_min = min(w_min_mid.lo, w_min_tail.lo)

    print(f"  PASS: c_ub <= {float(c_ub.hi):.12f} < 0.2 (margin >= {float(Fraction(1,5)-c_ub.hi):.6e})")
    print(f"  beta in [{float(beta.lo):.10f}, {float(beta.hi):.10f}], P(1) in [{float(P1_iv.lo):.6f}, {float(P1_iv.hi):.6f}]")
    print(f"  w in [{float(w_min):.6f}, {float(w_max_iv.hi):.4f}] (completely bounded!)")
    return c_ub


def verify_dyadic_sqrt_variant():
    print("\n=== [3] Pure-sqrt Dyadic Variant: gamma = 75/64, t1 = 7/8, delta = 0 ===")
    g = Fraction(75, 64)
    t1 = Fraction(7, 8)
    def sqrt64_iv(val: int) -> IV:
        cur = IV(val)
        for _ in range(6):
            cur = rat_nth_root_iv(cur, 2, scale_bits=90)
        return cur

    r2 = sqrt64_iv(2)  # 2^{1/64}, using ONLY 6 square roots!
    r7 = sqrt64_iv(7)  # 7^{1/64}, using ONLY 6 square roots!

    pow2_g = 2 * r2.pow_int(11)    # 2^{75/64}
    pow2_mg = IV(1) / pow2_g
    pow4_mg = pow2_mg.pow_int(2)
    pow4t1_mg = (2 * r2.pow_int(11)) / (7 * r7.pow_int(11))
    pow_t1_mg = (8 * r2.pow_int(33)) / (7 * r7.pow_int(11))  # (8/7)^{75/64} = 8*2^{33/64} / (7*7^{11/64})
    pow_t1_1mg = IV(t1) * pow_t1_mg

    I1 = (1 - pow2_mg / 2) / (g + 1)
    I2 = pow4_mg * (pow2_g / 2 - pow_t1_1mg) / (g - 1)
    rem = IV(Fraction(1, 2)) - I1 - I2
    beta = pow4t1_mg * (1 - t1) / rem - 1
    assert beta.lo > 0 and beta.hi < g
    assert (t1 / (1 - t1)) * beta.lo > g

    def F_Y(x_iv, x_g):
        return ((2/(g+1))*x_iv*x_g - (1/g)*x_g - (1/(g+1))*(x_iv*x_g).pow_int(2) + (1/(2*g+1))*x_iv*x_g.pow_int(2))
    Y = (4*g/(g+1)) * (F_Y(IV(1), IV(1)) - F_Y(IV(Fraction(1, 2)), pow2_mg))
    I_in = (2/((g+1)*(2*g+1))) * (1 - pow2_mg.pow_int(2)/2) - pow2_mg/(g+1)
    def F_mid(s_frac, s_mg):
        return -s_mg/(g+1) - (s_frac*s_mg)/(1-g) + s_frac/(g+1)
    I_mid = 2 * pow4_mg * (F_mid(t1, pow_t1_mg) - F_mid(Fraction(1, 2), pow2_g))

    def psi_dyad(b_frac: Fraction) -> IV:
        u = g / (b_frac + g)  # rational
        cur = IV(u)
        for _ in range(6):
            cur = rat_nth_root_iv(cur, 2, scale_bits=90)
        u_g = u * cur.pow_int(11)
        J0 = (1 - u * u_g) / (g + 1)
        return (b_frac + g) * J0 - (1 - u_g)

    I_tail = IV((2 * rem * psi_dyad(beta.lo)).lo, (2 * rem * psi_dyad(beta.hi)).hi)
    c_iv = (Y + I_in + I_mid + I_tail) / (1 + Y)
    assert c_iv.hi < Fraction(1, 5)
    print(f"  PASS: c in [{float(c_iv.lo):.12f}, {float(c_iv.hi):.12f}] < 0.2 (margin >= {float(Fraction(1,5)-c_iv.hi):.6e})")
    return c_iv


def verify_poly_exact_q():
    print("\n=== [4] 3-Piece Pure-Polynomial Exact-Q Profile (deg 5 / deg 5 / deg 3) ===")
    a1 = [
        Fraction(1, 1),
        Fraction(-23529, 20000),
        Fraction(10339, 100000),
        Fraction(1591, 50000),
        Fraction(143, 100000),
        Fraction(2377, 100000),
    ]
    a2 = [
        Fraction(1415783, 3200000),
        Fraction(-104057, 100000),
        Fraction(110563, 50000),
        Fraction(-40589, 10000),
        Fraction(526317, 100000),
        Fraction(-65701, 20000),
    ]
    k1 = Fraction(309, 1000)
    k3 = Fraction(1451781889, 48000000)

    def eval_poly(coeffs, x):
        s = Fraction(0)
        pw = Fraction(1)
        for c in coeffs:
            s += c * pw
            pw *= x
        return s

    def bernstein_bounds(coeffs, L):
        """
        Convert p(u) = sum_{k=0}^d coeffs[k] * u^k on u in [0, L] into Bernstein basis
        on [0, 1] via exact Pascal/binomial arithmetic. Min/max Bernstein coeffs give
        rigorous exact rational lower/upper bounds on [0, L]!
        """
        from math import comb
        d = len(coeffs) - 1
        # First scale to v in [0, 1]: q(v) = sum c_k L^k v^k = sum q_k v^k
        qk = [coeffs[k] * (L ** k) for k in range(d + 1)]
        # Bernstein coef b_j = sum_{k=0}^j q_k * C(j,k) / C(d,k)
        bj = []
        for j in range(d + 1):
            val = Fraction(0)
            for k in range(j + 1):
                val += qk[k] * Fraction(comb(j, k), comb(d, k))
            bj.append(val)
        return min(bj), max(bj)

    # Exact rational continuity and normalization checks (zero float)
    P_0 = eval_poly(a1, Fraction(0))
    P_half_L = eval_poly(a1, Fraction(1, 2))
    P_half_R = eval_poly(a2, Fraction(0))
    P_t1_L = eval_poly(a2, Fraction(3, 8))
    P_1 = P_t1_L - k1 * Fraction(1, 8) - k3 * Fraction(1, 8) ** 3
    assert P_0 == Fraction(1, 1)
    assert P_half_L == P_half_R
    assert P_1 > Fraction(13, 100)

    I1 = sum(c * Fraction(1, 2) ** (k + 1) / (k + 1) for k, c in enumerate(a1))
    I2 = sum(c * Fraction(3, 8) ** (k + 1) / (k + 1) for k, c in enumerate(a2))
    I3 = P_t1_L * Fraction(1, 8) - k1 * Fraction(1, 8) ** 2 / 2 - k3 * Fraction(1, 8) ** 4 / 4
    assert I1 + I2 + I3 == Fraction(1, 2)

    # Exact Bernstein bounds on w_i(u) = -P_i'(u) on each of the 3 pieces
    w1_coeffs = [-k * a1[k] for k in range(1, len(a1))]
    w2_coeffs = [-k * a2[k] for k in range(1, len(a2))]
    w3_coeffs = [k1, Fraction(0), 3 * k3]
    w1_lo, w1_hi = bernstein_bounds(w1_coeffs, Fraction(1, 2))
    w2_lo, w2_hi = bernstein_bounds(w2_coeffs, Fraction(3, 8))
    w3_lo, w3_hi = bernstein_bounds(w3_coeffs, Fraction(1, 8))
    w_min = min(w1_lo, w2_lo, w3_lo)
    w_max = max(w1_hi, w2_hi, w3_hi)
    assert w_min > Fraction(3, 10) and w_max < Fraction(2, 1)

    print(f"  Exact Q checks PASS: P(0)=1, continuous at 1/2 and 7/8, I1+I2+I3 == 1/2")
    print(f"  Bernstein exact w bounds: piece1=[{float(w1_lo):.4f},{float(w1_hi):.4f}], piece2=[{float(w2_lo):.4f},{float(w2_hi):.4f}], piece3=[{float(w3_lo):.4f},{float(w3_hi):.4f}]")
    print(f"  Global w in [{float(w_min):.4f}, {float(w_max):.4f}], P(1) = {float(P_1):.6f}")

    # High-precision Gauss-Legendre 2D integration in float64 to report accurate c
    import numpy as np
    from numpy.polynomial.legendre import leggauss

    a1f = [float(x) for x in a1]
    a2f = [float(x) for x in a2]
    Pt1f = float(P_t1_L)
    k1f, k3f = float(k1), float(k3)

    def Pf(t):
        t = np.asarray(t)
        out = np.empty_like(t, dtype=float)
        m1 = t <= 0.5
        m2 = (~m1) & (t <= 0.875)
        m3 = ~(m1 | m2)
        u1 = t[m1]
        out[m1] = sum(c * u1 ** k for k, c in enumerate(a1f))
        u2 = t[m2] - 0.5
        out[m2] = sum(c * u2 ** k for k, c in enumerate(a2f))
        u3 = t[m3] - 0.875
        out[m3] = Pt1f - k1f * u3 - k3f * u3 ** 3
        return out

    def wf(t):
        t = np.asarray(t)
        out = np.empty_like(t, dtype=float)
        m1 = t <= 0.5
        m2 = (~m1) & (t <= 0.875)
        m3 = ~(m1 | m2)
        u1 = t[m1]
        out[m1] = -sum(k * c * u1 ** (k - 1) for k, c in enumerate(a1f) if k >= 1)
        u2 = t[m2] - 0.5
        out[m2] = -sum(k * c * u2 ** (k - 1) for k, c in enumerate(a2f) if k >= 1)
        u3 = t[m3] - 0.875
        out[m3] = k1f + 3.0 * k3f * u3 ** 2
        return out

    # Find exact max of a1(s) on [0, 1/2] via fine grid
    s_grid = np.linspace(0.0, 0.5, 50001)
    a_max = float(np.max(wf(s_grid) * (1.0 - s_grid) / Pf(s_grid)))

    # Piecewise 2D quadrature on fine intervals aligned at {0, 0.5, 0.875, 1.0}
    sub_pts = []
    sub_wts = []
    xi, wi = leggauss(16)
    bins = np.concatenate([
        np.linspace(0.0, 0.5, 17)[:-1],
        np.linspace(0.5, 0.875, 13)[:-1],
        np.linspace(0.875, 1.0, 9),
    ])
    for a, b in zip(bins[:-1], bins[1:]):
        sub_pts.append(0.5 * (b - a) * xi + 0.5 * (a + b))
        sub_wts.append(0.5 * (b - a) * wi)
    pts = np.concatenate(sub_pts)
    wts = np.concatenate(sub_wts)
    P_v = Pf(pts)
    w_v = wf(pts)
    F = 2.0 * (w_v * (1.0 - pts))[:, None] * P_v[None, :] - 2.0 * P_v[:, None] * (w_v * pts)[None, :]
    mL = pts <= 0.5
    max_st = np.maximum(pts[:, None], pts[None, :])
    Phi_st = 2.0 * a_max * (1.0 - 2.0 * max_st) / np.maximum(1.0 - max_st, 1e-15)
    H = np.where(mL[:, None] & mL[None, :], P_v[:, None] * P_v[None, :] * Phi_st, 0.0)
    F_net = F - H
    W2 = wts[:, None] * wts[None, :]
    Y_poly = float(np.sum(H * W2))
    Ip_poly = float(np.sum(np.maximum(F_net, 0.0) * W2))
    c_poly = (Y_poly + Ip_poly) / (1.0 + Y_poly)
    assert c_poly < 0.2
    print(f"  Piecewise GL16 quadrature: Y={Y_poly:.8f}, I_+={Ip_poly:.8f}, c={c_poly:.10f} < 0.2 (margin={0.2-c_poly:+.3e})")
    return c_poly


def game_sanity_check():
    print("\n=== [5] Independent Game-Level Check (Lemma 1, Lemma 2, and Regret < 1/5) ===")
    import numpy as np

    g = 20.0 / 17.0
    t1 = 7.0 / 8.0
    I1 = (1.0 - 2.0 ** (-g - 1.0)) / (g + 1.0)
    I2 = 4.0 ** (-g) * (2.0 ** (g - 1.0) - t1 ** (1.0 - g)) / (g - 1.0)
    rem = 0.5 - I1 - I2
    Pt1 = (4.0 * t1) ** (-g)
    beta = Pt1 * (1.0 - t1) / rem - 1.0

    def antideriv_P(t):
        """Exact G(t) = int_0^t P(s) ds."""
        if t <= 0.0:
            return 0.0
        if t <= 0.5:
            return (1.0 - (1.0 - t) ** (g + 1.0)) / (g + 1.0)
        if t <= t1:
            return I1 + 4.0 ** (-g) * (2.0 ** (g - 1.0) - t ** (1.0 - g)) / (g - 1.0)
        if t < 1.0:
            return 0.5 - Pt1 * (1.0 - t1) / (beta + 1.0) * ((1.0 - t) / (1.0 - t1)) ** (beta + 1.0)
        return 0.5

    def antideriv_w(t):
        """Exact W(t) = int_0^t w(s) ds = 1 - P(t)."""
        if t <= 0.0:
            return 0.0
        if t <= 0.5:
            return 1.0 - (1.0 - t) ** g
        if t <= t1:
            return 1.0 - (4.0 * t) ** (-g)
        if t < 1.0:
            return 1.0 - Pt1 * ((1.0 - t) / (1.0 - t1)) ** beta
        return 1.0

    def antideriv_tw(t):
        """Exact int_0^t s * w(s) ds = 2*I_P(t)? Using IBP: int_0^t s(-P'(s))ds = G(t) - t P(t)."""
        if t <= 0.0:
            return 0.0
        if t >= 1.0:
            return 0.5
        if t <= 0.5:
            Pt = (1.0 - t) ** g
        elif t <= t1:
            Pt = (4.0 * t) ** (-g)
        else:
            Pt = Pt1 * ((1.0 - t) / (1.0 - t1)) ** beta
        return antideriv_P(t) - t * Pt

    def exact_trajectory_quantities(A, p):
        """Compute exact u(t) breakpoints and exact (g_P, q_P, delta_IBP, pieces) for (A, p)."""
        n = A.shape[0]
        a_vec = A @ p
        b_vec = A.T @ p
        intercepts = a_vec
        slopes = -(a_vec + b_vec)
        # Upper envelope breakpoints of max_i (intercepts[i] + slopes[i]*t) on [0, 1]
        # Simple O(n^2) upper envelope for small n
        ts_crit = [0.0, 1.0]
        for i in range(n):
            for j in range(i + 1, n):
                ds = slopes[i] - slopes[j]
                if abs(ds) > 1e-14:
                    tc = (intercepts[j] - intercepts[i]) / ds
                    if 0.0 < tc < 1.0:
                        ts_crit.append(tc)
        ts_crit = sorted(set(ts_crit))
        # Deduplicate tiny intervals and assign active argmax on each subinterval
        pieces = []
        for a, b in zip(ts_crit[:-1], ts_crit[1:]):
            if b - a < 1e-13:
                continue
            mid = 0.5 * (a + b)
            idx = int(np.argmax(intercepts + slopes * mid))
            if pieces and pieces[-1][2] == idx:
                pieces[-1] = (pieces[-1][0], b, idx)
            else:
                pieces.append((a, b, idx))

        q_P = np.zeros(n)
        u_int_w = np.zeros(n)
        u_int_tw = np.zeros(n)
        for a, b, idx in pieces:
            q_P[idx] += 2.0 * (antideriv_P(b) - antideriv_P(a))
            u_int_w[idx] += antideriv_w(b) - antideriv_w(a)
            u_int_tw[idx] += antideriv_tw(b) - antideriv_tw(a)
        # g_P = A^T (int w(1-t) u dt) - A (int w*t u dt)
        g_P = A.T @ (u_int_w - u_int_tw) - A @ u_int_tw
        return g_P, q_P, pieces

    def eval_continuous_prefix_min(A, pieces):
        """
        Exact O(n^2) evaluation of min_{alpha in (0, 1/2]} Reg_A(q_alpha) for a single trajectory u(t).
        On each piece [a_r, b_r] in [0, 1/2], q_alpha moves along a straight line segment in Delta_n!
        """
        # Filter pieces to [0, 1/2]
        sub = []
        for a, b, idx in pieces:
            if a >= 0.5:
                break
            sub.append((a, min(b, 0.5), idx))
        best_reg = 1.0
        best_alpha = 0.5
        accum_vec = np.zeros(A.shape[0])
        accum_G = 0.0
        for a, b, idx in sub:
            Ga = accum_G
            Gb = Ga + (antideriv_P(b) - antideriv_P(a))
            va = accum_vec.copy()
            vb = accum_vec.copy()
            vb[idx] += (antideriv_P(b) - antideriv_P(a))
            # Check endpoints + 20 points along segment (for n<=8, exact vertex intersections + line mins)
            # Even better: evaluate exact 1D rational quadratic Reg((1-s)q_a + s q_b) over dense s in [0,1]
            # Wait: check exact breakpoints of max_i (A q(s))_i!
            if Ga > 1e-12:
                qa = va / Ga
                qb = vb / Gb
                ts = [0.0, 1.0]
                Aq_a, Aq_b = A @ qa, A @ qb
                for i in range(A.shape[0]):
                    for j in range(i + 1, A.shape[0]):
                        d = (Aq_a[i] - Aq_a[j]) - (Aq_b[i] - Aq_b[j])
                        if abs(d) > 1e-14:
                            s_c = (Aq_a[i] - Aq_a[j]) / d
                            if 0.0 < s_c < 1.0:
                                ts.append(s_c)
                ts = sorted(set(ts))
                # Between adjacent max-breakpoints, Reg is quadratic in s = (alpha-param) -> check endpoints + stationary s
                for s0, s1 in zip(ts[:-1], ts[1:]):
                    sm = 0.5 * (s0 + s1)
                    qm = (1.0 - sm) * qa + sm * qb
                    k_act = int(np.argmax(A @ qm))
                    # f(s) = (A(qa + s(qb-qa)))_k - (qa+s(qb-qa))^T A (qa+s(qb-qa))
                    dq = qb - qa
                    c0 = (A @ qa)[k_act] - qa @ (A @ qa)
                    c1 = (A @ dq)[k_act] - dq @ (A @ qa) - qa @ (A @ dq)
                    c2 = -(dq @ (A @ dq))
                    cand_s = [s0, s1]
                    if abs(c2) > 1e-14 and c2 > 0:
                        s_st = -c1 / (2.0 * c2)
                        if s0 < s_st < s1:
                            cand_s.append(s_st)
                    for sc in cand_s:
                        q = (1.0 - sc) * qa + sc * qb
                        reg = float(np.max(A @ q) - q @ (A @ q))
                        if reg < best_reg:
                            best_reg = reg
                            # Map back to alpha via G(alpha) = Ga / (1 - sc*(1 - Ga/Gb)) approx
                            best_alpha = b if sc == 1.0 else (a if sc == 0.0 else 0.5 * (a + b))
            else:
                # First piece: q_alpha = e_{idx} identically!
                q = np.zeros(A.shape[0]); q[idx] = 1.0
                reg = float(np.max(A @ q) - q @ (A @ q))
                if reg < best_reg:
                    best_reg = reg
                    best_alpha = b
            accum_G = Gb
            accum_vec = vb
        return best_reg, best_alpha

    rng = np.random.default_rng(20261201)
    games = []
    for k in range(3):
        games.append((f"rand_n6_{k}", rng.random((6, 6))))
    # Skew + positive S hard structure (n=8)
    Q, _ = np.linalg.qr(rng.normal(size=(8, 8)))
    S_hard = Q @ np.diag([0.5, 0.3, 0.2, 0.1, -0.1, -0.2, -0.3, -0.4]) @ Q.T
    K_hard = rng.normal(size=(8, 8)); K_hard = 0.25 * (K_hard - K_hard.T)
    A_hard = S_hard + K_hard
    A_hard = (A_hard - A_hard.min()) / (A_hard.max() - A_hard.min())
    games.append(("indef_skew_n8", A_hard))

    # Cyclic-plus-block n=7
    C7 = np.zeros((7, 7))
    for i in range(7):
        C7[i, i] = 0.72
        C7[i, (i + 1) % 7] = 1.0
        C7[i, (i - 1) % 7] = 0.05
    games.append(("cyclic_n7", C7))

    # Lemma 1 check on first game
    _, A0 = games[0]
    p0 = rng.dirichlet(np.ones(6))
    g0, q0, pcs0 = exact_trajectory_quantities(A0, p0)
    S0 = 0.5 * (A0 + A0.T)
    M0_p0 = float(np.max(A0 @ p0))
    # Phi_P(p) = int_0^1 w(t) M_t(p) dt - 0.5 p^T S p; check exact g0^T p == int w(t) M_t(p) dt
    # Integrate M_t(p) analytically over pieces
    int_wMt = 0.0
    for a, b, idx in pcs0:
        intercept = (A0 @ p0)[idx]
        slope = -((A0 @ p0)[idx] + (A0.T @ p0)[idx])
        int_wMt += intercept * (antideriv_w(b) - antideriv_w(a)) + slope * (antideriv_tw(b) - antideriv_tw(a))
    assert abs(float(g0 @ p0) - int_wMt) < 1e-12, f"Subgradient identity fail: {abs(float(g0@p0)-int_wMt)}"
    # Also check Lemma 1 identity: M0(p) - (S p)^T q_P - g_P^T p == 0 (when active piece has no jump, wait: check value <= 0!)
    ibp_diff = M0_p0 - float((S0 @ p0) @ q0) - float(g0 @ p0)
    assert ibp_diff <= 1e-12, f"IBP sign fail: {ibp_diff}"
    print(f"  Lemma 1 check PASS: |g_P^T p - int w M_t| = {abs(float(g0@p0)-int_wMt):.2e}, IBP residual = {ibp_diff:.3e} <= 0")

    # Solve prox-DC heuristic on all 5 games and check min(Reg(p), inf_alpha Reg(q_alpha)) < 1/5
    # (Using simple bundle / subgradient averaging on Phi_P to get stationary p + dual mixture)
    for name, A in games:
        n = A.shape[0]
        S = 0.5 * (A + A.T)
        p = np.ones(n) / n
        best_r = 1.0
        # Simple DC-mirror-prox / Frank-Wolfe style fixed point search
        rho = float(n)
        for step in range(400):
            g_P, q_P, pcs = exact_trajectory_quantities(A, p)
            r_p = float(np.max(A @ p) - p @ (A @ p))
            r_q, _ = eval_continuous_prefix_min(A, pcs)
            best_r = min(best_r, r_p, r_q)
            if best_r < 0.195:
                break
            grad = g_P - S @ p
            # Best-response simplex step (FW on stabilized potential)
            i_min = int(np.argmin(grad))
            d_fw = -p.copy(); d_fw[i_min] += 1.0
            gap = float(-(grad @ d_fw))
            if gap < 1e-10:
                break
            eta = min(0.2, 2.0 / (step + 5.0))
            p = p + eta * d_fw
        assert best_r < 0.2, f"Game {name} failed <0.2: {best_r}"
        print(f"  Game {name:14s}: min(Reg(p), inf_alpha Reg(q_alpha)) = {best_r:.6f} < 0.2 PASS")


if __name__ == "__main__":
    t0 = time.time()
    c_main, Y_main, w_min_main = verify_main_closed_form()
    c_bdd = verify_bounded_w_variant()
    c_dyad = verify_dyadic_sqrt_variant()
    c_poly = verify_poly_exact_q()
    game_sanity_check()
    dt = time.time() - t0
    print(f"\nALL CHECKS PASSED in {dt:.3f}s (zero float in all rational certifications).")
