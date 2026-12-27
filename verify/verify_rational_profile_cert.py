#!/usr/bin/env python3
"""100% ZERO-FLOAT exact rational verifier for continuous m=infinity C^1 piecewise-quadratic
H1 certificates (cont_inf_cert_verified.json).

Imports ONLY stdlib (json, sys, time, fractions.Fraction). NO numpy, NO float anywhere
in the verification logic!

Mathematical guarantee verified:
  1. Exact knots 0 = t_0 < t_1 < ... < t_M = 1.
  2. Continuous piecewise-linear w(t) = -P'(t) >= 0 on [0, 1] with node values w_0, ..., w_M >= 0,
     defining C^1 piecewise-quadratic non-increasing P(t) = P_M + int_t^1 w(u) du with P_M > 0.
  3. Exact balance identities (zero residual in Fraction):
       - P(0) = P_M + int_0^1 w(t) dt == 1
       - int_0^1 P(t) dt = P_M + int_0^1 t w(t) dt == 1/2
  4. K continuous piecewise-linear probability densities lam_k(t) >= 0 on [0, 1] with
     exact integral int_0^1 lam_k(t) dt == 1, and weights y_k >= 0, Y = sum_k y_k.
  5. On each rectangle [t_a, t_{a+1}] x [t_b, t_{b+1}], the exact continuous residual kernel
       F_{a,b}(s, t) = 2 w(s)(1 - s) P(t) - 2 P(s) w(t) t - sum_{k=1}^K y_k lam_k(s) lam_k(t)
     is an exact biquadratic polynomial (degree <= 2 in s, degree <= 2 in t).
     Representing F_{a,b} in the 3x3 tensor-product Bernstein basis B_i^2(u) B_j^2(v) >= 0 on [0,1]^2:
       - If all 9 Bernstein coeffs <= 0: int int F_+ == 0 (exact).
       - If all 9 Bernstein coeffs >= 0: int int F_+ == area * (1/9) sum_{i,j} b_{i,j} (exact).
       - Otherwise: exact de Casteljau 2x2 dyadic subdivision up to max_depth, and at leaves
         the convex-hull upper bound int int F_+ <= area * (1/9) sum_{i,j} max(b_{i,j}, 0)
         (rigorous because B_i^2(u) B_j^2(v) >= 0 and int_0^1 B_i^2(u) du = 1/3).
  6. Proves rigorously in exact Q:
       c_exact = (Y + I_ub) / (1 + Y) < 1/5.

Usage: python3 verify_cont_inf_cert.py cont_inf_cert_verified.json [max_depth=5]
"""
import json
import math
import sys
import time
from fractions import Fraction


def _reject_float(s):
    raise ValueError(f"Floating-point literal forbidden in zero-float certificate JSON: {s!r}")


def parse_frac(val):
    if isinstance(val, bool):
        raise TypeError(f"Unexpected bool in rational field: {val!r}")
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, str):
        if "." in val or "e" in val.lower():
            raise ValueError(f"Decimal/scientific literal forbidden in rational field: {val!r}")
        return Fraction(val)
    raise TypeError(f"Expected int or exact rational string, got {type(val).__name__}: {val!r}")


def split_1d_quad_int(b0, b1, b2):
    """Exact de Casteljau split of quadratic Bernstein (b0, b1, b2) scaled by 4 (keeps ints exact!).
    Left  = (4*b0, 2*(b0+b1), b0 + 2*b1 + b2)   [represents 4 * left_bern]
    Right = (b0 + 2*b1 + b2, 2*(b1+b2), 4*b2)   [represents 4 * right_bern]
    """
    m = b0 + 2 * b1 + b2
    return (4 * b0, 2 * (b0 + b1), m), (m, 2 * (b1 + b2), 4 * b2)


def split_2d_biquad_int(B):
    """Exact de Casteljau 2x2 split of 3x3 integer Bernstein patch B.
    Each returned sub-patch is scaled by 16 (4 in u, 4 in v).
    """
    # Split along u (rows)
    rowL = [None, None, None]
    rowR = [None, None, None]
    for j in range(3):
        L, R = split_1d_quad_int(B[0][j], B[1][j], B[2][j])
        rowL[j] = L
        rowR[j] = R
    # Transpose back to 3x3 for u-left and u-right
    UL = [[rowL[j][i] for j in range(3)] for i in range(3)]
    UR = [[rowR[j][i] for j in range(3)] for i in range(3)]

    # Split each along v (cols)
    def split_cols(M3):
        LL = [[0, 0, 0] for _ in range(3)]
        LR = [[0, 0, 0] for _ in range(3)]
        for i in range(3):
            L, R = split_1d_quad_int(M3[i][0], M3[i][1], M3[i][2])
            LL[i] = list(L)
            LR[i] = list(R)
        return LL, LR

    B00, B01 = split_cols(UL)
    B10, B11 = split_cols(UR)
    return (B00, B01, B10, B11)


def biquad_pos_integral_ub_int(B, depth, max_depth):
    """Given 3x3 integer Bernstein coeffs B on unit square [0, 1]^2, returns an exact
    integer numerator `num` such that:
      int_0^1 int_0^1 max(F(u,v), 0) du dv <= num / (9 * 64^max_depth)
    Wait: each subdivision splits area by 4 and scales B by 16, so sum of 4 sub-patches
    at level d+1 has denominator multiplied by 4 * 16 = 64!
    To keep a uniform denominator 9 * 64^max_depth, at depth `d` we multiply the
    9-coeff sum by 64^(max_depth - d).
    """
    bmin = B[0][0]
    bmax = B[0][0]
    s_all = 0
    for i in range(3):
        row = B[i]
        for j in range(3):
            v = row[j]
            if v < bmin:
                bmin = v
            if v > bmax:
                bmax = v
            s_all += v

    if bmax <= 0:
        return 0
    if bmin >= 0:
        return s_all << (6 * (max_depth - depth))
    if depth >= max_depth:
        s_pos = 0
        for i in range(3):
            row = B[i]
            for j in range(3):
                v = row[j]
                if v > 0:
                    s_pos += v
        return s_pos

    sub00, sub01, sub10, sub11 = split_2d_biquad_int(B)
    nd = depth + 1
    return (
        biquad_pos_integral_ub_int(sub00, nd, max_depth)
        + biquad_pos_integral_ub_int(sub01, nd, max_depth)
        + biquad_pos_integral_ub_int(sub10, nd, max_depth)
        + biquad_pos_integral_ub_int(sub11, nd, max_depth)
    )


def verify(path, max_depth=5):
    t0_wall = time.time()
    with open(path, "r") as f:
        cert = json.load(f, parse_float=_reject_float)
    assert cert["format"] == "cont_inf_c1_biquad_v1", f"Unknown format: {cert.get('format')}"
    M = int(cert["M"])
    K = int(cert["K"])

    # Parse exact Fractions
    D_T = int(cert["D_T"])
    t_int = [int(x) for x in cert["t_int"]]
    assert len(t_int) == M + 1
    assert t_int[0] == 0 and t_int[M] == D_T
    dt_int = [t_int[a + 1] - t_int[a] for a in range(M)]
    assert all(d > 0 for d in dt_int), "Knots must be strictly increasing"
    t = [Fraction(x, D_T) for x in t_int]
    dt = [Fraction(d, D_T) for d in dt_int]

    # Parse w(t) = -P'(t) >= 0 at nodes 0..M and P_M > 0
    w = [parse_frac(x) for x in cert["w_frac"]]
    assert len(w) == M + 1
    assert all(x >= 0 for x in w), "w(t) = -P'(t) must be nonnegative"
    PM = parse_frac(cert["P_M_frac"])
    assert PM >= 0, "P(1) = P_M must be nonnegative"

    # Exact basis integrals c0[j] = int phi_j(t) dt, c1[j] = int t * phi_j(t) dt
    c0 = [Fraction(0)] * (M + 1)
    c1 = [Fraction(0)] * (M + 1)
    for a in range(M):
        c0[a] += dt[a] / 2
        c0[a + 1] += dt[a] / 2
        c1[a] += dt[a] * (2 * t[a] + t[a + 1]) / 6
        c1[a + 1] += dt[a] * (t[a] + 2 * t[a + 1]) / 6

    # Check exact balance:
    #   P(0) = PM + int_0^1 w(t) dt == 1
    #   int_0^1 P(t) dt = PM + int_0^1 t w(t) dt == 1/2
    P0_val = PM + sum(c0[j] * w[j] for j in range(M + 1))
    assert P0_val == Fraction(1), f"P(0) residual: {P0_val - 1}"
    intP_val = PM + sum(c1[j] * w[j] for j in range(M + 1))
    assert intP_val == Fraction(1, 2), f"int P(t) dt residual: {intP_val - Fraction(1, 2)}"

    # Reconstruct exact P at knots
    P_knots = [Fraction(0)] * (M + 1)
    P_knots[M] = PM
    for a in range(M - 1, -1, -1):
        P_knots[a] = P_knots[a + 1] + dt[a] * (w[a] + w[a + 1]) / 2
    assert P_knots[0] == Fraction(1)
    assert all(P_knots[a] >= P_knots[a + 1] for a in range(M))

    # Parse candidate densities L[k][j] >= 0 and weights y[k] >= 0
    L = [[parse_frac(x) for x in row] for row in cert["L_frac"]]
    assert len(L) == K and all(len(row) == M + 1 for row in L)
    for k in range(K):
        assert all(x >= 0 for x in L[k]), f"Negative density in candidate {k}"
        norm_k = sum(c0[j] * L[k][j] for j in range(M + 1))
        assert norm_k == Fraction(1), f"Candidate {k} normalization residual: {norm_k - 1}"

    y = [parse_frac(x) for x in cert["y_frac"]]
    assert len(y) == K and all(v >= 0 for v in y)
    Y = sum(y, Fraction(0))

    t_struct = time.time() - t0_wall
    print(f"[A] EXACT STRUCTURE PASS (M={M}, K={K}, zero-float Fraction):")
    print(f"    P(0) == 1 (exact), int_0^1 P(t) dt == 1/2 (exact), P(1) = {float(PM):.8f}")
    print(f"    All {K} densities >= 0 and int_0^1 lam_k(t) dt == 1 (exact), Y = {float(Y):.8f}  ({t_struct:.2f}s)")

    # ---------------- (B) Exact integer Bernstein integration ----------------
    # Because w(s), P(s), lam_k(s) are all continuous across knots, F(s, t) is continuous
    # across knot lines and determined on every rectangle [t_a, t_{a+1}] x [t_b, t_{b+1}]
    # by its 3x3 values at the 2M+1 unique 1D grid points (knots + interval midpoints).
    U = 2 * M + 1
    L_u = [[Fraction(0)] * U for _ in range(K)]
    for k in range(K):
        for a in range(M):
            L_u[k][2 * a] = L[k][a]
            L_u[k][2 * a + 1] = (L[k][a] + L[k][a + 1]) / 2
        L_u[k][2 * M] = L[k][M]

    # Symmetric matrix S_u[p][q] = sum_k y_k * L_u[k][p] * L_u[k][q]
    S_u = [[Fraction(0)] * U for _ in range(U)]
    for k in range(K):
        yk = y[k]
        if yk == 0:
            continue
        Lk = L_u[k]
        ykLk = [yk * v for v in Lk]
        for p in range(U):
            yp = ykLk[p]
            if yp == 0:
                continue
            row = S_u[p]
            for q in range(p, U):
                val = yp * Lk[q]
                if val != 0:
                    row[q] += val
    for p in range(U):
        for q in range(p):
            S_u[p][q] = S_u[q][p]

    t_S = time.time() - t0_wall
    print(f"[B] Built exact rational S matrix on {U}x{U} grid ({t_S:.2f}s). Integrating {M}x{M} biquadratic cells...")

    # Precompute 1D K factors on the 2M+1 unique grid points!
    # Note: w(s), P(s), s are ALL continuous across knots, so K(s, t) is ALSO continuous across knots!
    # That means a1, a2, P are ALSO well-defined on the 2M+1 unique grid points!
    a1_u = [Fraction(0)] * U
    a2_u = [Fraction(0)] * U
    P_u = [Fraction(0)] * U
    for a in range(M):
        wa, wb = w[a], w[a + 1]
        ta, dta = t[a], dt[a]
        Pa = P_knots[a]
        for g in (0, 1):
            u = Fraction(g, 2)
            sv = ta + u * dta
            wv = wa + (wb - wa) * u
            Pv = Pa - dta * (wa * u + (wb - wa) * u * u / 2)
            idx = 2 * a + g
            a1_u[idx] = 2 * wv * (1 - sv)
            a2_u[idx] = 2 * wv * sv
            P_u[idx] = Pv
    # Last knot s = 1
    a1_u[2 * M] = Fraction(0)  # 2 * w[M] * (1 - 1) = 0
    a2_u[2 * M] = 2 * w[M]
    P_u[2 * M] = PM

    # Exact Bernstein integration over all M x M rectangles
    I_ub = Fraction(0)
    denom_shift = 9 * (64 ** max_depth)
    n_pos = 0
    n_neg = 0
    n_mix = 0

    for a in range(M):
        ia = 2 * a
        for b in range(M):
            ib = 2 * b
            # 3x3 values F[r][c] at (ia+r, ib+c)
            F3 = [[a1_u[ia + r] * P_u[ib + c] - P_u[ia + r] * a2_u[ib + c] - S_u[ia + r][ib + c]
                   for c in range(3)] for r in range(3)]

            # Convert 3x3 values to 3x3 Bernstein coefficients (exact Fraction):
            # 1D transform: [v0, vm, v1] -> [v0, 2*vm - (v0+v1)/2, v1]
            T = [[F3[0][c], 2 * F3[1][c] - (F3[0][c] + F3[2][c]) / 2, F3[2][c]] for c in range(3)]
            # T[c][r] -> now transform along c
            B_frac = [[T[0][r], 2 * T[1][r] - (T[0][r] + T[2][r]) / 2, T[2][r]] for r in range(3)]

            # Fast sign check before clearing denominator
            bmin = min(B_frac[r][c] for r in range(3) for c in range(3))
            bmax = max(B_frac[r][c] for r in range(3) for c in range(3))
            area = dt[a] * dt[b]

            if bmax <= 0:
                n_neg += 1
                continue
            if bmin >= 0:
                n_pos += 1
                I_ub += area * sum(B_frac[r][c] for r in range(3) for c in range(3)) / 9
                continue

            # Mixed sign rectangle -> clear denominator to exact int & run de Casteljau!
            n_mix += 1
            d_rect = 1
            for r in range(3):
                for c in range(3):
                    d_rect = math.lcm(d_rect, B_frac[r][c].denominator)
            B_int = [[int(B_frac[r][c] * d_rect) for c in range(3)] for r in range(3)]
            num_ub = biquad_pos_integral_ub_int(B_int, 0, max_depth)
            I_ub += area * Fraction(num_ub, d_rect * denom_shift)

    c_ub = (Y + I_ub) / (1 + Y)
    margin = Fraction(1, 5) - c_ub
    elapsed = time.time() - t0_wall
    print(f"[C] EXACT ZERO-FLOAT BERNSTEIN INTEGRAL (max_depth={max_depth}, {elapsed:.2f}s):")
    print(f"    Rectangles: {n_pos} all-pos (exact), {n_neg} all-neg (exact 0), {n_mix} mixed (de Casteljau depth {max_depth})")
    print(f"    I_ub    = {float(I_ub):.12f}")
    print(f"    c_exact <= {float(c_ub):.12f}")
    print(f"    1/5 - c = {float(margin):+.6e}  (exact sign: {'STRICTLY < 1/5 PASS!!' if c_ub < Fraction(1, 5) else 'FAIL (>= 1/5)'})")
    assert c_ub < Fraction(1, 5), f"FAILED: c_exact >= 1/5 ({float(c_ub):.12f})"
    return c_ub


if __name__ == "__main__":
    path = sys.argv[1]
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    verify(path, max_depth=depth)
