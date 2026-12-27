# Verification Suite

Standalone Python scripts reproducing every theorem constant, exact rational certificate, game-level experiment, and tightness linear program in `../paper/main.tex` (`../paper/main.pdf`).

## Scripts

1. **`verify_closed_form_lt02.py`** (stdlib `fractions.Fraction` only for interval certification; `numpy` for game-level tests)
   - Certifies Theorem 3.3 (closed-form three-piece profile at $\gamma = 20/17, t_1 = 7/8$: $c_{\mathrm{cf}} \in [0.1999456166445388, 0.1999456166445388] < 1/5$).
   - Also verifies a bounded-density variant ($\delta = 1/1000$, $c \le 0.199966642449$), a dyadic-exponent variant ($\gamma = 75/64$, $c \le 0.199983707586$), an alternative three-piece pure-polynomial rational profile (degrees $5, 5, 3$; GL16 quadrature $c \approx 0.19998873 < 1/5$), and five game-level checks.

2. **`verify_rational_profile_cert.py`** + **`rational_profile_cert.json`** (stdlib `fractions.Fraction` only; zero floating-point arithmetic in verification)
   - Certifies the $C^1$ piecewise-quadratic rational profile ($64$ knots, $24$ piecewise-linear densities) used in Theorems 4.4 and C.1 via exact biquadratic Bernstein subdivision (depth $5$ across all $64 \times 64$ cells): $c_{\mathrm{exact}} \le 0.199972424893 < 1/5$, $w_{\min} = 0.31195481 > 0$.

3. **`verify_bimatrix_polymatrix.py`** (`numpy`, `scipy`)
   - Exact rational certification of Corollaries C.3 and C.4 (general bimatrix $< 2/7$; edge-uniform polymatrix $K_3 < 3/8$, $P_3 / C_4 / K_4 < 4/9$, $C_5 / K_5 / K_4-e < 1/2$).
   - End-to-end game-level verification on 16 bimatrix games and 6 polymatrix topologies.

4. **`verify_tightness_lp.py`** (`numpy`, `scipy`)
   - Reproduces Appendix D and Table 3: continuous two-parameter optimization ($c^* = 0.199945385358$), exponential profile ($2e^{-2}$ and pointwise-hedged $0.21301396$), discrete node convergence ($L = 16, 32, 48, 64$), and zero-relaxation-gap realizable-game LPs with minimax/maximin dual pairs (`MM`), skew-symmetric zero-sum strategies (`ZS`), and 20 anchored strategy-mixing LPs (`SM`).

## Run All Checks

```bash
python3 verify_closed_form_lt02.py
python3 verify_rational_profile_cert.py rational_profile_cert.json 5
python3 verify_bimatrix_polymatrix.py
python3 verify_tightness_lp.py
```
