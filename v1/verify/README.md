# Verification Suite

Standalone Python scripts reproducing every theorem constant, exact rational certificate, active-set sweep proof, game-level experiment, and tightness linear program in `../paper/main.tex` (`../paper/main.pdf`).

## Scripts

1. **`verify_closed_form_lt02.py`** (stdlib `fractions.Fraction` only for interval certification; `numpy` for game-level tests)
   - Certifies Theorem 3.3 (closed-form three-piece profile at $\gamma = 20/17, t_1 = 7/8$: $c_{\mathrm{cf}} \in [0.1999456166445388, 0.1999456166445388] < 1/5$).
   - Also verifies a bounded-density variant ($\delta = 1/1000$, $c \le 0.199966642449$), a dyadic-exponent variant ($\gamma = 75/64$, $c \le 0.199983707586$), and five game-level checks.

2. **`verify_poly_profile_cert.py`** (stdlib `fractions.Fraction` only; zero floating-point arithmetic; zero external data files)
   - Certifies the unified 3-piece exact rational polynomial profile (degrees $6, 7, 8$ on $[0, 1/2], [1/2, 7/8], [7/8, 1]$, 24 exact rational coefficients) used in Theorems 4.4 and C.1 via 10 elementary 1D Bernstein checks ($`K = (2, 4, 8)`$) and exact polynomial majorant integration:

     $$c_{\mathrm{poly}} = 0.199971104918378\ldots < 0.19997111 < \frac{1}{5}, \qquad \frac{1}{5} - c_{\mathrm{poly}} > 2.8895 \times 10^{-5}.$$

   - Also checks the uniform-grid prefix discretization sandwich $Y_{\mathrm{disc}}(K) \le Y_{\mathrm{cont}} \le Y_{\mathrm{upper}}(K)$ and $Y_{\mathrm{upper}}(K) - Y_{\mathrm{disc}}(K) \le \gamma_0 / K$.

3. **`verify_active_set_sweep.py`** (stdlib `fractions.Fraction` only; zero floating-point arithmetic)
   - Exact rational reference implementation of the parametric active-set sweep (Appendix B.2), exact polynomial integration against the 3-piece profile (zero Simpson error), exact IBP identity (`residual == 0`), discrete prefix bilinear kernel inequality, non-compounding breakpoint bit-length bounds, and end-to-end grid-rounded smoothed Frank–Wolfe execution.
   - Includes an adversarial 6-way simultaneous degeneracy stress test (simultaneous pair leaves, simultaneous pair entries, boundary bounce, and exact slope tie at $t = 1/3$) verifying strict slope increase $`\sigma^*(\tau_{r+1}) > \sigma^*(\tau_r)`$, strict 3-state potential decrease $\Psi(r) \le \Psi(r-1) - 1$, and $R \le 2n - 1$.

4. **`verify_bimatrix_polymatrix.py`** (`numpy`, `scipy`)
   - Exact rational certification of Corollaries C.3 and C.4 (general bimatrix $< 2/7$; edge-uniform polymatrix $K_3 < 3/8$, $P_3 / C_4 / K_4 < 4/9$, $C_5 / K_5 / K_4-e < 1/2$) for both the closed-form profile and the unified 3-piece polynomial profile.
   - End-to-end game-level verification on 16 bimatrix games and 6 polymatrix topologies.

5. **`verify_tightness_lp.py`** (`numpy`, `scipy`)
   - Reproduces Appendix D and Table 3: continuous two-parameter optimization ($c^* = 0.199945385358$), exponential profile ($2e^{-2}$ and pointwise-hedged $0.21301396$), discrete node convergence ($L = 16, 32, 48, 64$), and zero-relaxation-gap realizable-game LPs with minimax/maximin dual pairs (`MM`), skew-symmetric zero-sum strategies (`ZS`), and 20 anchored strategy-mixing LPs (`SM`).

## Run All Checks

```bash
python3 verify_closed_form_lt02.py
python3 verify_poly_profile_cert.py
python3 verify_active_set_sweep.py
python3 verify_bimatrix_polymatrix.py
python3 verify_tightness_lp.py
```
