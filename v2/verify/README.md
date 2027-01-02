# Verification Suite for v2 (`< 1/6`, Astra)

Independent zero-float Python verification scripts (`fractions.Fraction` standard library only, zero external packages) checking every numerical certificate, algebraic identity, and discrete operator estimate in Astra's v2 manuscript *From Multiscale Prediction to Symmetric Equilibrium*.

## Scripts

1. **`verify_exact_cancellation_barrier.py`** (Theorem 5 & Appendix B)
   - Verifies $(3-\sqrt{5})/2 < 0.382$, exact polynomial derivative identities $f'(t) = \frac{1}{8}(2t-3)g(t)$, strict monotonicity $g'(t) < 0$ on $[0, 0.382]$, and 20-term Taylor rational enclosures at $t = 0.349, 0.350$ proving $0.167108 < \inf \rho(W) < 0.167109$.
   - Verifies Section 4.1's tangent-interpolation realization converges below $0.167109$.

2. **`verify_rank2_cert.py`** (Sections 5–6, Proposition 7, Appendix B)
   - Verifies all exact rational parameters ($T = 69/200$, $v = 3/10$, $a$, $M$, $d$), convexity $(1-d)(1/4-M) > 2dM$, all 17 knots, break-point one-sided limits at $h = d$, strict tangent ordering, exact rational row-stochastic endpoint matrix $W(0)$, matrix identity $H = DW - W^\top DW$, and $N = 10^{12}$ integer square-root bracketing proving:

     $$0.166551857 < \rho(W) < 0.166551858 < 1/6.$$

3. **`verify_multiscale_algorithm.py`** (Lemma 3, Appendix A, Theorem 1)
   - Verifies $20 + 14\sqrt{2} < 40$ ($392 < 400$), exact $L^2$ contraction and weak-$`L^1`$ tail of $V = S/40$ across random dyadic streams, exact equality of Lemma 3's coarser-scale collapse identity for biaffine games, the $3m/K^2$ rounding perturbation bound, and end-to-end execution of the deterministic causal multiscale algorithm on concrete symmetric games.

## Run

```bash
python3 verify_exact_cancellation_barrier.py
python3 verify_rank2_cert.py
python3 verify_multiscale_algorithm.py
```
