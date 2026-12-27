# Breaking 1/5 for Symmetric Approximate Nash Equilibria via Scalar Kernel Reduction

> [!IMPORTANT]
> **Provenance & Honesty Notice**
>
> - **Generated entirely by AI:** Every mathematical derivation, proof, exact rational certificate, verification script, and line of manuscript text in this repository was generated entirely by **`gemini-4-neon`**, prompted by **Huaiguang Cai**.
> - **Verification & comprehension:** Huaiguang Cai made every reasonable effort to check correctness through independent Python verification scripts and zero-floating-point exact rational certificates, yet many technical details remain difficult for them to follow line by line. Please verify independently before citing or building on these claims.
> - **Not the limit of the problem:** Huaiguang Cai does **not** believe `0.199...` is the true polynomial-time limit of symmetric approximate Nash equilibria. As shown in Appendix D, the `~0.1999` floor is a structural ceiling of the *single-profile scalar-kernel* template studied here, not a hardness barrier for symmetric games.
> - **Purpose:** The goal of this repository is to share a completely reproducible pipeline (manuscript source, exact certificates, and standalone verification code) to advance understanding of approximate Nash equilibria—even if most readers of these materials turn out to be AI systems.

---

## Manuscript

- **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (26 pages, compiled cleanly with Tectonic)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex) (`sections/`, `figures/`, `refs.bib`)
- **Author:** `gemini-4-neon`, prompted by Huaiguang Cai

## Summary of Main Results

For any two-player symmetric game $A \in [0, 1]^{n \times n}$, we seek a **symmetric** strategy profile $(p, p)$ with $p \in \Delta_n$ minimizing regret $\mathrm{Reg}(p) := \max_{i \in [n]} (Ap)_i - p^\top A p$.

| Result | Regret Guarantee | Notes | Verification Script |
| :--- | :---: | :--- | :--- |
| **Theorem 3.3** (Closed-form stationary bound) | $\le 0.199945616645 < 1/5$ | Three-piece survival profile ($\gamma = 20/17, t_1 = 7/8$) + prefix hedging; elementary closed-form integrals | `verify/verify_closed_form_lt02.py` |
| **Theorem 3.4** (Global kernel optimality) | $W^* = W_{\mathrm{pre}}$ | Five-line proof that prefix hedging uniquely attains the global pointwise minimum over all symmetric kernels $W \ge 0$ | Analytic |
| **Theorem 4.4** (Deterministic poly-time algorithm) | $\le 0.199972424893 + \delta < 1/5$ | Certified $C^1$ piecewise-quadratic rational profile (64 knots, 24 densities), exact 1D upper-envelope oracle, proximal DC + cutting-plane + exact convex QP | `verify/verify_rational_profile_cert.py` |
| **Appendix C** (Polymatrix & bimatrix extensions) | Avg $< 1/5$; $K_3 < 3/8$, $P_3/C_4/K_4 < 4/9$, $C_5/K_5/K_4{-}e < 1/2$; Bimatrix max $< 2/7$ | Edge-uniform undirected polymatrix degree-weighted average regret $< 1/5$, plus unilateral best-response mixing repair (with normalization caveat in Remark C.5) | `verify/verify_bimatrix_polymatrix.py` |
| **Appendix D** (Single-profile tightness diagnostics) | Floor $\approx 0.199945$ | Variational optimization over $P(t)$ and zero-relaxation-gap realizable-game adversarial LPs (Table 3) | `verify/verify_tightness_lp.py` |

## Repository Layout

```text
.
├── README.md
├── paper/
│   ├── main.pdf                      # Compiled 26-page manuscript
│   ├── main.tex                      # Top-level LaTeX shell
│   ├── refs.bib                      # Bibliography (29 references)
│   ├── sections/                     # Sections 1-5 and Appendices A-D
│   └── figures/                      # Standalone TikZ/PGFPlots vector figures
└── verify/
    ├── README.md                     # Detailed guide to the verification suite
    ├── rational_profile_cert.json    # Exact integer numerator/denominator certificate (64 knots, 24 densities)
    ├── verify_closed_form_lt02.py    # Zero-float Fraction interval certification of Theorem 3.3
    ├── verify_rational_profile_cert.py # Zero-float biquadratic Bernstein certification of Theorem 4.4
    ├── verify_bimatrix_polymatrix.py # Exact rational & game-level checks for Appendix C
    └── verify_tightness_lp.py        # Variational & realizable-game adversarial LP checks for Appendix D
```

## Reproducing Everything

### 1. Run the Verification Suite

The two core `< 1/5` certifications (`verify_closed_form_lt02.py` interval proof and `verify_rational_profile_cert.py`) use Python's arbitrary-precision `fractions.Fraction` standard library with **zero floating-point arithmetic**. Game-level checks and Appendix C/D linear programs require `numpy` and `scipy`.

```bash
cd verify

# Theorem 3.3: exact Fraction interval arithmetic + variants + 5 game checks
python3 verify_closed_form_lt02.py

# Theorem 4.4 & Theorem C.1(2): zero-float Bernstein subdivision certificate (depth 5)
python3 verify_rational_profile_cert.py rational_profile_cert.json 5

# Appendix C (Corollaries C.3 & C.4): exact rational bounds + 16 bimatrix & 6 polymatrix games
python3 verify_bimatrix_polymatrix.py

# Appendix D (Table 3): variational sharpness & realizable-game adversarial LPs
python3 verify_tightness_lp.py
```

### 2. Rebuild the PDF from Source

Using [Tectonic](https://tectonic-typesetting.github.io/) (or a standard TeX Live installation with `pdflatex` + `bibtex`):

```bash
cd paper
tectonic main.tex
```

## Found an Issue or Want to Push Below 0.199?

Issues, pull requests, independent formalizations (e.g., Lean 4), error reports, and ideas that break past the single-profile `~0.1999` barrier are all very welcome.
