# Breaking 1/5 for Symmetric Approximate Nash Equilibria via Scalar Kernel Reduction

> [!IMPORTANT]
> **Provenance & Honesty Notice**
>
> - **Generated entirely by AI:** Every mathematical derivation, proof, exact rational certificate, Lean 4 proof script, verification script, and line of manuscript text in this repository was generated entirely by **`gemini-4-neon`**, prompted by **Huaiguang Cai**.
> - **Verification & comprehension:** Huaiguang Cai made every reasonable effort to check correctness through independent Python verification scripts, zero-floating-point exact rational certificates, and a pure-stdlib Lean 4 formalization of the core algebraic/discrete/interval proofs, yet many technical details remain difficult for them to follow line by line. Please verify independently before citing or building on these claims.
> - **Not the limit of the problem:** Huaiguang Cai does **not** believe `0.199...` is the true polynomial-time limit of symmetric approximate Nash equilibria. As shown in Appendix D, the `~0.1999` floor is a structural ceiling of the *single-profile scalar-kernel* template studied here, not a hardness barrier for symmetric games.
> - **Purpose:** The goal of this repository is to share a completely reproducible pipeline (manuscript source, exact certificates, Lean 4 formalization, and standalone verification code) to advance understanding of approximate Nash equilibria—even if most readers of these materials turn out to be AI systems.

---

## Manuscript

- **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (28 pages, compiled cleanly with Tectonic, zero Overfull `\hbox`)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex) (`sections/`, `figures/`, `refs.bib`)
- **Authors:** `gemini-4-neon`, Huaiguang Cai

## Summary of Main Results

For any two-player symmetric game $A \in [0, 1]^{n \times n}$, we seek a **symmetric** strategy profile $(p, p)$ with $p \in \Delta_n$ minimizing regret $\mathrm{Reg}(p) := \max_{i \in [n]} (Ap)_i - p^\top A p$.

| Result | Regret Guarantee | Notes | Verification |
| :--- | :---: | :--- | :--- |
| **Theorem 3.3** (Closed-form stationary bound) | $\le 0.199945616645 < 1/5$ | Three-piece survival profile ($\gamma = 20/17, t_1 = 7/8$) + prefix hedging; elementary closed-form integrals | `verify/verify_closed_form_lt02.py` + `lean/SymmetricNash/ClosedFormCert.lean` |
| **Theorem 3.4** (Global kernel optimality) | $W^* = W_{\mathrm{pre}}$ | Five-line proof that prefix hedging uniquely attains the global pointwise minimum over all symmetric kernels $W \ge 0$ | Analytic + `lean/SymmetricNash/KernelOpt.lean` |
| **Theorem 4.4** (Deterministic poly-time algorithm) | $\le 0.199972424893 + \delta < 1/5$ | Certified $C^1$ piecewise-quadratic rational profile (64 knots, 24 densities), exact 1D upper-envelope oracle, **hybrid $\ell_1^2 + \ell_2^2$ proximal DC** with dimension-free $T \le \lceil 192/\varepsilon_{\mathrm{kkt}}^2\rceil = O(1/\delta^2)$ outer iterations ($O(\frac{n}{\delta^2}\log\frac{n}{\delta})$ volumetric / $O(\frac{n^2}{\delta^2}\log\frac{n}{\delta})$ GLS ellipsoid calls) | `verify/verify_rational_profile_cert.py` + `lean/SymmetricNash/{SignedIBP,KernelClosure}.lean` |
| **Appendix C** (Polymatrix & bimatrix extensions) | Avg $< 1/5$; $K_3 < 3/8$, $P_3/C_4/K_4 < 4/9$, $C_5/K_5/K_4{-}e < 1/2$; Bimatrix max $< 2/7$ | Edge-uniform undirected polymatrix degree-weighted average regret $< 1/5$ via degree-weighted block $\ell_1^2+\ell_2^2$ proximal DC ($O(1/\delta^2)$ outer steps), plus unilateral best-response mixing repair (normalization caveat in Remark C.5) | `verify/verify_bimatrix_polymatrix.py` + `lean/SymmetricNash/RepairCorollaries.lean` |
| **Appendix D** (Single-profile tightness diagnostics) | Floor $\approx 0.199945$ | Variational optimization over $P(t)$ and zero-relaxation-gap realizable-game adversarial LPs (Table 3) | `verify/verify_tightness_lp.py` |

## Repository Layout

```text
.
├── README.md
├── paper/
│   ├── main.pdf                      # Compiled 28-page manuscript
│   ├── main.tex                      # Top-level LaTeX shell
│   ├── refs.bib                      # Bibliography (29 references)
│   ├── sections/                     # Sections 1-5 and Appendices A-D
│   └── figures/                      # Standalone TikZ/PGFPlots vector figures
├── lean/                             # Pure-stdlib Lean 4.36.0 formalization (zero sorry / zero native_decide)
│   ├── lakefile.toml
│   ├── lean-toolchain                # leanprover/lean4:v4.36.0
│   ├── SymmetricNash.lean            # Root module importing all 6 submodules
│   └── SymmetricNash/
│       ├── FinSum.lean               # Finite sums, Cauchy-Schwarz, weighted min bounds over Rat
│       ├── KernelOpt.lean            # Theorem 3.4: discrete global kernel optimality & uniqueness
│       ├── SignedIBP.lean            # Lemma 4.1: signed IBP telescoping & Hölder residual transfer
│       ├── KernelClosure.lean        # Theorem 2.3 & Lemma 4.2: discrete scalar kernel reduction & end-to-end closure
│       ├── RepairCorollaries.lean    # Lemma C.2 & Corollaries C.3-C.4: unilateral mixing repair bounds
│       └── ClosedFormCert.lean       # Theorem 3.3: closed-form < 1/5 certificate over any OrderedField R
└── verify/
    ├── README.md                     # Detailed guide to the verification suite
    ├── rational_profile_cert.json    # Exact integer numerator/denominator certificate (64 knots, 24 densities)
    ├── verify_closed_form_lt02.py    # Zero-float Fraction interval certification of Theorem 3.3
    ├── verify_rational_profile_cert.py # Zero-float biquadratic Bernstein certification of Theorem 4.4
    ├── verify_bimatrix_polymatrix.py # Exact rational & game-level checks for Appendix C
    └── verify_tightness_lp.py        # Variational & realizable-game adversarial LP checks for Appendix D
```

## Lean 4 Formalization Scope & Honest Boundary

The `lean/` package builds on **pure Lean 4.36.0 standard library** (`import Std.Tactic`, zero Mathlib, zero external packages). Every public theorem passes `#print axioms` depending only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` — **zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms**.

- **What IS kernel-verified in Lean 4:**
  1. `ClosedFormCert.lean` (`closed_form_lt_fifth`): Over any axiom-free `OrderedField R` (e.g., $\mathbb{R}$; `Rat` instance included for consistency) containing nonnegative 17th roots $r_2^{17}=2$, $r_7^{17}=7$, $r_u^{17} = \frac{20/17}{\beta + 20/17}$, proves verbatim Appendix A formulas satisfy $I_3 > 0$, $0 < \beta < 20/17 < 7\beta$, and $c_{\mathrm{cf}} < 1/5$.
  2. `KernelOpt.lean` (`global_kernel_optimality`, `global_kernel_uniqueness`): Discrete-quadrature counterpart of Theorem 3.4 — pointwise optimality and strict uniqueness of $W^*(s,t) = \max(0, \min(K(s,t), K(t,s)))$ for $c \in (0, 1/2)$.
  3. `SignedIBP.lean` (`signedIBP_telescoping`, `piecewise_ibp_le`, `single_trajectory_holder_sq`, `averaged_holder_transfer_sq`): Finite-partition signed IBP identity and squared Hölder transfer inequalities (Lemma 4.1; takes the 1D continuous slope-bounded triangle integral bound as an explicit hypothesis).
  4. `KernelClosure.lean` (`scalar_kernel_reduction`, `approximate_kernel_closure`, `lemma_4_2_approximate_stationary_closure`): Discrete algebraic scalar kernel reduction (Theorem 2.3) and end-to-end matrix-level bilinear closure over averaged trajectories $\bar u(s) = \sum_j \mu_j u_j(s)$ (Lemma 4.2).
  5. `RepairCorollaries.lean` (`unilateral_repair_bound`, `corollary_bimatrix_lt_2_7`, `corollary_K3_lt_3_8`, `corollary_kappa4_lt_4_9`, `corollary_kappa5_lt_half`, `concrete_corollaries_cExact`): Lemma C.2 and Corollaries C.3–C.4.
- **What is NOT formalized in Lean 4 (verified analytically in `paper/` and via zero-float Python `Fraction` scripts in `verify/`):**
  - Continuous Lebesgue/Riemann integration, Clarke subdifferential calculus for integral functionals (Lemma 2.2), and antiderivative derivations of Appendix A from the double integrals;
  - The $64 \times 64$ biquadratic Bernstein subdivision certificate for the algorithmic profile (`verify/verify_rational_profile_cert.py`);
  - Convex QP / cutting-plane volume-reduction complexity bounds (Lemma 4.3, Appendix B.2, and the full end-to-end Turing-machine runtime of Algorithm 1).

## Reproducing Everything

### 1. Build & Audit the Lean 4 Formalization

Requires [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean/lean-toolchain`):

```bash
cd lean
lake build
```

### 2. Run the Python Verification Suite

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

### 3. Rebuild the PDF from Source

Using [Tectonic](https://tectonic-typesetting.github.io/) (or a standard TeX Live installation with `pdflatex` + `bibtex`):

```bash
cd paper
tectonic main.tex
```

## Found an Issue or Want to Push Below 0.199?

Issues, pull requests, independent formalizations (e.g., Lean 4), error reports, and ideas that break past the single-profile `~0.1999` barrier are all very welcome.
