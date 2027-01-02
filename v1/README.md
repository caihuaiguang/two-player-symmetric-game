# Breaking 1/5 for Symmetric Approximate Nash Equilibria

> [!IMPORTANT]
> **Provenance & Honesty Notice**
>
> - **Generated entirely by AI:** Every mathematical derivation, proof, exact rational certificate, Lean 4 proof script, verification script, and line of manuscript text in this repository was generated entirely by **`gemini-4-neon`**.
> - **Verification & comprehension:** I made every reasonable effort to check correctness through independent zero-float Python verification scripts and an unconditional pure-stdlib Lean 4 formalization of the executable `< 1/5` solver, yet many technical details remain difficult for me to follow line by line. Please verify independently before citing or building on these claims.
> - **Not the limit of the problem:** I do **not** believe `0.199...` is the true polynomial-time limit of symmetric approximate Nash equilibria. Numerical experiments and finite-discretization LP diagnostics in Appendix D suggest (as an empirical conjecture rather than a proved lower bound) that `~0.1999` is a floor of the *single-profile scalar-kernel* template studied here, not a hardness barrier for symmetric games.
> - **Purpose:** The goal of this repository is to share a completely reproducible pipeline (manuscript source, self-contained 24-coefficient rational certificate, unconditional Lean 4 formalization, and standalone verification code) to advance understanding of approximate Nash equilibria—even if most readers of these materials turn out to be AI systems.

---

## 1. The Problem & Setting

**Input.** A finite two-player **symmetric** game specified by a single payoff matrix $A \in [0, 1]^{n \times n}$ with rational entries. When the row player plays a mixed strategy $p \in \Delta_n$ and the column player plays $q \in \Delta_n$, the row player gets payoff $p^\top A q$ and the column player gets payoff $q^\top A p$.

**Goal.** Compute in **deterministic polynomial time** a **symmetric** strategy profile $(p, p)$—meaning both players use the *same* mixed strategy $p \in \Delta_n$—whose additive unilateral regret is as small as possible:

```math
\mathrm{Reg}(p) := \max_{i \in [n]} (Ap)_i - p^\top A p \in [0, 1].
```

A strategy $p$ with $\mathrm{Reg}(p) \le \varepsilon$ is called a **symmetric $\varepsilon$-approximate Nash equilibrium**: neither player can gain more than $\varepsilon$ by unilaterally switching to any other action.

**Why symmetric equilibria do not follow automatically from general bimatrix algorithms.** Every symmetric game $(A, A^\top)$ is a special case of a bimatrix game, so general bimatrix algorithms can compute an *asymmetric* approximate equilibrium $(x, y) \in \Delta_n \times \Delta_n$ (reaching $1/5$ in recent work, with unreviewed December 2026 preprints exploring below $1/5$). Requiring a *symmetric* profile restricts the output space to the diagonal $`\{(p, p) : p \in \Delta_n\}`$, and naively symmetrizing an asymmetric equilibrium can destroy its regret guarantee. For example, in the $3 \times 3$ symmetric game

```math
A = \begin{pmatrix}
0 & 1 & 0 \\
1 & 0 & 0 \\
1 & 1 & 0
\end{pmatrix},
```

the asymmetric pair $(e_1, e_2)$ is an exact Nash equilibrium (both players get payoff $1$, regret $0$), yet every convex mixture $p = \lambda e_1 + (1-\lambda)e_2$ suffers $\mathrm{Reg}(p) = 1 - 2\lambda(1-\lambda) \ge 1/2$ (even though the game also admits a symmetric equilibrium $(e_3, e_3)$ with payoff $0$). Thus black-box symmetrization of general bimatrix outputs fails, and symmetric guarantees must be constructed directly on the diagonal.

**Prior state of the art for symmetric games.** For over a decade the best polynomial-time bound for symmetric approximate Nash equilibria was $1/3 + \delta$ ([Kontogiannis & Spirakis, 2011](https://doi.org/10.1007/978-3-642-20662-7_1)), recently improved to $1 - 1/\sqrt{2} + \delta \approx 0.2929 + \delta$ via a symmetric Repair-LP method ([Soleymani, Jaillet, & Farina, 2026](https://arxiv.org/abs/2610.25524))—a constant shown to be tight for their Repair-LP template ([Wang, 2026](https://doi.org/10.5281/zenodo.24934657)).

**What this work achieves.** We break the $1/5$ barrier with a deterministic exact-rational polynomial-time algorithm: for every rational $\delta \gt 0$, it computes a rational symmetric strategy $p \in \Delta_n$ satisfying

```math
\mathrm{Reg}(p) \lt 0.19997111 + \delta.
```

Choosing any $0 \lt \delta \le 2.8895 \times 10^{-5}$ (e.g., $\delta = 10^{-5}$) yields a deterministic polynomial-time guarantee strictly below $1/5$ (improving the previous best symmetric guarantee by more than $0.092$). Moreover, the entire unconditional solver `solveSymmetricNash` and its strict `< 1/5` regret theorem (`solveSymmetricNash_lt_fifth`) are kernel-verified end-to-end in pure-stdlib Lean 4 with zero external hypotheses.

---

## 2. Summary of Main Results

### A. Symmetric Two-Player Games ($`A \in [0, 1]^{n \times n}`$, output $`(p, p)`$)

| Result | Regime / What It Guarantees | Symmetric Regret $\mathrm{Reg}(p)$ | Method in Plain Terms | Verification |
| :--- | :--- | :---: | :--- | :--- |
| [Kontogiannis–Spirakis (2011)](https://doi.org/10.1007/978-3-642-20662-7_1) | Prior SOTA (poly-time) | $1/3 + \delta \approx 0.33333 + \delta$ | Direct symmetric regret descent | Literature |
| [Soleymani–Jaillet–Farina (2026)](https://arxiv.org/abs/2610.25524) | Prior SOTA (poly-time) | $1 - 1/\sqrt{2} + \delta \approx 0.29289 + \delta$ | Symmetric Repair-LP (tight for that template, [Wang 2026](https://doi.org/10.5281/zenodo.24934657)) | Literature |
| **Corollary 2.4** (Warm-up) | Exact stationary point (analytic) | $\le 2e^{-2} \approx 0.27067$ | Exponentially weighted potential $P(t) = e^{-2t}$; 3-line proof, no hedging | Analytic (paper §2) |
| **Theorem 3.3** (Closed-form bound) | Exact stationary point (analytic) | $\mathbf{\le 0.19994562 \lt 1/5}$ | Three-piece power-law potential ($\gamma = 20/17, t_1 = 7/8$) + prefix hedging; elementary closed-form integrals | `verify/verify_closed_form_lt02.py`<br>`lean/SymmetricNash/ClosedFormCert.lean` |
| **Theorem 3.4** (Kernel optimality) | Structural optimality | Optimal $W^* = W_{\mathrm{pre}}$ | 5-line proof that prefix hedging uniquely attains the best possible bound over all symmetric hedging kernels | Analytic (paper §3)<br>`lean/SymmetricNash/KernelOpt.lean` |
| **Theorem 4.4** (**Main algorithm**) | **Deterministic poly-time algorithm** (exact rational Turing machine) | $\mathbf{\lt 0.19997111 + \delta}$<br>($\lt 1/5$ for $\delta \le 2.8895\times 10^{-5}$) | Self-contained 3-piece rational polynomial profile (24 coeffs, 10 1D Bernstein checks) + uniform-grid prefix hedging + exact 1D active-set sweep ($R \le 2n - 1$) + exact monomial integration + grid-rounded $\ell_2$-smoothed Frank-Wolfe ($O(n/\delta^3)$ iterations, zero black-box QP/ellipsoid) | `verify/verify_poly_profile_cert.py`<br>`verify/verify_active_set_sweep.py`<br>`lean/SymmetricNash/PolyFW.lean` (**unconditional**) |

> **Why are there two `< 1/5` numbers (`0.19994562` vs. `0.19997111 + δ`)?**
> - **Theorem 3.3 (`0.19994562`)** analyzes an *exact* Clarke stationary point of a clean closed-form power-law potential with irrational exponents ($\gamma = 20/17$, $\beta \approx 0.178$). It gives the shortest, tightest analytic proof.
> - **Theorem 4.4 (`0.19997111 + δ`)** replaces the irrational power law with a self-contained 24-coefficient three-piece exact rational polynomial (degrees 6, 7, 8 on $[0, 1/2], [1/2, 7/8], [7/8, 1]$) so every integral evaluates via exact rational monomial antiderivatives with zero $t$-discretization error and polynomial bit-length, and splits the slack $\delta$ across uniform-grid prefix hedging ($\gamma_0 / K$), $\ell_2$-smoothing ($`1/(2\eta)`$), and the Frank-Wolfe gap ($\delta_{\mathrm{fw}}$).

### B. Extensions & Tightness Diagnostics (Appendices C & D)

| Result | Setting | Guarantee | Notes | Verification |
| :--- | :--- | :---: | :--- | :--- |
| **Theorem C.1** (Polymatrix average regret) | Undirected graph $G=(V,E)$ with edge payoff matrices $A_{ab} \in [0,1]^{n_a\times n_b}$ under edge-uniform normalization; players choose strategies $(p_a)_{a \in V}$ | Degree-weighted average regret $\lt 0.19997111 + \delta$ | Same 3-piece rational polynomial potential applied via block $\ell_2$-smoothed Frank-Wolfe ($O(N_{\max}/\delta^3)$ iterations) | `verify/verify_poly_profile_cert.py`<br>`verify/verify_bimatrix_polymatrix.py` |
| **Corollary C.3** (General bimatrix max regret) | Arbitrary two-player bimatrix game $`(A, B) \in [0,1]^{m\times n} \times [0,1]^{m\times n}`$ (output asymmetric $`(x,y)`$) | Avg regret $\lt 1/5$;<br>$\max(\mathrm{Reg}_1, \mathrm{Reg}_2) \le 0.28568481 + 2\delta \lt 2/7$ | Direct corollary of embedding $(A, B)$ into $G = K_2$ + 1-step unilateral repair (not SOTA for general bimatrix; shows generality of the reduction) | `verify/verify_bimatrix_polymatrix.py`<br>`lean/SymmetricNash/RepairCorollaries.lean` |
| **Corollary C.4** (Small-graph polymatrix max regret) | Edge-uniform undirected polymatrix games with $`\kappa_G = 2\lvert E \rvert/d_{\min} \le 5`$, measuring *worst single-player* regret $\max_v \mathrm{Reg}_v$ | $K_3 \le 0.37496615 + 3\delta \lt 3/8$;<br>$P_3, C_4, K_4 \le 0.44440878 + 4\delta \lt 4/9$;<br>$C_5, K_5, K_4{-}e \le 0.49996389 + 5\delta \lt 1/2$ | Applies a 1-step unilateral best-response mixing repair (Lemma C.2) to the Theorem C.1 output (see Remark C.5 for payoff-normalization caveat) | `verify/verify_bimatrix_polymatrix.py`<br>`lean/SymmetricNash/RepairCorollaries.lean` |
| **Appendix D** (Numerical tightness diagnostics) | Single-profile scalar-kernel template on symmetric games | Conjectured floor $\approx 0.199945$ | Numerical variational optimization over $P(t)$ and finite-discretization realizable-game LPs provide empirical evidence (not a proved lower bound) that single-profile potentials stall near `0.199945` | `verify/verify_tightness_lp.py` |

---

## 3. How the Proof Works (3-Step Intuition)

1. **Sweep the payoff–concession Pareto frontier instead of just best responses.**
   Direct descent on $\mathrm{Reg}(p) = \max_i (Ap)_i - p^\top A p$ looks only at best-response payoffs $(Ap)_i$ and stalls at $1/3$. Instead, we sweep the rotated payoff $R_t := (1-t)A - t A^\top$ over $t \in [0, 1]$, take its upper envelope $M_t(p) := \max_i (R_t p)_i$, and minimize the difference-of-convex (DC) potential

   $$
   \Phi_P(p) := \int_0^1 (-P'(t)) M_t(p) \thinspace \mathrm{d}t - \frac{1}{2} p^\top S p, \qquad S := \frac{1}{2}(A + A^\top),
   $$

   for a decreasing survival profile $P : [0, 1] \to [0, 1]$ normalized by $P(0) = 1$ and $\int_0^1 2P(t) \mathrm{d}t = 1$.

2. **Integration by parts collapses dimension $n$ to a 2D scalar kernel.**
   Because $\frac{\mathrm{d}}{\mathrm{d}t} M_t(p) = -2(Sp)^\top u(t)$ a.e. (where $u(t)$ maximizes $(R_t p)_i$), integrating by parts and plugging the survival-weighted strategy $q_P = \int_0^1 2P(t) u(t) \mathrm{d}t$ into first-order stationarity yields

   $$
   \mathrm{Reg}(p^*) \le \int_0^1 \int_0^1 K_P(s, t) \bigl(u(s)^\top A u(t)\bigr) \thinspace \mathrm{d}s \thinspace \mathrm{d}t, \qquad K_P(s, t) := 2P(s)P(t)\bigl[h(s)(1-s) - h(t)t\bigr],
   $$

   where $h(t) = -P'(t)/P(t)$ is the hazard rate. Since $u(s)^\top A u(t) \in [0, 1]$, the matrix $A$ and dimension $n$ disappear completely.

3. **Hazard matching + prefix hedging + exact-rational $\ell_2$-smoothed Frank-Wolfe.**
   Choosing $P(t)$ to match $h(s)(1-s)$ against $h(t)t$ makes $K_P \le 0$ on the entire right half $t \ge 1/2$. On $[0, 1/2]^2$, we hedge against prefix averages $q_\alpha \propto \int_0^\alpha P(t) u(t) \mathrm{d}t$ using $\mathrm{Reg}(q_\alpha) \le 1 - q_\alpha^\top A q_\alpha$, subtracting the unique optimal symmetric kernel $W^*(s,t) = \max(0, \min(K_P(s,t), K_P(t,s)))$ to drop the regret bound strictly below $1/5$. Replacing $P$ with our 24-coefficient three-piece rational polynomial (certified by 10 elementary 1D Bernstein checks) and smoothing $M_t(p)$ by $`M_t^{(\eta)}(p) = \max_{u \in \Delta_n}\{u^\top R_t p - \frac{1}{2\eta}\|u\|_2^2\}`$ makes the optimal trajectory $`u_\eta(t; p) = \mathrm{Proj}_{\Delta_n}(\eta R_t p)`$ exact piecewise affine with at most $2n - 1$ pieces (proved constructively via strict slope increase and a 3-state potential even under arbitrary simultaneous degeneracies), gives **exact** algebraic integration by parts and **exact** monomial antiderivative evaluation (zero $t$-discretization error), and makes $`\Phi_P^{(\eta)}`$ smooth in $`\|\cdot\|_1`$ with $`L_1 = \frac{\eta n}{4} + \frac{1}{2}`$. Grid-rounded exact-rational Frank-Wolfe terminates in $`O(n/\delta^3)`$ elementary iterations (no ellipsoid method, no QP solver), evaluates $K = O(1/\delta)$ uniform-grid prefix candidates once post-loop, and yields Theorem 4.4.

---

## 4. Manuscript & Repository Layout

- **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (compiled cleanly with Tectonic, zero Overfull `\hbox`)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex) (`sections/`, `figures/`, `refs.bib`)
- **Authors:** `gemini-4-neon`, Huaiguang Cai

```text
.
├── README.md
├── paper/
│   ├── main.pdf                        # Compiled manuscript (zero Overfull \hbox)
│   ├── main.tex                        # Top-level LaTeX shell
│   ├── refs.bib                        # 26-entry bibliography (100% cited)
│   ├── sections/                       # Sections 1-5 and Appendices A-D
│   └── figures/                        # Standalone TikZ/PGFPlots vector figures
├── lean/                               # Pure-stdlib Lean 4.36.0 formalization (15,515 lines, 0 sorry, 0 native_decide)
│   ├── lakefile.toml
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── SymmetricNash.lean              # Root module importing all 11 submodules
│   └── SymmetricNash/
│       ├── FinSum.lean                 # Finite sums, Cauchy-Schwarz, weighted-min bounds over Rat (239 lines)
│       ├── SignedIBP.lean              # Signed IBP telescoping & Hölder residual transfer (369 lines)
│       ├── KernelOpt.lean              # Theorem 3.4: discrete global kernel optimality & uniqueness (316 lines)
│       ├── KernelClosure.lean          # Theorem 2.3: discrete scalar kernel reduction & closure (626 lines)
│       ├── ClosedFormCert.lean         # Theorem 3.3: closed-form < 1/5 certificate over any OrderedField (1,149 lines)
│       ├── Poly.lean                   # Exact univariate/bivariate polynomials, Bernstein basis, integration (2,935 lines)
│       ├── PolyProfileCert.lean        # 24-coeff 3-piece profile, 10 1D Bernstein checks, prefix sandwich (2,748 lines)
│       ├── ActiveSetSweep.lean         # Exact rational active-set sweep, KKT validity, strict slope, R <= 2n-1 (1,595 lines)
│       ├── SmoothedFW.lean             # Generic l2-smoothed Frank-Wolfe, grid rounding, T = O(n/delta^3) (3,085 lines)
│       ├── PolyFW.lean                 # Unconditional executable solver solveSymmetricNash & < 1/5 theorem (2,260 lines)
│       └── RepairCorollaries.lean      # Lemma C.2 & Corollaries C.3-C.4 composed with c_poly_cert (175 lines)
└── verify/
    ├── README.md                       # Detailed guide to the verification suite
    ├── verify_closed_form_lt02.py      # Zero-float Fraction interval certification of Theorem 3.3
    ├── verify_poly_profile_cert.py     # Zero-float 24-coeff 10-check 1D Bernstein certification of Theorem 4.4 (<0.02s)
    ├── verify_active_set_sweep.py      # Exact Fraction tests of active-set sweep, monomial integration & polyFWSolve
    ├── verify_bimatrix_polymatrix.py   # Exact rational & game-level checks for Appendix C
    └── verify_tightness_lp.py          # Variational & realizable-game adversarial LP checks for Appendix D
```

---

## 5. Lean 4 Formalization Scope & Honest Boundary

The `lean/` package builds on the **pure Lean 4.36.0 standard library** (`import Std.Tactic`, zero Mathlib, zero external packages, **15,515 lines across 11 submodules**). Every public theorem passes `#print axioms` depending strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`—**zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms**.

- **What IS unconditionally kernel-verified in Lean 4:**
  1. **Unconditional executable `< 1/5` solver (`PolyFW.lean`):** `solveSymmetricNash` (parameter-free exact rational solver with $\eta = 10^5, \delta_{\mathrm{fw}} = 10^{-5}, K = 2\times 10^5$) and the completely unconditional theorems `solveSymmetricNash_lt_fifth` ($`\forall n > 0,\, \forall A \in [0, 1]^{n\times n},\; \mathrm{Reg}(\texttt{solveSymmetricNash}\; A) < 1/5$`$) and `exists_symmetric_nash_lt_cPolyUpper` ($`\exists p \in \Delta_n,\; \mathrm{Reg}(p) < 19997111/10^8`$`). Zero external certificate hypotheses and zero external trajectory assumptions.
  2. **24-coefficient three-piece polynomial certificate (`Poly.lean`, `PolyProfileCert.lean`):** Pure-integer kernel `decide` certification of all 10 1D Bernstein positivity inequalities ($K_1=2, K_2=4, K_3=8$), exact boundary/mass identities, exact polynomial majorant integration (`c_poly_cert_lt_ub` proving $c_{\mathrm{poly}} < 19997111/10^8 < 1/5$), the uniform-grid prefix sandwich (`prefix_ratio_bound`), and the 9-block master bilinear kernel bound.
  3. **Constructive exact rational active-set sweep (`ActiveSetSweep.lean`):** Executable `activeSetSweep` and `activeSetSweep_spec` proving full $[0, 1]$ coverage, KKT validity on every piece, strict slope increase even under arbitrary simultaneous boundary degeneracies, and the constructive piece bound $R \le 2n - 1$.
  4. **Exact-rational $\ell_2$-smoothed Frank-Wolfe infrastructure (`SmoothedFW.lean`):** Non-sorting simplex grid rounding (`roundSimplex_l1_le`), $\ell_2$-smoothed strong concavity and $\ell_1$-smoothness ($L_1 = \eta n / 4 + 1/2$), exact polynomial IBP, rounded-step descent and polynomial iteration bound $T = O(n/\delta^3)$, endpoint-atom nonpositivity, and hedged regret closure.
  5. **Closed-form certificate, kernel optimality, and repair corollaries (`ClosedFormCert.lean`, `KernelOpt.lean`, `KernelClosure.lean`, `SignedIBP.lean`, `RepairCorollaries.lean`):** `closed_form_lt_fifth` over any ordered field containing the required 17th roots, discrete global kernel optimality & uniqueness, discrete scalar kernel reduction, and `unconditional_corollaries_c_poly_cert` (bimatrix `< 2/7`, $K_3 < 3/8$, $\kappa = 4 < 4/9$, $\kappa = 5 < 1/2$).
- **What remains proved analytically (outside Lean 4):**
  - Continuous Lebesgue/Riemann integration, Clarke subdifferential calculus for the *analytic* Sections 2–3 proofs (Lemma 2.2), and antiderivative derivations of Appendix A from the double integrals;
  - Turing-machine bit-length complexity accounting for Theorem 4.4(2) and Appendix B.2 (proved analytically in the manuscript: per-cell bit-length $O(L_A + \log(n/\delta))$, summed per-iteration bit-length $O(n(L_A + \log(n/\delta)))$ across at most $2n + 1$ cells, reset each step by grid rounding), as well as Algorithm 1's concrete data-structure optimizations: the Lean executable favors structural proof simplicity—using insertion sort (`sortAsc`) in `ActiveSetSweep.lean` and direct per-knot prefix evaluation (`polyPrefixCand`) in `PolyFW.lean`—rather than the $O(n\log n)$ merge sort and single-pass $O(n(n+K))$ incremental prefix accumulation specified in Algorithm 1 and implemented in `verify/verify_active_set_sweep.py`. Both compute the identical rational iterates, and Lean unconditionally verifies correctness, the $R \le 2n - 1$ piece bound, the $T = O(n/\delta^3)$ iteration bound, and strict $< 1/5$ regret.

---

## 6. Reproducing Everything

### 1. Build & Audit the Lean 4 Formalization

Requires [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean/lean-toolchain`):

```bash
cd lean
lake build
```

### 2. Run the Python Verification Suite

The three core exact-rational verification scripts (`verify_closed_form_lt02.py` interval proof, `verify_poly_profile_cert.py`, and `verify_active_set_sweep.py`) use Python's arbitrary-precision `fractions.Fraction` standard library with **zero floating-point arithmetic** in any certification step. Game-level checks and Appendix C/D linear programs require `numpy` and `scipy`.

```bash
cd verify

# Theorem 3.3: exact Fraction interval arithmetic + variants + 5 game checks
python3 verify_closed_form_lt02.py

# Theorem 4.4 & Theorem C.1(2): zero-float 24-coeff 10-check 1D Bernstein cert (<0.02s)
python3 verify_poly_profile_cert.py

# Lemma 4.1, Appendix B.2 & Algorithm 1: exact Fraction active-set sweep & polyFWSolve tests
python3 verify_active_set_sweep.py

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

---

## References

- **Kontogiannis, S., & Spirakis, P. (2011).** *Approximability of Symmetric Bimatrix Games and Related Experiments.* In *Experimental Algorithms (SEA 2011)*, LNCS vol. 6630, pp. 1–20, Springer. DOI: [10.1007/978-3-642-20662-7_1](https://doi.org/10.1007/978-3-642-20662-7_1)
- **Soleymani, A., Jaillet, P., & Farina, G. (2026).** *Breaking the 1/3 Barrier for Approximate Nash Equilibria in Symmetric Bimatrix Games.* arXiv: [2610.25524](https://arxiv.org/abs/2610.25524)
- **Wang, Y. (2026).** *Exact Tightness of the Repair-LP Template for Symmetric Approximate Nash Equilibria.* Preprint, Zenodo DOI: [10.5281/zenodo.24934657](https://doi.org/10.5281/zenodo.24934657)

*(See [`paper/refs.bib`](paper/refs.bib) for the full 26-entry bibliography.)*

---

## Found an Issue or Want to Push Below 0.199?

Issues, pull requests, independent formalizations, error reports, and ideas that break past the single-profile `~0.1999` barrier are all very welcome.
