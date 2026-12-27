# Breaking 1/5 for Symmetric Approximate Nash Equilibria

> [!IMPORTANT]
> **Provenance & Honesty Notice**
>
> - **Generated entirely by AI:** Every mathematical derivation, proof, exact rational certificate, Lean 4 proof script, verification script, and line of manuscript text in this repository was generated entirely by **`gemini-4-neon`**.
> - **Verification & comprehension:** I made every reasonable effort to check correctness through independent Python verification scripts, zero-floating-point exact rational certificates, and a pure-stdlib Lean 4 formalization of the core algebraic, discrete, and interval proofs, yet many technical details remain difficult for me to follow line by line. Please verify independently before citing or building on these claims.
> - **Not the limit of the problem:** I do **not** believe `0.199...` is the true polynomial-time limit of symmetric approximate Nash equilibria. As shown in Appendix D, the `~0.1999` floor is a structural ceiling of the *single-profile scalar-kernel* template studied here, not a hardness barrier for symmetric games.
> - **Purpose:** The goal of this repository is to share a completely reproducible pipeline (manuscript source, exact certificates, Lean 4 formalization, and standalone verification code) to advance understanding of approximate Nash equilibria—even if most readers of these materials turn out to be AI systems.

---

## 1. The Problem & Setting

**Input.** A finite two-player **symmetric** game specified by a single payoff matrix $A \in [0, 1]^{n \times n}$ with rational entries. When the row player plays a mixed strategy $p \in \Delta_n$ and the column player plays $q \in \Delta_n$, the row player gets payoff $p^\top A q$ and the column player gets payoff $q^\top A p$.

**Goal.** Compute in **deterministic polynomial time** a **symmetric** strategy profile $(p, p)$—meaning both players use the *same* mixed strategy $p \in \Delta_n$—whose additive unilateral regret is as small as possible:

```math
\mathrm{Reg}(p) := \max_{i \in [n]} (Ap)_i - p^\top A p \in [0, 1].
```

A strategy $p$ with $\mathrm{Reg}(p) \le \varepsilon$ is called a **symmetric $\varepsilon$-approximate Nash equilibrium**: neither player can gain more than $\varepsilon$ by unilaterally switching to any other action.

**Why symmetric equilibria do not follow from general bimatrix algorithms.** Every symmetric game $(A, A^\top)$ is a bimatrix game, so general bimatrix algorithms can compute an *asymmetric* approximate equilibrium $(x, y)$—even below $1/5$. However, symmetrizing $(x, y)$ can destroy the guarantee. For example, in the $3 \times 3$ symmetric game

```math
A = \begin{pmatrix}
0 & 1 & 0 \\
1 & 0 & 0 \\
1 & 1 & 0
\end{pmatrix},
```

the asymmetric pair $(e_1, e_2)$ is an exact Nash equilibrium (regret $0$), yet every symmetric mixture $p = \lambda e_1 + (1-\lambda)e_2$ suffers $\mathrm{Reg}(p) = 1 - 2\lambda(1-\lambda) \ge 1/2$.

**Prior state of the art for symmetric games.** For over a decade the best polynomial-time bound for symmetric approximate Nash equilibria was $1/3 + \delta$ ([Kontogiannis & Spirakis, 2011](https://doi.org/10.1007/978-3-642-20662-7_1)), recently improved to $1 - 1/\sqrt{2} + \delta \approx 0.2929 + \delta$ via a symmetric Repair-LP method ([Soleymani, Jaillet, & Farina, 2026](https://arxiv.org/abs/2610.25524))—a constant shown to be tight for their Repair-LP template ([Wang, 2026](https://doi.org/10.5281/zenodo.24934657)).

**What this work achieves.** We break the $1/5$ barrier with a deterministic exact-rational polynomial-time algorithm guaranteeing

```math
\mathrm{Reg}(p) \le 0.19997243 + \delta < \frac{1}{5}
```

for any rational $\delta \gt 0$ (improving the previous best symmetric guarantee by more than $0.092$).

---

## 2. Summary of Main Results

### A. Symmetric Two-Player Games ($A \in [0, 1]^{n \times n}$, output $(p, p)$)

| Result | Regime / What It Guarantees | Symmetric Regret $\mathrm{Reg}(p)$ | Method in Plain Terms | Verification |
| :--- | :--- | :---: | :--- | :--- |
| [Kontogiannis–Spirakis (2011)](https://doi.org/10.1007/978-3-642-20662-7_1) | Prior SOTA (poly-time) | $1/3 + \delta \approx 0.33333 + \delta$ | Direct symmetric regret descent | Literature |
| [Soleymani–Jaillet–Farina (2026)](https://arxiv.org/abs/2610.25524) | Prior SOTA (poly-time) | $1 - 1/\sqrt{2} + \delta \approx 0.29289 + \delta$ | Symmetric Repair-LP (tight for that template, [Wang 2026](https://doi.org/10.5281/zenodo.24934657)) | Literature |
| **Corollary 2.4** (Warm-up) | Exact stationary point (analytic) | $\le 2e^{-2} \approx 0.27067$ | Exponentially weighted potential $P(t) = e^{-2t}$; 3-line proof, no hedging | Analytic (paper §2) |
| **Theorem 3.3** (Closed-form bound) | Exact stationary point (analytic) | $\mathbf{\le 0.19994562 \lt 1/5}$ | Three-piece power-law potential ($\gamma = 20/17, t_1 = 7/8$) + prefix hedging; elementary closed-form integrals | `verify/verify_closed_form_lt02.py`<br>`lean/SymmetricNash/ClosedFormCert.lean` |
| **Theorem 3.4** (Kernel optimality) | Structural optimality | Optimal $W^* = W_{\mathrm{pre}}$ | 5-line proof that prefix hedging uniquely attains the best possible bound over all symmetric hedging kernels | Analytic (paper §3)<br>`lean/SymmetricNash/KernelOpt.lean` |
| **Theorem 4.4** (**Main algorithm**) | **Deterministic poly-time algorithm** (exact rational Turing machine) | $\mathbf{\le 0.19997243 + \delta \lt 1/5}$ | Smooth rational spline profile (64 knots, 24 hedging densities) + exact 1D upper-envelope oracle + proximal DC solver ($O(1/\delta^2)$ outer iterations) | `verify/verify_rational_profile_cert.py`<br>`lean/SymmetricNash/{SignedIBP,KernelClosure}.lean` |

> **Why are there two `< 1/5` numbers (`0.19994562` vs. `0.19997243 + δ`)?**
> - **Theorem 3.3 (`0.19994562`)** analyzes an *exact* Clarke stationary point of a clean closed-form power-law potential with irrational exponents ($\gamma = 20/17$, $\beta \approx 0.165$). It gives the shortest, tightest analytic proof.
> - **Theorem 4.4 (`0.19997243 + δ`)** replaces the irrational power law with an exact-rational $C^1$ quadratic spline so every step runs in exact rational arithmetic with polynomial bit-length, and accounts for approximate stationarity from the polynomial-time solver.

### B. Extensions & Tightness Diagnostics (Appendices C & D)

| Result | Setting | Guarantee | Notes | Verification |
| :--- | :--- | :---: | :--- | :--- |
| **Theorem C.1** (Polymatrix average regret) | Undirected graph $G=(V,E)$ where every edge shares a symmetric game $A \in [0,1]^{n\times n}$; players choose strategies $(p_v)_{v \in V}$ | Degree-weighted average regret $\le 0.19997243 + \delta \lt 1/5$ | Same scalar-kernel potential applied to the normalized adjacency matrix (poly-time, $O(1/\delta^2)$ outer steps) | `verify/verify_rational_profile_cert.py` |
| **Corollary C.3** (Small-graph polymatrix max regret) | Same edge-uniform polymatrix setting, measuring *worst single-player* regret $\max_v \mathrm{Reg}_v$ | $K_3 \lt 3/8$;<br>$P_3, C_4, K_4 \lt 4/9$;<br>$C_5, K_5, K_4{-}e \lt 1/2$ | Applies a 1-step unilateral best-response mixing repair to the Theorem C.1 output (see Remark C.5 for payoff-normalization caveat) | `verify/verify_bimatrix_polymatrix.py`<br>`lean/SymmetricNash/RepairCorollaries.lean` |
| **Corollary C.4** (General bimatrix max regret) | Arbitrary two-player bimatrix game $(A, B) \in [0,1]^{m\times n} \times [0,1]^{m\times n}$ (output asymmetric $(x,y)$) | $\max(\mathrm{Reg}_1, \mathrm{Reg}_2) \lt 2/7 \approx 0.2857$ | Direct corollary of embedding $(A, B)$ into a bipartite symmetric game + unilateral repair (not SOTA for general bimatrix; shows generality of the reduction) | `verify/verify_bimatrix_polymatrix.py`<br>`lean/SymmetricNash/RepairCorollaries.lean` |
| **Appendix D** (Template tightness) | Single-profile scalar-kernel template on symmetric games | Structural floor $\approx 0.199945$ | Continuous variational optimization over $P(t)$ and zero-relaxation-gap realizable-game LPs show why single-profile potentials stall near `0.199945` | `verify/verify_tightness_lp.py` |

---

## 3. How the Proof Works (3-Step Intuition)

1. **Sweep the payoff–concession Pareto frontier instead of just best responses.**
   Direct descent on $\mathrm{Reg}(p) = \max_i (Ap)_i - p^\top A p$ looks only at best-response payoffs $(Ap)_i$ and stalls at $1/3$. Instead, we sweep the rotated payoff $R_t := (1-t)A - t A^\top$ over $t \in [0, 1]$, take its upper envelope $M_t(p) := \max_i (R_t p)_i$, and minimize the difference-of-convex (DC) potential

   ```math
   \Phi_P(p) := \int_0^1 (-P'(t)) M_t(p) \,\mathrm{d}t - \frac{1}{2} p^\top S p, \qquad S := \frac{1}{2}(A + A^\top),
   ```

   for a decreasing survival profile $P : [0, 1] \to [0, 1]$ normalized by $P(0) = 1$ and $\int_0^1 2P(t) \mathrm{d}t = 1$.

2. **Integration by parts collapses dimension $n$ to a 2D scalar kernel.**
   Because $\frac{\mathrm{d}}{\mathrm{d}t} M_t(p) = -2(Sp)^\top u(t)$ a.e. (where $u(t)$ maximizes $(R_t p)_i$), integrating by parts and plugging the survival-weighted strategy $q_P = \int_0^1 2P(t) u(t) \mathrm{d}t$ into first-order stationarity yields

   ```math
   \mathrm{Reg}(p^*) \le \int_0^1 \int_0^1 K_P(s, t) \bigl(u(s)^\top A u(t)\bigr) \mathrm{d}s \,\mathrm{d}t, \qquad K_P(s, t) := 2P(s)P(t)\bigl[h(s)(1-s) - h(t)t\bigr],
   ```

   where $h(t) = -P'(t)/P(t)$ is the hazard rate. Since $u(s)^\top A u(t) \in [0, 1]$, the matrix $A$ and dimension $n$ disappear completely.

3. **Hazard matching + prefix hedging + exact rational polynomial-time solver.**
   Choosing $P(t)$ to match $h(s)(1-s)$ against $h(t)t$ makes $K_P \le 0$ on the entire right half $t \ge 1/2$. On $[0, 1/2]^2$, we hedge against prefix averages $q_\alpha \propto \int_0^\alpha P(t) u(t) \mathrm{d}t$ using $\mathrm{Reg}(q_\alpha) \le 1 - q_\alpha^\top A q_\alpha$, subtracting the unique optimal symmetric kernel $W^*(s,t) = \max(0, \min(K_P(s,t), K_P(t,s)))$ to drop the regret bound strictly below $1/5$. Replacing $P$ with a Bernstein-certified rational spline and solving via proximal DC with an exact 1D upper-envelope oracle and an unconditional Hölder-$1/2$ IBP error bound yields Theorem 4.4.

---

## 4. Manuscript & Repository Layout

- **Compiled PDF:** [`paper/main.pdf`](paper/main.pdf) (28 pages, compiled cleanly with Tectonic, zero Overfull `\hbox`)
- **LaTeX Source:** [`paper/main.tex`](paper/main.tex) (`sections/`, `figures/`, `refs.bib`)
- **Authors:** `gemini-4-neon`, Huaiguang Cai

```text
.
├── README.md
├── paper/
│   ├── main.pdf                        # Compiled 28-page manuscript
│   ├── main.tex                        # Top-level LaTeX shell
│   ├── refs.bib                        # Bibliography (29 references)
│   ├── sections/                       # Sections 1-5 and Appendices A-D
│   └── figures/                        # Standalone TikZ/PGFPlots vector figures
├── lean/                               # Pure-stdlib Lean 4.36.0 formalization (zero sorry / zero native_decide)
│   ├── lakefile.toml
│   ├── lean-toolchain                  # leanprover/lean4:v4.36.0
│   ├── SymmetricNash.lean              # Root module importing all 6 submodules
│   └── SymmetricNash/
│       ├── FinSum.lean                 # Finite sums, Cauchy-Schwarz, weighted min bounds over Rat
│       ├── KernelOpt.lean              # Theorem 3.4: discrete global kernel optimality & uniqueness
│       ├── SignedIBP.lean              # Lemma 4.1: signed IBP telescoping & Hölder residual transfer
│       ├── KernelClosure.lean          # Theorem 2.3 & Lemma 4.2: discrete scalar kernel reduction & end-to-end closure
│       ├── RepairCorollaries.lean      # Lemma C.2 & Corollaries C.3-C.4: unilateral mixing repair bounds
│       └── ClosedFormCert.lean         # Theorem 3.3: closed-form < 1/5 certificate over any OrderedField R
└── verify/
    ├── README.md                       # Detailed guide to the verification suite
    ├── rational_profile_cert.json      # Exact integer numerator/denominator certificate (64 knots, 24 densities)
    ├── verify_closed_form_lt02.py      # Zero-float Fraction interval certification of Theorem 3.3
    ├── verify_rational_profile_cert.py # Zero-float biquadratic Bernstein certification of Theorem 4.4
    ├── verify_bimatrix_polymatrix.py   # Exact rational & game-level checks for Appendix C
    └── verify_tightness_lp.py          # Variational & realizable-game adversarial LP checks for Appendix D
```

---

## 5. Lean 4 Formalization Scope & Honest Boundary

The `lean/` package builds on the **pure Lean 4.36.0 standard library** (`import Std.Tactic`, zero Mathlib, zero external packages). Every public theorem passes `#print axioms` depending only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`—**zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom axioms**.

- **What IS kernel-verified in Lean 4:**
  1. `ClosedFormCert.lean` (`closed_form_lt_fifth`): Over any axiom-free `OrderedField R` (e.g., $\mathbb{R}$) containing nonnegative 17th roots $r_2^{17}=2$, $r_7^{17}=7$, $r_u^{17} = \frac{20/17}{\beta + 20/17}$, proves the verbatim Appendix A formulas satisfy $I_3 \gt 0$, $0 \lt \beta \lt 20/17 \lt 7\beta$, and $c_{\mathrm{cf}} \lt 1/5$.
  2. `KernelOpt.lean` (`global_kernel_optimality`, `global_kernel_uniqueness`): Discrete-quadrature counterpart of Theorem 3.4—pointwise optimality and strict uniqueness of $W^*(s,t) = \max(0, \min(K(s,t), K(t,s)))$ for $c \in (0, 1/2)$.
  3. `SignedIBP.lean` (`signedIBP_telescoping`, `piecewise_ibp_le`, `single_trajectory_holder_sq`, `averaged_holder_transfer_sq`): Finite-partition signed IBP identity and squared Hölder transfer inequalities (Lemma 4.1; takes the 1D continuous slope-bounded triangle integral bound as an explicit hypothesis).
  4. `KernelClosure.lean` (`scalar_kernel_reduction`, `approximate_kernel_closure`, `lemma_4_2_approximate_stationary_closure`): Discrete algebraic scalar kernel reduction (Theorem 2.3) and end-to-end matrix-level bilinear closure over averaged trajectories $\bar u(s) = \sum_j \mu_j u_j(s)$ (Lemma 4.2).
  5. `RepairCorollaries.lean` (`unilateral_repair_bound`, `corollary_bimatrix_lt_2_7`, `corollary_K3_lt_3_8`, `corollary_kappa4_lt_4_9`, `corollary_kappa5_lt_half`, `concrete_corollaries_cExact`): Lemma C.2 and Corollaries C.3–C.4.
- **What is NOT formalized in Lean 4** (verified analytically in `paper/` and via zero-float Python `Fraction` scripts in `verify/`):
  - Continuous Lebesgue/Riemann integration, Clarke subdifferential calculus for integral functionals (Lemma 2.2), and antiderivative derivations of Appendix A from the double integrals;
  - The $64 \times 64$ biquadratic Bernstein subdivision certificate for the algorithmic profile (`verify/verify_rational_profile_cert.py`);
  - Convex QP / cutting-plane volume-reduction complexity bounds (Lemma 4.3, Appendix B.2, and the full end-to-end Turing-machine runtime of Algorithm 1).

---

## 6. Reproducing Everything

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

---

## References

- **Kontogiannis, S., & Spirakis, P. (2011).** *Approximability of Symmetric Bimatrix Games and Related Experiments.* In *Experimental Algorithms (SEA 2011)*, LNCS vol. 6630, pp. 1–20, Springer. DOI: [10.1007/978-3-642-20662-7_1](https://doi.org/10.1007/978-3-642-20662-7_1)
- **Soleymani, A., Jaillet, P., & Farina, G. (2026).** *Breaking the $1/3$ Barrier for Approximate Nash Equilibria in Symmetric Bimatrix Games.* arXiv: [2610.25524](https://arxiv.org/abs/2610.25524)
- **Wang, Y. (2026).** *Exact Tightness of the Repair-LP Template for Symmetric Approximate Nash Equilibria.* Preprint, Zenodo DOI: [10.5281/zenodo.24934657](https://doi.org/10.5281/zenodo.24934657)

*(See [`paper/refs.bib`](paper/refs.bib) for the full 29-entry bibliography.)*

---

## Found an Issue or Want to Push Below 0.199?

Issues, pull requests, independent formalizations, error reports, and ideas that break past the single-profile `~0.1999` barrier are all very welcome.
