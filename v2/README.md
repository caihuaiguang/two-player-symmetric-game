# Breaking $1/6$ for Symmetric Approximate Nash Equilibria (`v2`)

> **Provenance:** The mathematical framework, causal multiscale reduction, exact-cancellation barrier, rank-two one-sided clipping construction, 17-stream rational certificate, and core manuscript exposition in `v2/` were authored independently by **Astra** (`OpenAI Codex / GPT-6`) under prompts from **Huaiguang Cai**. The standalone zero-float Python verification suite (`v2/verify/`), pure-stdlib Lean 4 formalization (`v2/lean/`), and vector figures/typesetting (`v2/paper/`) were prepared for independent machine-checked verification.

---

## Summary of Results

Given an arbitrary two-player symmetric bimatrix game $A \in [0, 1]^{n \times n} \cap \mathbb{Q}^{n \times n}$, the additive symmetric regret of a mixed strategy $p \in \Delta_n$ is

```math
R(p) := \max_{i \in [n]} (Ap)_i - p^\top A p \in [0, 1].
```

1. **Multiscale Path-to-Strategy Transfer (Theorem 1 & Corollary 2):** Coupling $m$ adaptive causal best-response streams across $K$ dyadic scales separates the regret into a cross-scale forecast discrepancy bounded by $\mathcal{O}(\mathcal{I} + m/K)$ and the positive variation $\operatorname{Var}^+(W)$ of a game-independent matrix path $W_0, \dots, W_K$.
2. **Exact-Cancellation Structural Barrier (Theorem 5):** Requiring exact off-diagonal cancellation outside the primary row ($H_{ij} = 0$ for all $i > 0$) forces rank one and yields an intrinsic lower bound in $(0.167108, 0.167109) > 1/6$ across all finite numbers of streams $m$.
3. **Rank-Two One-Sided Clipping Certificate (Proposition 7 & Section 6):** Relaxing the lower-left column from $0$ to $\le 0$ creates nonincreasing entries with zero positive variation. Using tangent interpolation (Lemma 6) and clipping the three heaviest tail streams ($i \in \{14, 15, 16\}$) produces an explicit 17-stream certificate with limiting score

```math
0.166551857 < \rho(W) < 0.166551858 < \frac{1}{6}.
```

4. **Unconditional Kernel-Verified Algorithm (`RankTwoCert.lean`):** An explicit $19N$-scale piecewise-linear rational schedule (`certSched` with $N = 10^{14}(1 + \lceil\log_2 n\rceil)$) implements a deterministic polynomial-time solver `solveMultiscaleSixth` satisfying `multiscale_one_sixth_theorem`: for every $n > 0$ and $A \in [0,1]^{n\times n} \cap \mathbb{Q}^{n\times n}$, the output $x \in \Delta_n$ satisfies $R(x) < 16656 / 100000 = 0.16656 < 1/6$.

---

## Directory Structure

```text
v2/
├── README.md
├── paper/
│   ├── main.pdf                               # Compiled manuscript (16 pages, zero TeX warnings)
│   ├── main.tex                               # LaTeX source
│   ├── refs.bib                               # Bibliography
│   └── figures/                               # Standalone TikZ/PGFPlots vector figures
│       ├── fig1_multiscale_algo.tex
│       ├── fig2_barrier_vs_rank2.tex
│       └── fig3_matrix_path_and_cert.tex
├── lean/                                      # Pure-stdlib Lean 4.36.0 (12,286 lines, 0 sorry, 0 Mathlib)
│   ├── lakefile.toml
│   ├── lean-toolchain                         # leanprover/lean4:v4.36.0
│   ├── MultiscaleEquilibrium.lean             # Root module (9 lines)
│   └── MultiscaleEquilibrium/
│       ├── FinSum.lean                        # Finite sums, Cauchy-Schwarz, rational inequalities (476 lines)
│       ├── Dyadic.lean                        # Block averages P_j, shifts U_j, causal predictors (564 lines)
│       ├── CoarserScale.lean                  # SymGame, Lemma 3 collapse, 3m/K^2 rounding bound (947 lines)
│       ├── DyadicOperator.lean                # Appendix A (L^2 & Calderón-Zygmund weak-L^1) + Lemma 4 (2,880 lines)
│       ├── Algorithm.lean                     # Causal multiscale algorithm & Theorem 1 transfer (515 lines)
│       ├── ExactCancellationBarrier.lean      # Theorem 5 universal envelope & Taylor enclosure (389 lines)
│       ├── RankTwoAlgebra.lean                # Rank-2 algebra, rational sqrt, Lemma 6 secant concavity (866 lines)
│       ├── CertData.lean                      # 17-stream knots, score < 0.166551858, curve concavity (873 lines)
│       └── RankTwoCert.lean                   # 19N-scale path, solveMultiscaleSixth, multiscale_one_sixth_theorem (4,767 lines)
└── verify/                                    # Zero-float Python verification (fractions.Fraction only)
    ├── README.md
    ├── verify_exact_cancellation_barrier.py   # Theorem 5 & Appendix B Taylor enclosure
    ├── verify_rank2_cert.py                   # Sections 5-6, Proposition 7, 17-stream certificate
    └── verify_multiscale_algorithm.py         # Lemma 3, Appendix A, Theorem 1 & end-to-end tests
```

---

## Reproducing All `v2` Checks

### 1. Build the Lean 4 Formalization

Requires [elan](https://github.com/leanprover/elan) (selects `leanprover/lean4:v4.36.0` automatically):

```bash
cd v2/lean
lake build
```

All theorems pass `#print axioms` using solely Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (`zero sorry`, `zero Mathlib`, `zero Float`, `zero native_decide`).

### 2. Run the Zero-Float Python Suite

Requires Python 3 standard library only (zero third-party dependencies, zero floating-point arithmetic):

```bash
cd v2/verify
python3 verify_exact_cancellation_barrier.py
python3 verify_rank2_cert.py
python3 verify_multiscale_algorithm.py
```

### 3. Rebuild the Manuscript PDF

Using [Tectonic](https://tectonic-typesetting.github.io/) (or a standard LaTeX installation):

```bash
cd v2/paper
tectonic main.tex
```
