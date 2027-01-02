/-
SymmetricNash/KernelClosure.lean — Theorem 2.3 (Scalar Kernel Reduction)
and Lemma 4.2 (Approximate Kernel Closure) over `Rat`.

Formalizes:
  1. Basic symmetric-game bilinear algebra (`matVec`, `quadForm`, `symPart`, `[0,1]` bounds).
  2. Exact bilinear kernel expansion:
       `⟨g_u, q_P⟩ = ∑_{s, t} K_P(s, t) * (u(s)^T A u(t))`,
     where `K_P(s, t) = 2 w_s (1 - s̄_s) P_t - 2 P_s w_t s̄_t`.
  3. **Theorem 2.3 (Scalar Kernel Reduction)**: any Clarke stationary point `p` satisfies
       `Reg(p) ≤ ∑_{s, t} K_P(s, t) * (u(s)^T A u(t))`.
  4. **Lemma 4.2 (Approximate Kernel Closure)**: combining approximate KKT stationarity (`ε_kkt`),
     averaged signed IBP defect (`ε_tel`), and `K` auxiliary hedging strategies with weights
     `y_m ≥ 0` (`Y = ∑ y_m`) yields
       `(1 + Y) * R_min ≤ Y + I_ub + ε_kkt + ε_tel`,
     hence `R_min ≤ (Y + I_ub + ε_kkt + ε_tel) / (1 + Y)`.
-/
import SymmetricNash.FinSum
import SymmetricNash.KernelOpt

namespace SymmetricNash

/-- Inner product `⟨x, y⟩ = ∑_i x_i y_i`. -/
def dot (n : Nat) (x y : Fin n → Rat) : Rat :=
  fsum n (fun i => x i * y i)

/-- Matrix-vector product `(A x)_i = ∑_j A_{i,j} x_j`. -/
def matVec (n : Nat) (A : Fin n → Fin n → Rat) (x : Fin n → Rat) (i : Fin n) : Rat :=
  fsum n (fun j => A i j * x j)

/-- Transpose matrix-vector product `(A^T x)_i = ∑_j A_{j,i} x_j`. -/
def matTVec (n : Nat) (A : Fin n → Fin n → Rat) (x : Fin n → Rat) (i : Fin n) : Rat :=
  fsum n (fun j => A j i * x j)

/-- Bilinear payoff form `x^T A y = ∑_i ∑_j x_i A_{i,j} y_j`. -/
def bilin (n : Nat) (A : Fin n → Fin n → Rat) (x y : Fin n → Rat) : Rat :=
  dot n x (matVec n A y)

/-- Symmetric part `S_{i,j} = (A_{i,j} + A_{j,i}) / 2`. -/
def symPart (n : Nat) (A : Fin n → Fin n → Rat) (i j : Fin n) : Rat :=
  (A i j + A j i) / 2

theorem dot_comm (n : Nat) (x y : Fin n → Rat) : dot n x y = dot n y x := by
  unfold dot; apply fsum_congr; intro i; grind

theorem dot_add_left (n : Nat) (x y z : Fin n → Rat) :
    dot n (fun i => x i + y i) z = dot n x z + dot n y z := by
  unfold dot; rw [← fsum_add]; apply fsum_congr; intro i; grind

theorem dot_sub_left (n : Nat) (x y z : Fin n → Rat) :
    dot n (fun i => x i - y i) z = dot n x z - dot n y z := by
  unfold dot; rw [← fsum_sub]; apply fsum_congr; intro i; grind

theorem dot_sub_right (n : Nat) (x y z : Fin n → Rat) :
    dot n x (fun i => y i - z i) = dot n x y - dot n x z := by
  unfold dot; rw [← fsum_sub]; apply fsum_congr; intro i; grind

theorem dot_matTVec (n : Nat) (A : Fin n → Fin n → Rat) (x y : Fin n → Rat) :
    dot n (matTVec n A x) y = bilin n A x y := by
  unfold bilin dot matTVec matVec
  have h1 : fsum n (fun i => (fsum n (fun j => A j i * x j)) * y i) =
            fsum n (fun i => fsum n (fun j => A j i * x j * y i)) := by
    apply fsum_congr; intro i; rw [← fsum_mul_right]
  have h2 : fsum n (fun j => x j * fsum n (fun i => A j i * y i)) =
            fsum n (fun j => fsum n (fun i => x j * (A j i * y i))) := by
    apply fsum_congr; intro j; rw [← fsum_mul_left]
  rw [h1, h2, fsum_swap]
  apply fsum_congr; intro j; apply fsum_congr; intro i; grind

theorem bilin_transpose (n : Nat) (A : Fin n → Fin n → Rat) (x y : Fin n → Rat) :
    bilin n (fun i j => A j i) x y = bilin n A y x := by
  unfold bilin dot matVec
  have h1 : fsum n (fun i => x i * fsum n (fun j => A j i * y j)) =
            fsum n (fun i => fsum n (fun j => x i * (A j i * y j))) := by
    apply fsum_congr; intro i; rw [← fsum_mul_left]
  have h2 : fsum n (fun j => y j * fsum n (fun i => A j i * x i)) =
            fsum n (fun j => fsum n (fun i => y j * (A j i * x i))) := by
    apply fsum_congr; intro j; rw [← fsum_mul_left]
  rw [h1, h2, fsum_swap]
  apply fsum_congr; intro j; apply fsum_congr; intro i; grind

theorem bilin_symPart_diag (n : Nat) (A : Fin n → Fin n → Rat) (p : Fin n → Rat) :
    bilin n (symPart n A) p p = bilin n A p p := by
  have hsplit : bilin n (symPart n A) p p =
      (bilin n A p p + bilin n (fun i j => A j i) p p) / 2 := by
    unfold bilin dot matVec symPart
    have h1 : fsum n (fun i => p i * fsum n (fun j => (A i j + A j i) / 2 * p j)) =
              fsum n (fun i => (p i * fsum n (fun j => A i j * p j) +
                                p i * fsum n (fun j => A j i * p j)) / 2) := by
      apply fsum_congr; intro i
      have hinner : fsum n (fun j => (A i j + A j i) / 2 * p j) =
                    (fsum n (fun j => A i j * p j) + fsum n (fun j => A j i * p j)) / 2 := by
        rw [← fsum_add]
        have : fsum n (fun j => (A i j + A j i) / 2 * p j) =
               fsum n (fun j => (1 / 2 : Rat) * (A i j * p j + A j i * p j)) := by
          apply fsum_congr; intro j; grind
        rw [this, fsum_mul_left]; grind
      rw [hinner]; grind
    rw [h1]
    have hhalf : fsum n (fun i => (p i * fsum n (fun j => A i j * p j) +
                                   p i * fsum n (fun j => A j i * p j)) / 2) =
                 (1 / 2 : Rat) * fsum n (fun i => p i * fsum n (fun j => A i j * p j) +
                                                  p i * fsum n (fun j => A j i * p j)) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [hhalf, fsum_add]; grind
  rw [hsplit, bilin_transpose]; grind

/-- Payoff entries in `[0, 1]` imply `0 ≤ u^T A v ≤ 1` for all `u, v ∈ Δ_n`. -/
theorem bilin_bounds (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (u v : Simplex n) :
    0 ≤ bilin n A u.val v.val ∧ bilin n A u.val v.val ≤ 1 := by
  have hmv0 : ∀ i, 0 ≤ matVec n A v.val i := by
    intro i; unfold matVec
    apply fsum_nonneg; intro j
    exact Rat.mul_nonneg (hA0 i j) (v.nonneg j)
  have hmv1 : ∀ i, matVec n A v.val i ≤ 1 := by
    intro i; unfold matVec
    calc fsum n (fun j => A i j * v.val j)
      _ ≤ fsum n (fun j => v.val j) := by
          apply fsum_le; intro j
          have := Rat.mul_nonneg (show 0 ≤ 1 - A i j by have := hA1 i j; grind) (v.nonneg j)
          grind
      _ = 1 := v.sum_eq_one
  unfold bilin dot
  constructor
  · apply fsum_nonneg; intro i
    exact Rat.mul_nonneg (u.nonneg i) (hmv0 i)
  · calc fsum n (fun i => u.val i * matVec n A v.val i)
      _ ≤ fsum n (fun i => u.val i) := by
          apply fsum_le; intro i
          have := Rat.mul_nonneg (u.nonneg i) (show 0 ≤ 1 - matVec n A v.val i by have := hmv1 i; grind)
          grind
      _ = 1 := u.sum_eq_one

/-- Pointwise bound for any bounded matrix `U(s, t) ∈ [0, 1]`:
`∑_{s,t} D(s,t) U(s,t) ≤ ∑_{s,t} posPart (D(s,t))`. -/
theorem double_sum_bounded_le_posPart (M : Nat) (D U : Fin M → Fin M → Rat)
    (hU0 : ∀ s t, 0 ≤ U s t) (hU1 : ∀ s t, U s t ≤ 1) :
    fsum M (fun s => fsum M (fun t => D s t * U s t)) ≤
      fsum M (fun s => fsum M (fun t => posPart (D s t))) := by
  apply fsum_le; intro s
  apply fsum_le; intro t
  unfold posPart
  by_cases h : 0 ≤ D s t
  · simp only [h, ↓reduceIte]
    have := Rat.mul_nonneg h (show 0 ≤ 1 - U s t by have := hU1 s t; grind)
    grind
  · simp only [h, ↓reduceIte]
    have := Rat.mul_nonneg (show 0 ≤ -D s t by grind) (hU0 s t)
    grind

/-- Exact bilinear expansion of `⟨g_u, q_P⟩` on any finite piecewise-constant trajectory `u`
with cell lifetime weights `w_s`, survival weights `P_t`, and rotated-payoff time nodes `s̄_s`:
  `g_u = ∑_s w_s ((1 - s̄_s) A^T u_s - s̄_s A u_s)`,
  `q_P = ∑_t 2 P_t u_t`,
gives `⟨g_u, q_P⟩ = ∑_{s,t} K_P(s, t) * (u_s^T A u_t)` where
  `K_P(s, t) = 2 w_s (1 - s̄_s) P_t - 2 P_s w_t s̄_t`. -/
theorem scalar_kernel_bilinear_identity (n M : Nat) (A : Fin n → Fin n → Rat)
    (w P sbar : Fin M → Rat) (u : Fin M → Fin n → Rat) :
    let g_u : Fin n → Rat := fun i =>
      fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u s) i - sbar s * matVec n A (u s) i))
    let q_P : Fin n → Rat := fun i =>
      fsum M (fun t => 2 * P t * u t i)
    let K_P : Fin M → Fin M → Rat := fun s t =>
      2 * w s * (1 - sbar s) * P t - 2 * P s * w t * sbar t
    dot n g_u q_P = fsum M (fun s => fsum M (fun t => K_P s t * bilin n A (u s) (u t))) := by
  intro g_u q_P K_P
  -- Expand dot n g_u q_P as double sum over s, t of inner product in Fin n
  have hexp : dot n g_u q_P =
      fsum M (fun s => fsum M (fun t =>
        2 * w s * (1 - sbar s) * P t * dot n (matTVec n A (u s)) (u t) -
        2 * w s * sbar s * P t * dot n (matVec n A (u s)) (u t))) := by
    unfold dot g_u q_P
    -- Pull fsum M s and fsum M t outside fsum n i
    have hpull : fsum n (fun i =>
        fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u s) i - sbar s * matVec n A (u s) i)) *
        fsum M (fun t => 2 * P t * u t i)) =
        fsum n (fun i => fsum M (fun s => fsum M (fun t =>
          2 * w s * (1 - sbar s) * P t * (matTVec n A (u s) i * u t i) -
          2 * w s * sbar s * P t * (matVec n A (u s) i * u t i)))) := by
      apply fsum_congr; intro i
      rw [← fsum_mul_right]
      apply fsum_congr; intro s
      rw [← fsum_mul_left]
      apply fsum_congr; intro t
      grind
    rw [hpull, fsum_swap n M]
    apply fsum_congr; intro s
    rw [fsum_swap n M]
    apply fsum_congr; intro t
    rw [fsum_sub, fsum_mul_left, fsum_mul_left]
  rw [hexp]
  -- Split into first and second double sums, rewrite dot n (matTVec ..) and swap (s,t) in the second
  have hsplit :
      fsum M (fun s => fsum M (fun t =>
        2 * w s * (1 - sbar s) * P t * dot n (matTVec n A (u s)) (u t) -
        2 * w s * sbar s * P t * dot n (matVec n A (u s)) (u t))) =
      fsum M (fun s => fsum M (fun t =>
        2 * w s * (1 - sbar s) * P t * bilin n A (u s) (u t))) -
      fsum M (fun s => fsum M (fun t =>
        2 * w s * sbar s * P t * bilin n A (u t) (u s))) := by
    have h1 : fsum M (fun s => fsum M (fun t =>
        2 * w s * (1 - sbar s) * P t * dot n (matTVec n A (u s)) (u t) -
        2 * w s * sbar s * P t * dot n (matVec n A (u s)) (u t))) =
        fsum M (fun s =>
          fsum M (fun t => 2 * w s * (1 - sbar s) * P t * bilin n A (u s) (u t)) -
          fsum M (fun t => 2 * w s * sbar s * P t * bilin n A (u t) (u s))) := by
      apply fsum_congr; intro s
      rw [← fsum_sub]
      apply fsum_congr; intro t
      rw [dot_matTVec, dot_comm n (matVec n A (u s)) (u t)]
      rfl
    rw [h1, fsum_sub]
  rw [hsplit]
  -- Swap (s, t) in the second double sum!
  rw [fsum_swap M M (fun s t => 2 * w s * sbar s * P t * bilin n A (u t) (u s))]
  rw [← fsum_sub]
  apply fsum_congr; intro s
  rw [← fsum_sub]
  apply fsum_congr; intro t
  unfold K_P
  grind

/-- **Theorem 2.3 (Scalar Kernel Reduction — Exact Discrete / Piecewise-Constant Form)**:
At any Clarke stationary point `p` satisfying
  - stationarity at `q_P`: `⟨g_u - S p, q_P - p⟩ ≥ 0`,
  - IBP bound: `M_0 - (S p)^T q_P - ⟨g_u, p⟩ ≤ 0`,
the unilateral regret `M_0 - p^T A p` is bounded by `⟨g_u, q_P⟩ = ∑_{s,t} K_P(s, t) (u_s^T A u_t)`. -/
theorem scalar_kernel_reduction (n M : Nat) (A : Fin n → Fin n → Rat)
    (w P sbar : Fin M → Rat) (u : Fin M → Fin n → Rat) (p : Fin n → Rat) (M0 : Rat)
    (hclarke :
      let g_u : Fin n → Rat := fun i =>
        fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u s) i - sbar s * matVec n A (u s) i))
      let q_P : Fin n → Rat := fun i => fsum M (fun t => 2 * P t * u t i)
      0 ≤ dot n (fun i => g_u i - matVec n (symPart n A) p i) (fun i => q_P i - p i))
    (hibp :
      let g_u : Fin n → Rat := fun i =>
        fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u s) i - sbar s * matVec n A (u s) i))
      let q_P : Fin n → Rat := fun i => fsum M (fun t => 2 * P t * u t i)
      M0 - dot n (matVec n (symPart n A) p) q_P - dot n g_u p ≤ 0) :
    let K_P : Fin M → Fin M → Rat := fun s t =>
      2 * w s * (1 - sbar s) * P t - 2 * P s * w t * sbar t
    M0 - bilin n A p p ≤ fsum M (fun s => fsum M (fun t => K_P s t * bilin n A (u s) (u t))) := by
  intro K_P
  let g_u : Fin n → Rat := fun i =>
    fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u s) i - sbar s * matVec n A (u s) i))
  let q_P : Fin n → Rat := fun i => fsum M (fun t => 2 * P t * u t i)
  have hkern := scalar_kernel_bilinear_identity n M A w P sbar u
  have hexp :
      dot n (fun i => g_u i - matVec n (symPart n A) p i) (fun i => q_P i - p i) =
      dot n g_u q_P - dot n g_u p - dot n (matVec n (symPart n A) p) q_P +
      bilin n (symPart n A) p p := by
    rw [dot_sub_left, dot_sub_right, dot_sub_right]
    have hdiag : dot n (matVec n (symPart n A) p) p = bilin n (symPart n A) p p := by
      rw [dot_comm]; rfl
    rw [hdiag]; grind
  have hsym := bilin_symPart_diag n A p
  have hcl : 0 ≤ dot n g_u q_P - dot n g_u p - dot n (matVec n (symPart n A) p) q_P +
                 bilin n A p p := by
    rw [← hsym, ← hexp]; exact hclarke
  have hibp' : M0 - dot n (matVec n (symPart n A) p) q_P - dot n g_u p ≤ 0 := hibp
  have hreg : M0 - bilin n A p p ≤ dot n g_u q_P := by grind
  rw [hkern] at hreg
  exact hreg

/-- **Lemma 4.2 (Approximate Kernel Closure)**:
Combines:
  - approximate stationarity at `q_P`: `regP ≤ qTerm + eps_kkt + eps_tel`,
  - `K` auxiliary hedging strategies with weights `y_m ≥ 0` (`Y = ∑ y_m`) and regrets `regQ m ≤ 1 - hedgeSelf m`,
  - kernel residual bound: `qTerm - ∑_m y_m * hedgeSelf m ≤ I_ub`,
to certify that any `R_min` bounded above by `regP` and all `regQ m` satisfies
  `(1 + Y) * R_min ≤ Y + I_ub + eps_kkt + eps_tel`,
and hence `R_min ≤ (Y + I_ub + eps_kkt + eps_tel) / (1 + Y)`. -/
theorem approximate_kernel_closure (K : Nat)
    (y regQ hedgeSelf : Fin K → Rat)
    (regP qTerm I_ub eps_kkt eps_tel R_min : Rat)
    (hy_nn : ∀ m, 0 ≤ y m)
    (hR_P : R_min ≤ regP)
    (hR_Q : ∀ m, R_min ≤ regQ m)
    (hregP_ub : regP ≤ qTerm + eps_kkt + eps_tel)
    (hregQ_ub : ∀ m, regQ m ≤ 1 - hedgeSelf m)
    (hresid : qTerm - fsum K (fun m => y m * hedgeSelf m) ≤ I_ub) :
    let Y := fsum K y
    (1 + Y) * R_min ≤ Y + I_ub + eps_kkt + eps_tel ∧
    R_min ≤ (Y + I_ub + eps_kkt + eps_tel) / (1 + Y) := by
  intro Y
  have hY_nn : 0 ≤ Y := fsum_nonneg K y hy_nn
  have h1Y_pos : 0 < 1 + Y := by grind
  have hQ_sum : Y * R_min ≤ fsum K (fun m => y m * regQ m) :=
    weighted_sum_ge_mul_min K y regQ R_min hy_nn hR_Q
  have hQ_ub : fsum K (fun m => y m * regQ m) ≤ Y - fsum K (fun m => y m * hedgeSelf m) := by
    have h1 : fsum K (fun m => y m * regQ m) ≤ fsum K (fun m => y m * (1 - hedgeSelf m)) := by
      apply fsum_le; intro m
      have := Rat.mul_nonneg (hy_nn m) (show 0 ≤ (1 - hedgeSelf m) - regQ m by have := hregQ_ub m; grind)
      grind
    have h2 : fsum K (fun m => y m * (1 - hedgeSelf m)) =
              fsum K y - fsum K (fun m => y m * hedgeSelf m) := by
      rw [← fsum_sub]; apply fsum_congr; intro m; grind
    rw [h2] at h1
    exact h1
  have hmul : (1 + Y) * R_min ≤ Y + I_ub + eps_kkt + eps_tel := by grind
  have hdiv : R_min ≤ (Y + I_ub + eps_kkt + eps_tel) / (1 + Y) := by
    have h := rat_div_le_div_of_le hmul h1Y_pos
    have hid : ((1 + Y) * R_min) / (1 + Y) = R_min := by grind
    rw [hid] at h
    exact h
  exact ⟨hmul, hdiv⟩

/-- Helper linear-averaging kernel-residual bound for any family of `[0, 1]`-bounded matrices
`U_j(s, t)` on a discrete grid `Fin M`. (For the full bilinear convex-combination closure over
actual averaged trajectories `ū(s) = ∑_j μ_j u_j(s)` in Lemma 4.2, see
`lemma_4_2_approximate_stationary_closure` below.) -/
theorem averaged_kernel_residual_bound (J K M : Nat)
    (μ : Fin J → Rat) (y : Fin K → Rat)
    (lam : Fin K → Fin M → Rat)
    (Kp : Fin M → Fin M → Rat)
    (U : Fin J → Fin M → Fin M → Rat)
    (hμnn : ∀ j, 0 ≤ μ j) (hμsum : fsum J μ = 1)
    (hU0 : ∀ j s t, 0 ≤ U j s t) (hU1 : ∀ j s t, U j s t ≤ 1) :
    let W : Fin M → Fin M → Rat := fun s t => fsum K (fun m => y m * (lam m s * lam m t))
    let qTerm := fsum J (fun j => μ j * fsum M (fun s => fsum M (fun t => Kp s t * U j s t)))
    let hedgeSelf : Fin K → Rat := fun m =>
      fsum J (fun j => μ j * fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * U j s t)))
    qTerm - fsum K (fun m => y m * hedgeSelf m) ≤
      fsum M (fun s => fsum M (fun t => posPart (Kp s t - W s t))) := by
  intro W qTerm hedgeSelf
  -- Define averaged matrix Ubar(s, t) = ∑_j μ_j U_j(s, t) ∈ [0, 1]
  let Ubar : Fin M → Fin M → Rat := fun s t => fsum J (fun j => μ j * U j s t)
  have hUbar0 : ∀ s t, 0 ≤ Ubar s t := by
    intro s t; apply fsum_nonneg; intro j; exact Rat.mul_nonneg (hμnn j) (hU0 j s t)
  have hUbar1 : ∀ s t, Ubar s t ≤ 1 := by
    intro s t
    calc fsum J (fun j => μ j * U j s t)
      _ ≤ fsum J μ := by
          apply fsum_le; intro j
          have := Rat.mul_nonneg (hμnn j) (show 0 ≤ 1 - U j s t by have := hU1 j s t; grind)
          grind
      _ = 1 := hμsum
  -- Pull ∑_j μ_j inside the (s, t) sums for qTerm
  have hq : qTerm = fsum M (fun s => fsum M (fun t => Kp s t * Ubar s t)) := by
    unfold qTerm Ubar
    have h1 : fsum J (fun j => μ j * fsum M (fun s => fsum M (fun t => Kp s t * U j s t))) =
              fsum J (fun j => fsum M (fun s => fsum M (fun t => μ j * (Kp s t * U j s t)))) := by
      apply fsum_congr; intro j; rw [← fsum_mul_left]
      apply fsum_congr; intro s; rw [← fsum_mul_left]
    rw [h1, fsum_swap J M]
    apply fsum_congr; intro s
    rw [fsum_swap J M]
    apply fsum_congr; intro t
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  -- Pull ∑_m y_m and ∑_j μ_j inside the (s, t) sums for ∑_m y_m hedgeSelf m
  have hh : fsum K (fun m => y m * hedgeSelf m) =
            fsum M (fun s => fsum M (fun t => W s t * Ubar s t)) := by
    unfold hedgeSelf W Ubar
    have h1 : fsum K (fun m => y m * fsum J (fun j => μ j *
                fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * U j s t)))) =
              fsum K (fun m => fsum M (fun s => fsum M (fun t =>
                (y m * (lam m s * lam m t)) * fsum J (fun j => μ j * U j s t)))) := by
      apply fsum_congr; intro m
      have hinner :
          fsum J (fun j => μ j * fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * U j s t))) =
          fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * fsum J (fun j => μ j * U j s t))) := by
        have ha : fsum J (fun j => μ j * fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * U j s t))) =
                  fsum J (fun j => fsum M (fun s => fsum M (fun t => μ j * ((lam m s * lam m t) * U j s t)))) := by
          apply fsum_congr; intro j; rw [← fsum_mul_left]
          apply fsum_congr; intro s; rw [← fsum_mul_left]
        rw [ha, fsum_swap J M]
        apply fsum_congr; intro s
        rw [fsum_swap J M]
        apply fsum_congr; intro t
        rw [← fsum_mul_left]
        apply fsum_congr; intro j; grind
      rw [hinner, ← fsum_mul_left]
      apply fsum_congr; intro s
      rw [← fsum_mul_left]
      apply fsum_congr; intro t; grind
    rw [h1, fsum_swap K M]
    apply fsum_congr; intro s
    rw [fsum_swap K M]
    apply fsum_congr; intro t
    rw [← fsum_mul_right]
  rw [hq, hh, ← fsum_sub]
  have hcomb :
      fsum M (fun s => fsum M (fun t => Kp s t * Ubar s t) - fsum M (fun t => W s t * Ubar s t)) =
      fsum M (fun s => fsum M (fun t => (Kp s t - W s t) * Ubar s t)) := by
    apply fsum_congr; intro s
    rw [← fsum_sub]
    apply fsum_congr; intro t; grind
  rw [hcomb]
  exact double_sum_bounded_le_posPart M (fun s t => Kp s t - W s t) Ubar hUbar0 hUbar1

/-- Convex combination of `J` strategies in `Δ_n` remains in `Δ_n`. -/
def simplexAvg (n J : Nat) (μ : Simplex J) (u : Fin J → Simplex n) : Simplex n where
  val := fun i => fsum J (fun j => μ.val j * (u j).val i)
  nonneg := fun i => by
    apply fsum_nonneg; intro j
    exact Rat.mul_nonneg (μ.nonneg j) ((u j).nonneg i)
  sum_eq_one := by
    rw [fsum_swap]
    have h1 : fsum J (fun j => fsum n (fun i => μ.val j * (u j).val i)) = fsum J μ.val := by
      apply fsum_congr; intro j
      rw [fsum_mul_left, (u j).sum_eq_one]; grind
    rw [h1, μ.sum_eq_one]

/-- Linearity of `matVec` under weighted finite sums. -/
theorem matVec_fsum_smul (n J : Nat) (A : Fin n → Fin n → Rat)
    (μ : Fin J → Rat) (x : Fin J → Fin n → Rat) (i : Fin n) :
    matVec n A (fun k => fsum J (fun j => μ j * x j k)) i =
      fsum J (fun j => μ j * matVec n A (x j) i) := by
  unfold matVec
  have h1 : fsum n (fun k => A i k * fsum J (fun j => μ j * x j k)) =
            fsum n (fun k => fsum J (fun j => μ j * (A i k * x j k))) := by
    apply fsum_congr; intro k
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  rw [h1, fsum_swap]
  apply fsum_congr; intro j
  rw [← fsum_mul_left]

/-- Linearity of `matTVec` under weighted finite sums. -/
theorem matTVec_fsum_smul (n J : Nat) (A : Fin n → Fin n → Rat)
    (μ : Fin J → Rat) (x : Fin J → Fin n → Rat) (i : Fin n) :
    matTVec n A (fun k => fsum J (fun j => μ j * x j k)) i =
      fsum J (fun j => μ j * matTVec n A (x j) i) := by
  unfold matTVec
  have h1 : fsum n (fun k => A k i * fsum J (fun j => μ j * x j k)) =
            fsum n (fun k => fsum J (fun j => μ j * (A k i * x j k))) := by
    apply fsum_congr; intro k
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  rw [h1, fsum_swap]
  apply fsum_congr; intro j
  rw [← fsum_mul_left]

/-- Bilinear expansion of `(∑_s α_s v_s)^T A (∑_t α_t v_t) = ∑_{s,t} (α_s α_t) (v_s^T A v_t)`. -/
theorem bilin_weighted_self (n M : Nat) (A : Fin n → Fin n → Rat)
    (α : Fin M → Rat) (v : Fin M → Fin n → Rat) :
    bilin n A (fun i => fsum M (fun s => α s * v s i))
              (fun i => fsum M (fun t => α t * v t i)) =
      fsum M (fun s => fsum M (fun t => (α s * α t) * bilin n A (v s) (v t))) := by
  unfold bilin dot
  have hmv : ∀ i, matVec n A (fun k => fsum M (fun t => α t * v t k)) i =
                  fsum M (fun t => α t * matVec n A (v t) i) :=
    matVec_fsum_smul n M A α v
  have h1 : fsum n (fun i =>
      fsum M (fun s => α s * v s i) *
      matVec n A (fun k => fsum M (fun t => α t * v t k)) i) =
      fsum n (fun i => fsum M (fun s => fsum M (fun t =>
        (α s * α t) * (v s i * matVec n A (v t) i)))) := by
    apply fsum_congr; intro i
    rw [hmv i, ← fsum_mul_right]
    apply fsum_congr; intro s
    rw [← fsum_mul_left]
    apply fsum_congr; intro t; grind
  rw [h1, fsum_swap n M]
  apply fsum_congr; intro s
  rw [fsum_swap n M]
  apply fsum_congr; intro t
  rw [fsum_mul_left]

/-- **Lemma 4.2 (End-to-End Matrix-Level Approximate Stationary Closure)**:
Given a symmetric game `A ∈ [0, 1]^{n×n}`, an iterate `p`, `J` discrete trajectories
`u_j : Fin M → Δ_n`, convex weights `μ ∈ Δ_J`, profile weights `(w, P, s̄)`, and `K` hedging
densities `λ_m` with weights `y_m ≥ 0`:
defining the convex-averaged subgradient `ḡ = ∑_j μ_j g_j`, test strategy `q̄_P = ∑_j μ_j q_{P,j}`,
and hedging strategies `q̄_m = ∑_j μ_j q_{m,j}` (which all correspond linearly to the single
averaged trajectory `ū(s) = ∑_j μ_j u_j(s) ∈ Δ_n`), BOTH `⟨ḡ, q̄_P⟩` and `q̄_m^T A q̄_m` expand
bilinearly in `ū`, yielding
  `(1 + Y) R_min ≤ Y + I_+ + ε_kkt + ε_tel`,
where `Y = ∑_m y_m` and `I_+ = ∑_{s,t} (K_P(s,t) - W(s,t))_+`. -/
theorem lemma_4_2_approximate_stationary_closure (n J K M : Nat)
    (A : Fin n → Fin n → Rat) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (w P sbar : Fin M → Rat)
    (u : Fin J → Fin M → Simplex n) (μ : Simplex J)
    (y : Fin K → Rat) (hy_nn : ∀ m, 0 ≤ y m) (lam : Fin K → Fin M → Rat)
    (p : Fin n → Rat) (M0 eps_kkt eps_tel R_min : Rat) (regQ : Fin K → Rat)
    (hR_P : R_min ≤ M0 - bilin n A p p)
    (hR_Q : ∀ m, R_min ≤ regQ m)
    (hregQ_ub :
      let qm_j : Fin K → Fin J → Fin n → Rat := fun m j i =>
        fsum M (fun t => lam m t * (u j t).val i)
      let qmbar : Fin K → Fin n → Rat := fun m i => fsum J (fun j => μ.val j * qm_j m j i)
      ∀ m, regQ m ≤ 1 - bilin n A (qmbar m) (qmbar m))
    (hkkt :
      let g_j : Fin J → Fin n → Rat := fun j i =>
        fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i))
      let qP_j : Fin J → Fin n → Rat := fun j i => fsum M (fun t => 2 * P t * (u j t).val i)
      let gbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * g_j j i)
      let qPbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * qP_j j i)
      dot n (fun i => gbar i - matVec n (symPart n A) p i) (fun i => p i - qPbar i) ≤ eps_kkt)
    (hibp :
      let g_j : Fin J → Fin n → Rat := fun j i =>
        fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i))
      let qP_j : Fin J → Fin n → Rat := fun j i => fsum M (fun t => 2 * P t * (u j t).val i)
      let gbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * g_j j i)
      let qPbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * qP_j j i)
      M0 - dot n (matVec n (symPart n A) p) qPbar - dot n gbar p ≤ eps_tel) :
    let K_P : Fin M → Fin M → Rat := fun s t =>
      2 * w s * (1 - sbar s) * P t - 2 * P s * w t * sbar t
    let W : Fin M → Fin M → Rat := fun s t => fsum K (fun m => y m * (lam m s * lam m t))
    let Y := fsum K y
    let I_plus := fsum M (fun s => fsum M (fun t => posPart (K_P s t - W s t)))
    (1 + Y) * R_min ≤ Y + I_plus + eps_kkt + eps_tel ∧
    R_min ≤ (Y + I_plus + eps_kkt + eps_tel) / (1 + Y) := by
  intro K_P W Y I_plus
  -- Define averaged trajectory ū(s) ∈ Δ_n and per-trajectory / averaged objects
  let ubar : Fin M → Simplex n := fun s => simplexAvg n J μ (fun j => u j s)
  let g_j : Fin J → Fin n → Rat := fun j i =>
    fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i))
  let qP_j : Fin J → Fin n → Rat := fun j i => fsum M (fun t => 2 * P t * (u j t).val i)
  let qm_j : Fin K → Fin J → Fin n → Rat := fun m j i =>
    fsum M (fun t => lam m t * (u j t).val i)
  let gbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * g_j j i)
  let qPbar : Fin n → Rat := fun i => fsum J (fun j => μ.val j * qP_j j i)
  let qmbar : Fin K → Fin n → Rat := fun m i => fsum J (fun j => μ.val j * qm_j m j i)
  -- Linearity: ḡ = g(ū), q̄_P = q_P(ū), q̄_m = q_m(ū)
  have hgbar_eq : gbar = fun i =>
      fsum M (fun s => w s * ((1 - sbar s) * matTVec n A (ubar s).val i - sbar s * matVec n A (ubar s).val i)) := by
    funext i
    show fsum J (fun j => μ.val j * fsum M (fun s =>
      w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i))) = _
    have h1 : fsum J (fun j => μ.val j * fsum M (fun s =>
        w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i))) =
        fsum J (fun j => fsum M (fun s =>
        μ.val j * (w s * ((1 - sbar s) * matTVec n A (u j s).val i - sbar s * matVec n A (u j s).val i)))) := by
      apply fsum_congr; intro j; rw [← fsum_mul_left]
    rw [h1, fsum_swap]
    apply fsum_congr; intro s
    have hmt : matTVec n A (ubar s).val i =
        fsum J (fun j => μ.val j * matTVec n A (u j s).val i) :=
      matTVec_fsum_smul n J A μ.val (fun j => (u j s).val) i
    have hmv : matVec n A (ubar s).val i =
        fsum J (fun j => μ.val j * matVec n A (u j s).val i) :=
      matVec_fsum_smul n J A μ.val (fun j => (u j s).val) i
    rw [hmt, hmv]
    have h2 :
        w s * ((1 - sbar s) * fsum J (fun j => μ.val j * matTVec n A (u j s).val i) -
               sbar s * fsum J (fun j => μ.val j * matVec n A (u j s).val i)) =
        fsum J (fun j => μ.val j * (w s * ((1 - sbar s) * matTVec n A (u j s).val i -
                                           sbar s * matVec n A (u j s).val i))) := by
      rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub, ← fsum_mul_left]
      apply fsum_congr; intro j; grind
    exact h2.symm
  have hqPbar_eq : qPbar = fun i => fsum M (fun t => 2 * P t * (ubar t).val i) := by
    funext i
    show fsum J (fun j => μ.val j * fsum M (fun t => 2 * P t * (u j t).val i)) = _
    have h1 : fsum J (fun j => μ.val j * fsum M (fun t => 2 * P t * (u j t).val i)) =
              fsum J (fun j => fsum M (fun t => μ.val j * (2 * P t * (u j t).val i))) := by
      apply fsum_congr; intro j; rw [← fsum_mul_left]
    rw [h1, fsum_swap]
    apply fsum_congr; intro t
    change fsum J (fun j => μ.val j * (2 * P t * (u j t).val i)) =
           2 * P t * fsum J (fun j => μ.val j * (u j t).val i)
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  have hqmbar_eq : ∀ m, qmbar m = fun i => fsum M (fun t => lam m t * (ubar t).val i) := by
    intro m; funext i
    show fsum J (fun j => μ.val j * fsum M (fun t => lam m t * (u j t).val i)) = _
    have h1 : fsum J (fun j => μ.val j * fsum M (fun t => lam m t * (u j t).val i)) =
              fsum J (fun j => fsum M (fun t => μ.val j * (lam m t * (u j t).val i))) := by
      apply fsum_congr; intro j; rw [← fsum_mul_left]
    rw [h1, fsum_swap]
    apply fsum_congr; intro t
    change fsum J (fun j => μ.val j * (lam m t * (u j t).val i)) =
           lam m t * fsum J (fun j => μ.val j * (u j t).val i)
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  -- Step 1: Reg(p) ≤ ⟨ḡ, q̄_P⟩ + ε_kkt + ε_tel
  have hregP_ub : M0 - bilin n A p p ≤ dot n gbar qPbar + eps_kkt + eps_tel := by
    have hexp :
        dot n (fun i => gbar i - matVec n (symPart n A) p i) (fun i => p i - qPbar i) =
        dot n gbar p - dot n gbar qPbar - bilin n (symPart n A) p p +
        dot n (matVec n (symPart n A) p) qPbar := by
      rw [dot_sub_left, dot_sub_right, dot_sub_right]
      have hdiag : dot n (matVec n (symPart n A) p) p = bilin n (symPart n A) p p := by
        rw [dot_comm]; rfl
      rw [hdiag]; grind
    have hsym := bilin_symPart_diag n A p
    have hkkt' : dot n gbar p - dot n gbar qPbar - bilin n A p p +
                 dot n (matVec n (symPart n A) p) qPbar ≤ eps_kkt := by
      rw [← hsym, ← hexp]; exact hkkt
    have hibp' : M0 - dot n (matVec n (symPart n A) p) qPbar - dot n gbar p ≤ eps_tel := hibp
    grind
  -- Step 2: Bilinear expansion of ⟨ḡ, q̄_P⟩ and q̄_m^T A q̄_m in ū, giving kernel residual bound ≤ I_+
  let Ubar : Fin M → Fin M → Rat := fun s t => bilin n A (ubar s).val (ubar t).val
  have hUbar0 : ∀ s t, 0 ≤ Ubar s t := fun s t => (bilin_bounds n A hA0 hA1 (ubar s) (ubar t)).1
  have hUbar1 : ∀ s t, Ubar s t ≤ 1 := fun s t => (bilin_bounds n A hA0 hA1 (ubar s) (ubar t)).2
  have hqTerm : dot n gbar qPbar = fsum M (fun s => fsum M (fun t => K_P s t * Ubar s t)) := by
    rw [hgbar_eq, hqPbar_eq]
    exact scalar_kernel_bilinear_identity n M A w P sbar (fun s => (ubar s).val)
  have hhedge : ∀ m, bilin n A (qmbar m) (qmbar m) =
      fsum M (fun s => fsum M (fun t => (lam m s * lam m t) * Ubar s t)) := by
    intro m; rw [hqmbar_eq m]
    exact bilin_weighted_self n M A (lam m) (fun s => (ubar s).val)
  have hWsum : fsum K (fun m => y m * bilin n A (qmbar m) (qmbar m)) =
      fsum M (fun s => fsum M (fun t => W s t * Ubar s t)) := by
    have h1 : fsum K (fun m => y m * bilin n A (qmbar m) (qmbar m)) =
              fsum K (fun m => fsum M (fun s => fsum M (fun t =>
                (y m * (lam m s * lam m t)) * Ubar s t))) := by
      apply fsum_congr; intro m
      rw [hhedge m, ← fsum_mul_left]
      apply fsum_congr; intro s
      rw [← fsum_mul_left]
      apply fsum_congr; intro t; grind
    rw [h1, fsum_swap K M]
    apply fsum_congr; intro s
    rw [fsum_swap K M]
    apply fsum_congr; intro t
    rw [← fsum_mul_right]
  have hresid : dot n gbar qPbar - fsum K (fun m => y m * bilin n A (qmbar m) (qmbar m)) ≤ I_plus := by
    rw [hqTerm, hWsum, ← fsum_sub]
    have hcomb :
        fsum M (fun s => fsum M (fun t => K_P s t * Ubar s t) - fsum M (fun t => W s t * Ubar s t)) =
        fsum M (fun s => fsum M (fun t => (K_P s t - W s t) * Ubar s t)) := by
      apply fsum_congr; intro s
      rw [← fsum_sub]
      apply fsum_congr; intro t; grind
    rw [hcomb]
    exact double_sum_bounded_le_posPart M (fun s t => K_P s t - W s t) Ubar hUbar0 hUbar1
  exact approximate_kernel_closure K y regQ (fun m => bilin n A (qmbar m) (qmbar m))
    (M0 - bilin n A p p) (dot n gbar qPbar) I_plus eps_kkt eps_tel R_min
    hy_nn hR_P hR_Q hregP_ub hregQ_ub hresid

end SymmetricNash
