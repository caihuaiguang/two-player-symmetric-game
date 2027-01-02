/-
SymmetricNash/SignedIBP.lean — Lemma 4.1 (Signed IBP Telescoping & Unconditional Hölder-1/2 Transfer).

Formalizes all three parts of Lemma 4.1 completely over `Rat`:
  1. Piecewise IBP identity relating `M_0(p) - (S p)^T q_{P,j} - ⟨g_j, p⟩` to `E_IBP(j; p) + P(1) M_1(p)`.
  2. Exact signed telescoping identity:
       `E_IBP = ∑_{r=0}^{R-1} (P(τ_r) ξ_r(τ_r) - P(τ_{r+1}) ξ_r(τ_{r+1}))`.
  3. Unconditional Hölder-1/2 transfer in exact squared rational form (no square roots needed):
       `(max(0, ∑_j μ_j E_IBP(j)))^2 ≤ (4 n / w_min) * r_w(μ)`
     using Cauchy–Schwarz, the exact identity `(K - A)^2 - 4 K (1 - A) = K(K - 4) + 2 K A + A^2 ≥ 0`,
     and weighted Jensen's inequality `(∑ μ_j x_j)^2 ≤ ∑ μ_j x_j^2`.
-/
import SymmetricNash.FinSum
import SymmetricNash.KernelOpt

namespace SymmetricNash

/-- Weighted Jensen inequality for squares over `Rat`:
if `μ_j ≥ 0` and `∑ μ_j = 1`, then `(∑ μ_j x_j)^2 ≤ ∑ μ_j x_j^2`. -/
theorem weighted_jensen_sq (J : Nat) (μ x : Fin J → Rat)
    (hμnn : ∀ j, 0 ≤ μ j) (hμsum : fsum J μ = 1) :
    (fsum J (fun j => μ j * x j)) * (fsum J (fun j => μ j * x j)) ≤
      fsum J (fun j => μ j * (x j * x j)) := by
  have hnonneg :
      0 ≤ fsum J (fun i => fsum J (fun j => (μ i * μ j) * ((x i - x j) * (x i - x j)))) := by
    apply fsum_nonneg; intro i
    apply fsum_nonneg; intro j
    exact Rat.mul_nonneg (Rat.mul_nonneg (hμnn i) (hμnn j)) (sq_nonneg _)
  have hid :
      fsum J (fun i => fsum J (fun j => (μ i * μ j) * ((x i - x j) * (x i - x j)))) =
      2 * ((fsum J μ) * fsum J (fun j => μ j * (x j * x j)) -
           (fsum J (fun j => μ j * x j)) * (fsum J (fun j => μ j * x j))) := by
    have hexp : ∀ i j,
        (μ i * μ j) * ((x i - x j) * (x i - x j)) =
        (μ i * (x i * x i)) * μ j + μ i * (μ j * (x j * x j)) -
        2 * ((μ i * x i) * (μ j * x j)) := by
      intro i j; grind
    calc
      fsum J (fun i => fsum J (fun j => (μ i * μ j) * ((x i - x j) * (x i - x j))))
        = fsum J (fun i => fsum J (fun j =>
            ((μ i * (x i * x i)) * μ j + μ i * (μ j * (x j * x j))) -
            2 * ((μ i * x i) * (μ j * x j)))) := by
          apply fsum_congr; intro i; apply fsum_congr; intro j; exact hexp i j
      _ = fsum J (fun i =>
            fsum J (fun j => (μ i * (x i * x i)) * μ j) +
            fsum J (fun j => μ i * (μ j * (x j * x j))) -
            fsum J (fun j => 2 * ((μ i * x i) * (μ j * x j)))) := by
          apply fsum_congr; intro i; rw [fsum_sub, fsum_add]
      _ = fsum J (fun i =>
            (μ i * (x i * x i)) * fsum J μ +
            μ i * fsum J (fun j => μ j * (x j * x j)) -
            (2 * (μ i * x i)) * fsum J (fun j => μ j * x j)) := by
          apply fsum_congr; intro i
          rw [fsum_mul_left, fsum_mul_left]
          have h3 : fsum J (fun j => 2 * ((μ i * x i) * (μ j * x j))) =
                    (2 * (μ i * x i)) * fsum J (fun j => μ j * x j) := by
            rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
          rw [h3]
      _ = fsum J (fun i => (μ i * (x i * x i)) * fsum J μ) +
          fsum J (fun i => μ i * fsum J (fun j => μ j * (x j * x j))) -
          fsum J (fun i => (2 * (μ i * x i)) * fsum J (fun j => μ j * x j)) := by
          rw [fsum_sub, fsum_add]
      _ = (fsum J (fun i => μ i * (x i * x i))) * fsum J μ +
          (fsum J μ) * fsum J (fun j => μ j * (x j * x j)) -
          (2 * fsum J (fun i => μ i * x i)) * fsum J (fun j => μ j * x j) := by
          rw [fsum_mul_right, fsum_mul_right, fsum_mul_right, fsum_mul_left]
      _ = 2 * ((fsum J μ) * fsum J (fun j => μ j * (x j * x j)) -
               (fsum J (fun j => μ j * x j)) * (fsum J (fun j => μ j * x j))) := by
          grind
  rw [hμsum] at hid
  grind

/-- Helper: general telescoping sum for boundary-shifted differences on `R + 1` knots
(index `0` through `R`, with `R = k + 1` pieces). -/
def signedIBPRaw (k : Nat) (P M : Fin (k + 2) → Rat) (ellL ellR : Fin (k + 1) → Rat) : Rat :=
  (M 0 - ellL 0)
  - fsum k (fun r => P r.succ.castSucc * (ellL r.succ - ellR r.castSucc))
  - P (Fin.last (k + 1)) * (M (Fin.last (k + 1)) - ellR (Fin.last k))

/-- Telescoped form of the signed IBP defect using `ξ_r(τ_r) = M(τ_r) - ℓ_{i_r}(τ_r)`
and `ξ_r(τ_{r+1}) = M(τ_{r+1}) - ℓ_{i_r}(τ_{r+1})`. -/
def signedIBPTel (k : Nat) (P M : Fin (k + 2) → Rat) (ellL ellR : Fin (k + 1) → Rat) : Rat :=
  fsum (k + 1) (fun r =>
    P r.castSucc * (M r.castSucc - ellL r) - P r.succ * (M r.succ - ellR r))

/-- **Lemma 4.1(2) — Exact Signed IBP Telescoping Identity**:
When `P(0) = 1`, the interior jump defect `signedIBPRaw` equals `signedIBPTel` identically. -/
theorem signedIBP_telescoping (k : Nat) (P M : Fin (k + 2) → Rat) (ellL ellR : Fin (k + 1) → Rat)
    (hP0 : P 0 = 1) :
    signedIBPRaw k P M ellL ellR = signedIBPTel k P M ellL ellR := by
  induction k with
  | zero =>
    unfold signedIBPRaw signedIBPTel
    simp only [fsum]
    have hlast0 : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
    have h0 : (Fin.castSucc (0 : Fin 1) : Fin 2) = 0 := Fin.ext rfl
    have h1 : (Fin.succ (0 : Fin 1) : Fin 2) = Fin.last 1 := Fin.ext rfl
    rw [hlast0, h0, h1, hP0]
    grind
  | succ k ih =>
    let P' : Fin (k + 2) → Rat := fun i => P i.castSucc
    let M' : Fin (k + 2) → Rat := fun i => M i.castSucc
    let ellL' : Fin (k + 1) → Rat := fun r => ellL r.castSucc
    let ellR' : Fin (k + 1) → Rat := fun r => ellR r.castSucc
    have hP'0 : P' 0 = 1 := by
      show P (Fin.castSucc (0 : Fin (k + 2))) = 1
      have : (Fin.castSucc (0 : Fin (k + 2)) : Fin (k + 3)) = 0 := Fin.ext rfl
      rw [this]; exact hP0
    have hih := ih P' M' ellL' ellR' hP'0
    unfold signedIBPRaw signedIBPTel at hih ⊢
    -- Step only the outer `fsum (k+1)` and `fsum (k+2)` in the goal, leaving `hih` intact
    rw [fsum, fsum]
    have h_zero_eq : M' 0 - ellL' 0 = M 0 - ellL 0 := by
      have h1 : (Fin.castSucc (0 : Fin (k + 2)) : Fin (k + 3)) = 0 := Fin.ext rfl
      have h2 : (Fin.castSucc (0 : Fin (k + 1)) : Fin (k + 2)) = 0 := Fin.ext rfl
      show M (Fin.castSucc 0) - ellL (Fin.castSucc 0) = M 0 - ellL 0
      rw [h1, h2]
    have h_sum_jump :
        fsum k (fun r => P' r.succ.castSucc * (ellL' r.succ - ellR' r.castSucc)) =
        fsum k (fun r => P r.castSucc.succ.castSucc * (ellL r.castSucc.succ - ellR r.castSucc.castSucc)) := by
      apply fsum_congr; intro r
      have h1 : (r.succ.castSucc.castSucc : Fin (k + 3)) = r.castSucc.succ.castSucc := Fin.ext rfl
      have h2 : (r.succ.castSucc : Fin (k + 2)) = r.castSucc.succ := Fin.ext rfl
      have h3 : (r.castSucc.castSucc : Fin (k + 2)) = r.castSucc.castSucc := Fin.ext rfl
      show P r.succ.castSucc.castSucc * (ellL r.succ.castSucc - ellR r.castSucc.castSucc) = _
      rw [h1, h2, h3]
    have h_sum_tel :
        fsum (k + 1) (fun r =>
          P' r.castSucc * (M' r.castSucc - ellL' r) - P' r.succ * (M' r.succ - ellR' r)) =
        fsum (k + 1) (fun r =>
          P r.castSucc.castSucc * (M r.castSucc.castSucc - ellL r.castSucc) -
          P r.castSucc.succ * (M r.castSucc.succ - ellR r.castSucc)) := by
      apply fsum_congr; intro r
      have h1 : (r.castSucc.castSucc : Fin (k + 3)) = r.castSucc.castSucc := Fin.ext rfl
      have h2 : (r.succ.castSucc : Fin (k + 3)) = r.castSucc.succ := Fin.ext rfl
      show P r.castSucc.castSucc * (M r.castSucc.castSucc - ellL r.castSucc) -
           P r.succ.castSucc * (M r.succ.castSucc - ellR r.castSucc) = _
      rw [h1, h2]
    have h_mid_P : P' (Fin.last (k + 1)) = P (Fin.last k).succ.castSucc := by
      show P (Fin.last (k + 1)).castSucc = P (Fin.last k).succ.castSucc
      exact congrArg P (Fin.ext rfl)
    have h_mid_P2 : P (Fin.last (k + 1)).castSucc = P (Fin.last k).succ.castSucc :=
      congrArg P (Fin.ext rfl)
    have h_mid_M : M' (Fin.last (k + 1)) = M (Fin.last (k + 1)).castSucc :=
      congrArg M (Fin.ext rfl)
    have h_mid_ellR : ellR' (Fin.last k) = ellR (Fin.last k).castSucc := rfl
    have h_last_ellL : ellL (Fin.last k).succ = ellL (Fin.last (k + 1)) :=
      congrArg ellL (Fin.ext rfl)
    have h_last_P : P (Fin.last (k + 1)).succ = P (Fin.last (k + 2)) :=
      congrArg P (Fin.ext rfl)
    have h_last_M : M (Fin.last (k + 1)).succ = M (Fin.last (k + 2)) :=
      congrArg M (Fin.ext rfl)
    rw [h_zero_eq, h_sum_jump, h_sum_tel, h_mid_P, h_mid_M, h_mid_ellR] at hih
    rw [h_mid_P2, h_last_ellL, h_last_P, h_last_M]
    grind

/-- **Lemma 4.1(1) — Piecewise Integration-by-Parts Identity**:
If on each piece `r`, `intW r = P(r) ellL r - P(r+1) ellR r - quadTerm r`, then
`M(0) - ∑ quadTerm r - ∑ intW r = signedIBPRaw + P(R) M(R)`, which is `≤ signedIBPRaw`
whenever `P(R) ≥ 0` and `M(R) ≤ 0`. -/
theorem piecewise_ibp_identity (k : Nat) (P M : Fin (k + 2) → Rat)
    (ellL ellR intW quadTerm : Fin (k + 1) → Rat)
    (hP0 : P 0 = 1)
    (hpiece : ∀ r, intW r = P r.castSucc * ellL r - P r.succ * ellR r - quadTerm r) :
    M 0 - fsum (k + 1) quadTerm - fsum (k + 1) intW =
      signedIBPRaw k P M ellL ellR + P (Fin.last (k + 1)) * M (Fin.last (k + 1)) := by
  have htel := signedIBP_telescoping k P M ellL ellR hP0
  rw [htel]
  unfold signedIBPTel
  have hPM_tel : ∀ n (f : Fin (n + 1) → Rat),
      fsum n (fun r => f r.castSucc - f r.succ) = f 0 - f (Fin.last n) := by
    intro n f
    induction n with
    | zero =>
      simp only [fsum]
      have : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
      rw [this]; grind
    | succ n ih =>
      simp only [fsum]
      have hsub := ih (fun i => f i.castSucc)
      have h0 : (Fin.castSucc (0 : Fin (n + 1)) : Fin (n + 2)) = 0 := Fin.ext rfl
      have hmid : (Fin.last n).castSucc = (Fin.last n).castSucc := rfl
      have hsucc : ∀ r : Fin n, (r.succ.castSucc : Fin (n + 2)) = r.castSucc.succ := fun _ => Fin.ext rfl
      have hsum_eq : fsum n (fun r => f r.castSucc.castSucc - f r.castSucc.succ) =
                     fsum n (fun r => f r.castSucc.castSucc - f r.succ.castSucc) := by
        apply fsum_congr; intro r; rw [hsucc r]
      have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [hsum_eq, hsub, h0, hlast_eq]
      grind
  have hMsum := hPM_tel (k + 1) (fun i => P i * M i)
  have hcombine :
      fsum (k + 1) (fun r => P r.castSucc * (M r.castSucc - ellL r) - P r.succ * (M r.succ - ellR r)) +
      fsum (k + 1) quadTerm + fsum (k + 1) intW =
      fsum (k + 1) (fun r => P r.castSucc * M r.castSucc - P r.succ * M r.succ) := by
    rw [← fsum_add, ← fsum_add]
    apply fsum_congr; intro r
    have hr := hpiece r
    grind
  rw [hMsum, hP0] at hcombine
  grind

theorem piecewise_ibp_le (k : Nat) (P M : Fin (k + 2) → Rat)
    (ellL ellR intW quadTerm : Fin (k + 1) → Rat)
    (hP0 : P 0 = 1) (hPR : 0 ≤ P (Fin.last (k + 1))) (hMR : M (Fin.last (k + 1)) ≤ 0)
    (hpiece : ∀ r, intW r = P r.castSucc * ellL r - P r.succ * ellR r - quadTerm r) :
    M 0 - fsum (k + 1) quadTerm - fsum (k + 1) intW ≤ signedIBPRaw k P M ellL ellR := by
  rw [piecewise_ibp_identity k P M ellL ellR intW quadTerm hP0 hpiece]
  have hneg : P (Fin.last (k + 1)) * M (Fin.last (k + 1)) ≤ 0 := by
    have := Rat.mul_nonneg hPR (show 0 ≤ -M (Fin.last (k + 1)) by grind)
    grind
  grind

/-- Core algebraic step of Lemma 4.1(3) (without square roots):
If `A ≥ 0`, `B ≥ 0`, `A + B ≤ 1`, `S ≥ 0`, `K ≥ 4`, and `S^2 ≤ K * B`, then
`(A + S)^2 ≤ K * (A + B)`. -/
theorem holder_absorb_linear (A B S K : Rat)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB1 : A + B ≤ 1)
    (hS : 0 ≤ S) (hK : 4 ≤ K) (hSsq : S * S ≤ K * B) :
    (A + S) * (A + S) ≤ K * (A + B) := by
  have hKpos : 0 ≤ K := by grind
  have hKA_pos : 0 ≤ K - A := by grind
  -- Key identity: (K - A)^2 - 4 K (1 - A) = K(K - 4) + 2 K A + A^2 ≥ 0
  have h4KB_le : 4 * (K * B) ≤ (K - A) * (K - A) := by
    have hB_le : B ≤ 1 - A := by grind
    have h1 : 4 * (K * B) ≤ 4 * (K * (1 - A)) := by
      have := Rat.mul_nonneg hKpos (show 0 ≤ (1 - A) - B by grind)
      grind
    have h2 : 0 ≤ K * (K - 4) := Rat.mul_nonneg hKpos (show 0 ≤ K - 4 by grind)
    have h3 : 0 ≤ 2 * (K * A) := by
      have := Rat.mul_nonneg hKpos hA; grind
    have h4 : 0 ≤ A * A := sq_nonneg A
    have h5 : (K - A) * (K - A) - 4 * (K * (1 - A)) = K * (K - 4) + 2 * (K * A) + A * A := by grind
    grind
  have h2S_le : 2 * S ≤ K - A := by
    -- If 2 S > K - A ≥ 0, then (2 S)^2 > (K - A)^2 ≥ 4 K B ≥ 4 S^2, contradiction!
    apply Classical.byContradiction
    intro hgt
    have hdiff : 0 < 2 * S - (K - A) := by grind
    have hsum : 0 < 2 * S + (K - A) := by grind
    have hprod := Rat.mul_pos hdiff hsum
    have hsq_gt : (K - A) * (K - A) < 4 * (S * S) := by grind
    grind
  have hlin : A * A + 2 * (A * S) ≤ K * A := by
    have := Rat.mul_nonneg hA (show 0 ≤ (K - A) - 2 * S by grind)
    grind
  grind

/-- Single-trajectory Hölder-1/2 transfer (Lemma 4.1(3), single `j`, squared rational form):
Given `R ≤ n` pieces (`n ≥ 1`), survival values `0 ≤ P(r+1) ≤ P(r) ≤ 1`,
piece minima `0 ≤ m_r ≤ ξ_R(r)`, left gaps `σ_r = ξ_L(r) - m_r ≥ 0`,
density floor `0 < w_min ≤ 1`, and residual `r_w ≤ 1` dominating
`∑ ((P(r) - P(r+1)) m_r + (w_min / 4) σ_r^2)`, we have
`(posPart E)^2 ≤ (4 * n / w_min) * r_w`. -/
theorem single_trajectory_holder_sq (n R : Nat) (hn : 1 ≤ n) (hRn : R ≤ n)
    (w_min r_w : Rat) (hwpos : 0 < w_min) (hw1 : w_min ≤ 1) (hrw1 : r_w ≤ 1)
    (P_L P_R xi_L xi_R m σ : Fin R → Rat)
    (hPR_nn : ∀ r, 0 ≤ P_R r) (hP_dec : ∀ r, P_R r ≤ P_L r) (hPL_le1 : ∀ r, P_L r ≤ 1)
    (hm_nn : ∀ r, 0 ≤ m r) (hm_le : ∀ r, m r ≤ xi_R r)
    (hσ_nn : ∀ r, 0 ≤ σ r) (hxiL : ∀ r, xi_L r = m r + σ r)
    (hrw_ge : fsum R (fun r => (P_L r - P_R r) * m r + (w_min / 4) * (σ r * σ r)) ≤ r_w) :
    let E := fsum R (fun r => P_L r * xi_L r - P_R r * xi_R r)
    (posPart E) * (posPart E) ≤ (4 * (n : Rat) / w_min) * r_w := by
  intro E
  let a : Fin R → Rat := fun r => (P_L r - P_R r) * m r
  let b : Fin R → Rat := fun r => (w_min / 4) * (σ r * σ r)
  let A := fsum R a
  let B := fsum R b
  let S := fsum R σ
  let K := 4 * (n : Rat) / w_min
  have hA_nn : 0 ≤ A := by
    apply fsum_nonneg; intro r
    exact Rat.mul_nonneg (by have := hP_dec r; grind) (hm_nn r)
  have hB_nn : 0 ≤ B := by
    apply fsum_nonneg; intro r
    exact Rat.mul_nonneg (by grind) (sq_nonneg _)
  have hS_nn : 0 ≤ S := fsum_nonneg R σ hσ_nn
  have hAB_le_rw : A + B ≤ r_w := by
    have : A + B = fsum R (fun r => a r + b r) := (fsum_add R a b).symm
    rw [this]; exact hrw_ge
  have hAB1 : A + B ≤ 1 := by grind
  have hn_ge1 : (1 : Rat) ≤ (n : Rat) := by exact_mod_cast hn
  have hR_le_n : (R : Rat) ≤ (n : Rat) := by exact_mod_cast hRn
  have hK_ge4 : 4 ≤ K := by
    show 4 ≤ 4 * (n : Rat) / w_min
    have h1 : 4 * w_min ≤ 4 * (n : Rat) := by grind
    have h2 : 4 = (4 * w_min) / w_min := by grind
    have h3 := rat_div_le_div_of_le h1 hwpos
    grind
  -- E ≤ A + S
  have hE_le : E ≤ A + S := by
    have hAS : A + S = fsum R (fun r => (P_L r - P_R r) * m r + σ r) := (fsum_add R a σ).symm
    rw [hAS]
    apply fsum_le; intro r
    have h1 : P_R r * m r ≤ P_R r * xi_R r := by
      have := Rat.mul_nonneg (hPR_nn r) (show 0 ≤ xi_R r - m r by have := hm_le r; grind)
      grind
    have h2 : P_L r * σ r ≤ σ r := by
      have := Rat.mul_nonneg (show 0 ≤ 1 - P_L r by have := hPL_le1 r; grind) (hσ_nn r)
      grind
    have h3 := hxiL r
    have h4 : P_L r * xi_L r - P_R r * xi_R r =
              (P_L r - P_R r) * m r + P_L r * σ r - (P_R r * xi_R r - P_R r * m r) := by
      rw [h3]; grind
    grind
  -- S^2 ≤ K * B by Cauchy-Schwarz
  have hSsq : S * S ≤ K * B := by
    have hcs := sq_fsum_le_mul_fsum_sq R σ
    have hB_eq : B = (w_min / 4) * fsum R (fun r => σ r * σ r) := by
      unfold B b; exact fsum_mul_left R (w_min / 4) (fun r => σ r * σ r)
    have hsq_nn : 0 ≤ fsum R (fun r => σ r * σ r) := fsum_nonneg R _ (fun r => sq_nonneg (σ r))
    have hRn_mul : (R : Rat) * fsum R (fun r => σ r * σ r) ≤ (n : Rat) * fsum R (fun r => σ r * σ r) := by
      have := Rat.mul_nonneg (show 0 ≤ (n : Rat) - (R : Rat) by grind) hsq_nn
      grind
    have hKB_eq : K * B = (n : Rat) * fsum R (fun r => σ r * σ r) := by
      rw [hB_eq]; unfold K; grind
    grind
  have habsorb := holder_absorb_linear A B S K hA_nn hB_nn hAB1 hS_nn hK_ge4 hSsq
  have hK_nn : 0 ≤ K := by grind
  have hKrw : K * (A + B) ≤ K * r_w := by
    have := Rat.mul_nonneg hK_nn (show 0 ≤ r_w - (A + B) by grind)
    grind
  have hposE_le : posPart E ≤ A + S := by
    unfold posPart; split <;> grind
  have hposE_sq : posPart E * posPart E ≤ (A + S) * (A + S) := by
    have h1 := posPart_nonneg E
    have h2 : 0 ≤ (A + S) - posPart E := by grind
    have h3 : 0 ≤ (A + S) + posPart E := by grind
    have := Rat.mul_nonneg h2 h3
    grind
  grind

/-- **Lemma 4.1(3) — Averaged Hölder-1/2 Transfer across `μ ∈ Δ_J` (squared rational form)**:
If each trajectory `j` satisfies `(posPart (E j))^2 ≤ K * r_w j` with `K ≥ 0`, then
`(posPart (∑_j μ_j E_j))^2 ≤ K * (∑_j μ_j r_w_j)`. -/
theorem averaged_holder_transfer_sq (J : Nat) (μ E r_w : Fin J → Rat) (K : Rat)
    (hμnn : ∀ j, 0 ≤ μ j) (hμsum : fsum J μ = 1)
    (hsingle : ∀ j, (posPart (E j)) * (posPart (E j)) ≤ K * r_w j) :
    (posPart (fsum J (fun j => μ j * E j))) * (posPart (fsum J (fun j => μ j * E j))) ≤
      K * fsum J (fun j => μ j * r_w j) := by
  let pE : Fin J → Rat := fun j => posPart (E j)
  have havg_le : fsum J (fun j => μ j * E j) ≤ fsum J (fun j => μ j * pE j) := by
    apply fsum_le; intro j
    have := Rat.mul_nonneg (hμnn j) (show 0 ≤ pE j - E j by have := le_posPart (E j); grind)
    grind
  have havg_nn : 0 ≤ fsum J (fun j => μ j * pE j) := by
    apply fsum_nonneg; intro j
    exact Rat.mul_nonneg (hμnn j) (posPart_nonneg (E j))
  have hpos_le : posPart (fsum J (fun j => μ j * E j)) ≤ fsum J (fun j => μ j * pE j) := by
    unfold posPart; split <;> grind
  have hsq_le :
      posPart (fsum J (fun j => μ j * E j)) * posPart (fsum J (fun j => μ j * E j)) ≤
      (fsum J (fun j => μ j * pE j)) * (fsum J (fun j => μ j * pE j)) := by
    have h1 := posPart_nonneg (fsum J (fun j => μ j * E j))
    have h2 : 0 ≤ fsum J (fun j => μ j * pE j) - posPart (fsum J (fun j => μ j * E j)) := by grind
    have h3 : 0 ≤ fsum J (fun j => μ j * pE j) + posPart (fsum J (fun j => μ j * E j)) := by grind
    have := Rat.mul_nonneg h2 h3
    grind
  have hjensen := weighted_jensen_sq J μ pE hμnn hμsum
  have hstep :
      fsum J (fun j => μ j * (pE j * pE j)) ≤ fsum J (fun j => μ j * (K * r_w j)) := by
    apply fsum_le; intro j
    have := Rat.mul_nonneg (hμnn j) (show 0 ≤ K * r_w j - pE j * pE j by have := hsingle j; grind)
    grind
  have hKout : fsum J (fun j => μ j * (K * r_w j)) = K * fsum J (fun j => μ j * r_w j) := by
    rw [← fsum_mul_left]
    apply fsum_congr; intro j; grind
  grind

end SymmetricNash
