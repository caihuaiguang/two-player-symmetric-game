/-
MultiscaleEquilibrium/CoarserScale.lean — Symmetric matrix games,
best-response Lipschitz bound, Lemma 3 (exact coarser-scale collapse identity
and variation bound), and Theorem 1's 3m/K^2 rounding perturbation bound.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic

namespace MultiscaleEquilibrium

/-- A two-player symmetric game with `n` pure actions and payoffs in `[0, 1]`. -/
structure SymGame (n : Nat) where
  M : Fin n → Fin n → Rat
  h0 : ∀ a b, 0 ≤ M a b
  h1 : ∀ a b, M a b ≤ 1

/-- Expected payoff `x^T M y`. -/
def payoff {n : Nat} (G : SymGame n) (x y : Fin n → Rat) : Rat :=
  fsum n (fun a => fsum n (fun b => x a * G.M a b * y b))

/-- Pure-action payoff `(M y)_a`. -/
def purePayoff {n : Nat} (G : SymGame n) (y : Fin n → Rat) (a : Fin n) : Rat :=
  fsum n (fun b => G.M a b * y b)

theorem payoff_eq_pure {n : Nat} (G : SymGame n) (x y : Fin n → Rat) :
    payoff G x y = fsum n (fun a => x a * purePayoff G y a) := by
  unfold payoff purePayoff
  apply fsum_congr
  intro a
  rw [← fsum_mul_left]
  apply fsum_congr
  intro b
  grind

theorem payoff_add_left {n : Nat} (G : SymGame n) (x₁ x₂ y : Fin n → Rat) :
    payoff G (fun a => x₁ a + x₂ a) y = payoff G x₁ y + payoff G x₂ y := by
  rw [payoff_eq_pure, payoff_eq_pure, payoff_eq_pure, ← fsum_add]
  apply fsum_congr; intro a; grind

theorem payoff_add_right {n : Nat} (G : SymGame n) (x y₁ y₂ : Fin n → Rat) :
    payoff G x (fun b => y₁ b + y₂ b) = payoff G x y₁ + payoff G x y₂ := by
  unfold payoff
  rw [← fsum_add]
  apply fsum_congr
  intro a
  rw [← fsum_add]
  apply fsum_congr
  intro b
  grind

theorem payoff_mul_left {n : Nat} (G : SymGame n) (c : Rat) (x y : Fin n → Rat) :
    payoff G (fun a => c * x a) y = c * payoff G x y := by
  rw [payoff_eq_pure, payoff_eq_pure, ← fsum_mul_left]
  apply fsum_congr; intro a; grind

theorem payoff_mul_right {n : Nat} (G : SymGame n) (c : Rat) (x y : Fin n → Rat) :
    payoff G x (fun b => c * y b) = c * payoff G x y := by
  unfold payoff
  rw [← fsum_mul_left]
  apply fsum_congr
  intro a
  rw [← fsum_mul_left]
  apply fsum_congr
  intro b
  grind

theorem payoff_fsum_left {n k : Nat} (G : SymGame n) (c : Fin k → Rat)
    (x : Fin k → Fin n → Rat) (y : Fin n → Rat) :
    payoff G (fun a => fsum k (fun j => c j * x j a)) y =
    fsum k (fun j => c j * payoff G (x j) y) := by
  induction k with
  | zero =>
    rw [payoff_eq_pure]
    simp only [fsum]
    rw [fsum_congr n _ (fun _ => 0) (fun a => by grind)]
    exact fsum_zero n
  | succ k ih =>
    simp only [fsum]
    rw [payoff_add_left, payoff_mul_left, ih (fun j => c j.castSucc) (fun j => x j.castSucc)]

theorem payoff_fsum_right {n k : Nat} (G : SymGame n) (x : Fin n → Rat)
    (c : Fin k → Rat) (y : Fin k → Fin n → Rat) :
    payoff G x (fun b => fsum k (fun j => c j * y j b)) =
    fsum k (fun j => c j * payoff G x (y j)) := by
  induction k with
  | zero =>
    unfold payoff
    simp only [fsum]
    rw [fsum_congr n _ (fun _ => 0) (fun a => by
      rw [fsum_congr n _ (fun _ => 0) (fun b => by grind)]
      exact fsum_zero n)]
    exact fsum_zero n
  | succ k ih =>
    simp only [fsum]
    rw [payoff_add_right, payoff_mul_right, ih (fun j => c j.castSucc) (fun j => y j.castSucc)]

theorem purePayoff_nonneg {n : Nat} (G : SymGame n) {y : Fin n → Rat}
    (hy : isDist n y) (a : Fin n) : 0 ≤ purePayoff G y a := by
  unfold purePayoff
  exact fsum_nonneg _ _ (fun b => Rat.mul_nonneg (G.h0 a b) (hy.1 b))

theorem purePayoff_le_one {n : Nat} (G : SymGame n) {y : Fin n → Rat}
    (hy : isDist n y) (a : Fin n) : purePayoff G y a ≤ 1 := by
  unfold purePayoff
  have hle : fsum n (fun b => G.M a b * y b) ≤ fsum n y := by
    apply fsum_le
    intro b
    have h1 := Rat.mul_nonneg (show 0 ≤ 1 - G.M a b by have := G.h1 a b; grind) (hy.1 b)
    grind
  rw [hy.2] at hle
  exact hle

theorem payoff_nonneg {n : Nat} (G : SymGame n) {x y : Fin n → Rat}
    (hx : isDist n x) (hy : isDist n y) : 0 ≤ payoff G x y := by
  rw [payoff_eq_pure]
  exact fsum_nonneg _ _ (fun a => Rat.mul_nonneg (hx.1 a) (purePayoff_nonneg G hy a))

theorem payoff_le_one {n : Nat} (G : SymGame n) {x y : Fin n → Rat}
    (hx : isDist n x) (hy : isDist n y) : payoff G x y ≤ 1 := by
  rw [payoff_eq_pure]
  have hle : fsum n (fun a => x a * purePayoff G y a) ≤ fsum n x := by
    apply fsum_le
    intro a
    have h1 := Rat.mul_nonneg (hx.1 a) (show 0 ≤ 1 - purePayoff G y a by
      have := purePayoff_le_one G hy a; grind)
    grind
  rw [hx.2] at hle
  exact hle

/-- First maximizing pure action against `y`. -/
def brAction {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) : Fin n :=
  fargmax n hn (purePayoff G y)

/-- Pure best-response distribution against `y`. -/
def brDist {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) : Fin n → Rat :=
  fun a => if a = brAction G hn y then 1 else 0

/-- Best-response value `max_a (M y)_a`. -/
def brVal {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) : Rat :=
  purePayoff G y (brAction G hn y)

/-- Symmetric Nash approximation regret `max_a (M y)_a - y^T M y`. -/
def regret {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) : Rat :=
  brVal G hn y - payoff G y y

theorem brDist_isDist {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) :
    isDist n (brDist G hn y) := by
  constructor
  · intro a; unfold brDist; split <;> grind
  · unfold brDist; exact fsum_single n (brAction G hn y) 1

theorem payoff_brDist_eq_brVal {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) :
    payoff G (brDist G hn y) y = brVal G hn y := by
  rw [payoff_eq_pure]
  unfold brDist brVal
  have h1 : fsum n (fun a => (if a = brAction G hn y then (1 : Rat) else 0) * purePayoff G y a) =
      fsum n (fun a => if a = brAction G hn y then purePayoff G y (brAction G hn y) else 0) := by
    apply fsum_congr
    intro a
    split
    · rename_i heq; subst heq; grind
    · grind
  rw [h1, fsum_single]

theorem purePayoff_le_brVal {n : Nat} (G : SymGame n) (hn : 0 < n) (y : Fin n → Rat) (a : Fin n) :
    purePayoff G y a ≤ brVal G hn y :=
  le_fargmax n hn (purePayoff G y) a

theorem payoff_le_brVal {n : Nat} (G : SymGame n) (hn : 0 < n) {z y : Fin n → Rat}
    (hz : isDist n z) : payoff G z y ≤ brVal G hn y := by
  rw [payoff_eq_pure]
  have hle : fsum n (fun a => z a * purePayoff G y a) ≤ fsum n (fun a => z a * brVal G hn y) := by
    apply fsum_le
    intro a
    have h1 := Rat.mul_nonneg (hz.1 a)
      (show 0 ≤ brVal G hn y - purePayoff G y a by have := purePayoff_le_brVal G hn y a; grind)
    grind
  rw [fsum_mul_right, hz.2] at hle
  grind

theorem brVal_le_one {n : Nat} (G : SymGame n) (hn : 0 < n) {y : Fin n → Rat}
    (hy : isDist n y) : brVal G hn y ≤ 1 :=
  purePayoff_le_one G hy (brAction G hn y)

/-- Payoff Lipschitz bound with constant `L = 1/2` for `[0, 1]` games on `Δ_n`. -/
theorem payoff_lipschitz_half {n : Nat} (G : SymGame n) {z p q : Fin n → Rat}
    (hz : isDist n z) (hp : isDist n p) (hq : isDist n q) :
    rabs (payoff G z p - payoff G z q) ≤ (1 / 2) * fsum n (fun b => rabs (p b - q b)) := by
  have hdiff : payoff G z p - payoff G z q =
      fsum n (fun a => z a * fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b))) := by
    rw [payoff_eq_pure, payoff_eq_pure, ← fsum_sub]
    apply fsum_congr
    intro a
    unfold purePayoff
    have hzero : fsum n (fun b => (1 / 2 : Rat) * (p b - q b)) = 0 := by
      rw [fsum_mul_left, fsum_sub, hp.2, hq.2]; grind
    have hinner : fsum n (fun b => G.M a b * p b) - fsum n (fun b => G.M a b * q b) =
        fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b)) := by
      rw [← fsum_sub]
      have hsplit : fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b)) =
          fsum n (fun b => G.M a b * p b - G.M a b * q b) -
          fsum n (fun b => (1 / 2 : Rat) * (p b - q b)) := by
        rw [← fsum_sub]
        apply fsum_congr; intro b; grind
      rw [hsplit, hzero]; grind
    rw [← hinner]; grind
  rw [hdiff]
  have h1 := rabs_fsum_le n (fun a => z a * fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b)))
  have h2 : fsum n (fun a => rabs (z a * fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b)))) ≤
      fsum n (fun a => z a * ((1 / 2) * fsum n (fun b => rabs (p b - q b)))) := by
    apply fsum_le
    intro a
    rw [rabs_mul, rabs_of_nonneg (hz.1 a)]
    have hinner : rabs (fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b))) ≤
        (1 / 2) * fsum n (fun b => rabs (p b - q b)) := by
      have ha := rabs_fsum_le n (fun b => (G.M a b - 1 / 2) * (p b - q b))
      have hb : fsum n (fun b => rabs ((G.M a b - 1 / 2) * (p b - q b))) ≤
          fsum n (fun b => (1 / 2) * rabs (p b - q b)) := by
        apply fsum_le
        intro b
        rw [rabs_mul]
        have hm : rabs (G.M a b - 1 / 2) ≤ 1 / 2 := by
          have h0 := G.h0 a b; have h1 := G.h1 a b
          unfold rabs; split <;> grind
        have hpos := rabs_nonneg (p b - q b)
        have := Rat.mul_nonneg (show 0 ≤ 1 / 2 - rabs (G.M a b - 1 / 2) by grind) hpos
        grind
      rw [fsum_mul_left] at hb
      grind
    have := Rat.mul_nonneg (hz.1 a)
      (show 0 ≤ (1 / 2) * fsum n (fun b => rabs (p b - q b)) -
        rabs (fsum n (fun b => (G.M a b - 1 / 2) * (p b - q b))) by grind)
    grind
  rw [fsum_mul_right, hz.2] at h2
  grind

/-- Best response to forecast `phat` loses at most `2L ‖p - phat‖_1 = ‖p - phat‖_1`
    relative to `regret G hn p`. -/
theorem br_lipschitz_gap {n : Nat} (G : SymGame n) (hn : 0 < n) {p phat : Fin n → Rat}
    (hp : isDist n p) (hphat : isDist n phat) :
    regret G hn p ≤
    payoff G (brDist G hn phat) p - payoff G p p + fsum n (fun b => rabs (p b - phat b)) := by
  let z := brDist G hn p
  let u := brDist G hn phat
  have hz : isDist n z := brDist_isDist G hn p
  have hu : isDist n u := brDist_isDist G hn phat
  have hL1 := payoff_lipschitz_half G hz hp hphat
  have hL2 := payoff_lipschitz_half G hu hp hphat
  have hbr1 : payoff G z p = brVal G hn p := payoff_brDist_eq_brVal G hn p
  have hbr2 : payoff G z phat ≤ payoff G u phat := by
    rw [payoff_brDist_eq_brVal]
    exact payoff_le_brVal G hn hz
  have hd1 : payoff G z p - payoff G z phat ≤ (1 / 2) * fsum n (fun b => rabs (p b - phat b)) := by
    have := le_rabs (payoff G z p - payoff G z phat); grind
  have hd2 : payoff G u phat - payoff G u p ≤ (1 / 2) * fsum n (fun b => rabs (p b - phat b)) := by
    have := neg_le_rabs (payoff G u p - payoff G u phat); grind
  unfold regret
  grind

/-! ### Discrepancy matrix `H(W) = D W - W^T D W` and Lemma 3 (Coarser-scale collapse) -/

/-- Discrepancy matrix `H(W)_{bc} = λ_b W_{bc} - ∑_i λ_i W_{ib} W_{ic}`. -/
def Hmat {m : Nat} (lam : Fin m → Rat) (W : Fin m → Fin m → Rat) (b c : Fin m) : Rat :=
  lam b * W b c - fsum m (fun i => lam i * W i b * W i c)

/-- Partial sum prefix `W_prefix B k` = `∑_{j < k} B_j` (with `W_prefix B 0 = 0`). -/
def Wprefix {K m : Nat} (B : Fin K → Fin m → Fin m → Rat) (k : Nat) (hk : k ≤ K)
    (i c : Fin m) : Rat :=
  fsum k (fun j => B ⟨j.val, by omega⟩ i c)

/-- Discrete double-sum collapse along `max(j, k)`:
    `∑_{j, k < K} α_j β_k f(max(j, k)) = ∑_{l < K} (A(l+1) B(l+1) - A(l) B(l)) f(l)`. -/
theorem double_sum_max_collapse (K : Nat) (α β f : Fin K → Rat) :
    fsum K (fun j => fsum K (fun k =>
      α j * β k * f ⟨max j.val k.val, Nat.max_lt.mpr ⟨j.isLt, k.isLt⟩⟩)) =
    fsum K (fun l =>
      (fsum (l.val + 1) (fun j => α ⟨j.val, by omega⟩) *
       fsum (l.val + 1) (fun k => β ⟨k.val, by omega⟩) -
       fsum l.val (fun j => α ⟨j.val, by omega⟩) *
       fsum l.val (fun k => β ⟨k.val, by omega⟩)) * f l) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    -- Split the outer and inner sums at `Fin.last K`
    have hsplit_inner : ∀ j : Fin (K + 1),
        fsum (K + 1) (fun k =>
          α j * β k * f ⟨max j.val k.val, Nat.max_lt.mpr ⟨j.isLt, k.isLt⟩⟩) =
        fsum K (fun k =>
          α j * β k.castSucc * f ⟨max j.val k.val, by have := j.isLt; have := k.isLt; omega⟩) +
        α j * β (Fin.last K) * f (Fin.last K) := by
      intro j
      simp only [fsum, Fin.val_castSucc, Fin.val_last]
      have hmax : (⟨max j.val K, Nat.max_lt.mpr ⟨j.isLt, Nat.lt_succ_self K⟩⟩ : Fin (K + 1)) =
          Fin.last K := by
        apply Fin.ext
        have hj := j.isLt
        simp only [Fin.val_last]
        omega
      rw [hmax]
    rw [fsum_congr (K + 1) _ _ hsplit_inner]
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [fsum_add]
    -- Apply IH to the `K × K` sub-block
    have hsub0 := ih (fun j => α j.castSucc) (fun k => β k.castSucc) (fun l => f l.castSucc)
    have hsub :
        fsum K (fun j => fsum K (fun k =>
          α j.castSucc * β k.castSucc *
            f ⟨max j.val k.val, by have := j.isLt; have := k.isLt; omega⟩)) =
        fsum K (fun l =>
          (fsum (l.val + 1) (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) *
           fsum (l.val + 1) (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩) -
           fsum l.val (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) *
           fsum l.val (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩)) *
          f l.castSucc) := by
      exact hsub0
    -- Simplify the `(j = K, k < K)` term
    have hlast_row :
        fsum K (fun k =>
          α (Fin.last K) * β k.castSucc *
            f ⟨max K k.val, by have := k.isLt; omega⟩) =
        α (Fin.last K) * fsum K (fun k => β k.castSucc) * f (Fin.last K) := by
      have h1 : fsum K (fun k =>
          α (Fin.last K) * β k.castSucc *
            f ⟨max K k.val, by have := k.isLt; omega⟩) =
          fsum K (fun k => (α (Fin.last K) * f (Fin.last K)) * β k.castSucc) := by
        apply fsum_congr
        intro k
        have hmax : (⟨max K k.val, by have := k.isLt; omega⟩ : Fin (K + 1)) = Fin.last K := by
          apply Fin.ext; simp only [Fin.val_last]; have := k.isLt; omega
        rw [hmax]; grind
      rw [h1, fsum_mul_left]; grind
    -- Simplify the `(j < K, k = K)` term
    have hlast_col :
        fsum K (fun j => α j.castSucc * β (Fin.last K) * f (Fin.last K)) =
        fsum K (fun j => α j.castSucc) * β (Fin.last K) * f (Fin.last K) := by
      have h1 : fsum K (fun j => α j.castSucc * β (Fin.last K) * f (Fin.last K)) =
          fsum K (fun j => α j.castSucc * (β (Fin.last K) * f (Fin.last K))) := by
        apply fsum_congr; intro j; grind
      rw [h1, fsum_mul_right]; grind
    rw [hsub, hlast_row, hlast_col]
    -- Match the first sum (over `l : Fin K`) on both sides
    have hfirst :
        fsum K (fun l =>
          (fsum (l.val + 1) (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) *
           fsum (l.val + 1) (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩) -
           fsum l.val (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) *
           fsum l.val (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩)) *
          f l.castSucc) =
        fsum K (fun l =>
          (((fsum l.val (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) +
             α ⟨l.val, by have := l.isLt; omega⟩) *
            (fsum l.val (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩) +
             β ⟨l.val, by have := l.isLt; omega⟩)) -
           fsum l.val (fun j => α ⟨j.val, by have := j.isLt; have := l.isLt; omega⟩) *
           fsum l.val (fun k => β ⟨k.val, by have := k.isLt; have := l.isLt; omega⟩)) *
          f l.castSucc) := by
      apply fsum_congr; intro l; simp only [fsum]; rfl
    rw [hfirst]
    generalize fsum K (fun i =>
      (((fsum i.val (fun j => α ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩) +
         α ⟨i.val, by have := i.isLt; omega⟩) *
        (fsum i.val (fun k => β ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩) +
         β ⟨i.val, by have := i.isLt; omega⟩)) -
       fsum i.val (fun j => α ⟨j.val, by have := j.isLt; have := i.isLt; omega⟩) *
       fsum i.val (fun k => β ⟨k.val, by have := k.isLt; have := i.isLt; omega⟩)) *
      f i.castSucc) = S
    have hA0 : fsum K (fun j => α ⟨j.val, by omega⟩) = fsum K (fun j => α j.castSucc) := rfl
    have hB0 : fsum K (fun k => β ⟨k.val, by omega⟩) = fsum K (fun k => β k.castSucc) := rfl
    have hAl : α ⟨K, by omega⟩ = α (Fin.last K) := rfl
    have hBl : β ⟨K, by omega⟩ = β (Fin.last K) := rfl
    rw [hA0, hB0, hAl, hBl]
    generalize fsum K (fun j => α j.castSucc) = A
    generalize fsum K (fun k => β k.castSucc) = B
    generalize α (Fin.last K) = aK
    generalize β (Fin.last K) = bK
    generalize f (Fin.last K) = fK
    grind

/-- Coarser-scale bilinear payoff expectation identity on `Fin (2^K)`:
    `∑_t payoff G (P_j u t) (P_k v t) = ∑_t payoff G (u t) (P_{max j k} v t)`. -/
theorem fsum_payoff_blockAvg_pair {n : Nat} (G : SymGame n) (K j k : Nat)
    (hj : j ≤ K) (hk : k ≤ K) (u v : Fin (2 ^ K) → Fin n → Rat) :
    fsum (2 ^ K) (fun t => payoff G (blockAvgVec K j n hj u t) (blockAvgVec K k n hk v t)) =
    fsum (2 ^ K) (fun t => payoff G (u t) (blockAvgVec K (max j k) n (Nat.max_le.mpr ⟨hj, hk⟩) v t)) := by
  unfold payoff blockAvgVec
  -- Swap sums over `t` inside sums over `a, b`
  rw [fsum_swap (2 ^ K) n]
  symm
  rw [fsum_swap (2 ^ K) n]
  symm
  apply fsum_congr
  intro a
  rw [fsum_swap (2 ^ K) n]
  symm
  rw [fsum_swap (2 ^ K) n]
  symm
  apply fsum_congr
  intro b
  -- Pull constant `G.M a b` out and apply `ip2_blockAvg_pair`
  have hl : fsum (2 ^ K) (fun t =>
      blockAvg K j hj (fun s => u s a) t * G.M a b * blockAvg K k hk (fun s => v s b) t) =
      G.M a b * ip2 K (blockAvg K j hj (fun s => u s a)) (blockAvg K k hk (fun s => v s b)) := by
    unfold ip2; rw [← fsum_mul_left]; apply fsum_congr; intro t; grind
  have hr : fsum (2 ^ K) (fun t =>
      u t a * G.M a b * blockAvg K (max j k) (Nat.max_le.mpr ⟨hj, hk⟩) (fun s => v s b) t) =
      G.M a b * ip2 K (fun s => u s a) (blockAvg K (max j k) (Nat.max_le.mpr ⟨hj, hk⟩) (fun s => v s b)) := by
    unfold ip2; rw [← fsum_mul_left]; apply fsum_congr; intro t; grind
  rw [hl, hr, ip2_blockAvg_pair]

private theorem mul_div_assoc_rat (a b c : Rat) : (a * b) / c = a * (b / c) := by grind

private theorem div_le_of_le_mul {x y d : Rat} (hd : 0 < d) (h : x ≤ d * y) : x / d ≤ y := by
  have hdiff : 0 ≤ (d * y - x) / d := rat_div_nonneg (by grind) hd
  have hne : d ≠ 0 := by grind
  have hsplit : (d * y - x) / d = y - x / d := by
    have h1 : (d * y - x) / d = (d * y) / d - x / d := by grind
    rw [h1, mul_div_cancel_left_rat hne y]
  grind

/-- Local payoff matrix `(L_j)_{bc} = E_t[U(u_b(t), X_{cj}(t))]`. -/
def Lmat {n K m : Nat} (G : SymGame n) (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (j : Fin K) (b c : Fin m) : Rat :=
  fsum (2 ^ K) (fun t => payoff G (u b t) (blockAvgVec K j.val n (by omega) (u c) t)) /
  ((2 ^ K : Nat) : Rat)

/-- Mixture strategy `p_i(t) = ∑_{j < K} ∑_{c < m} B_{j,ic} X_{cj}(t)`. -/
def mixStrategy {n K m : Nat} (B : Fin K → Fin m → Fin m → Rat)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (i : Fin m) (t : Fin (2 ^ K)) (a : Fin n) : Rat :=
  fsum K (fun j => fsum m (fun c =>
    B j i c * blockAvgVec K j.val n (by omega) (u c) t a))

/-- `H_j - H_{j-1}` at scale `j : Fin K`. -/
def Hdiff {K m : Nat} (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat)
    (j : Fin K) (b c : Fin m) : Rat :=
  Hmat lam (Wprefix B (j.val + 1) (by omega)) b c -
  Hmat lam (Wprefix B j.val (by omega)) b c

/-- Diagonal positive variation `A_+ = ∑_{j, b} (H_j - H_{j-1})_{bb}^+`. -/
def Apos {K m : Nat} (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat) : Rat :=
  fsum K (fun j => fsum m (fun b => posPart (Hdiff lam B j b b)))

/-- Off-diagonal positive variation `B_+ = ∑_{j, b ≠ c} (H_j - H_{j-1})_{bc}^+`. -/
def Bpos {K m : Nat} (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat) : Rat :=
  fsum K (fun j => fsum m (fun b => fsum m (fun c =>
    if b = c then 0 else posPart (Hdiff lam B j b c))))

/-- **Lemma 3 (Coarser-scale identity, exact equality for symmetric matrix games)**:
    `∑_i λ_i E_t[U(u_i(t), p_i(t)) - U(p_i(t), p_i(t))] = ∑_{j < K} ⟨H_j - H_{j-1}, L_j⟩`. -/
theorem coarser_scale_identity {n K m : Nat} (G : SymGame n)
    (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat) :
    fsum m (fun i => lam i *
      (fsum (2 ^ K) (fun t =>
        payoff G (u i t) (mixStrategy B u i t) -
        payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) =
    fsum K (fun j => fsum m (fun b => fsum m (fun c =>
      Hdiff lam B j b c * Lmat G u j b c))) := by
  -- Term 1: ∑_i λ_i E_t[U(u_i, p_i)]
  have hterm1 :
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t => payoff G (u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) =
      fsum K (fun j => fsum m (fun b => fsum m (fun c =>
        lam b * B j b c * Lmat G u j b c))) := by
    have hpt : ∀ i t,
        payoff G (u i t) (mixStrategy B u i t) =
        fsum K (fun j => fsum m (fun c =>
          B j i c * payoff G (u i t) (blockAvgVec K j.val n (by omega) (u c) t))) := by
      intro i t
      unfold mixStrategy
      have h1 : (fun a => fsum K (fun j => fsum m (fun c =>
          B j i c * blockAvgVec K j.val n (by omega) (u c) t a))) =
          (fun a => fsum K (fun j => (1 : Rat) * fsum m (fun c =>
          B j i c * blockAvgVec K j.val n (by omega) (u c) t a))) := by
        funext a; apply fsum_congr; intro j; grind
      rw [h1, payoff_fsum_right]
      apply fsum_congr
      intro j
      rw [payoff_fsum_right]
      grind
    have havg : ∀ i,
        fsum (2 ^ K) (fun t => payoff G (u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat) =
        fsum K (fun j => fsum m (fun c => B j i c * Lmat G u j i c)) := by
      intro i
      rw [fsum_congr (2 ^ K) _ _ (hpt i)]
      rw [fsum_swap (2 ^ K) K]
      have hdiv1 : ∀ (s : Nat) (g : Fin s → Rat) (d : Rat),
          fsum s g / d = fsum s (fun x => g x / d) := by
        intro s g d
        have h1 : ∀ x, g x / d = g x * (1 / d) := fun x => by grind
        rw [fsum_congr s _ _ h1, fsum_mul_right]; grind
      rw [hdiv1]
      apply fsum_congr
      intro j
      rw [fsum_swap (2 ^ K) m, hdiv1]
      apply fsum_congr
      intro c
      rw [fsum_mul_left]
      unfold Lmat
      grind
    rw [fsum_congr m _ _ (fun i => by rw [havg i, ← fsum_mul_left])]
    rw [fsum_swap m K]
    apply fsum_congr
    intro j
    apply fsum_congr
    intro b
    rw [← fsum_mul_left]
    apply fsum_congr
    intro c
    grind
  -- Term 2: ∑_i λ_i E_t[U(p_i, p_i)]
  have hterm2 :
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t => payoff G (mixStrategy B u i t) (mixStrategy B u i t)) /
          ((2 ^ K : Nat) : Rat))) =
      fsum K (fun l => fsum m (fun b => fsum m (fun c =>
        fsum m (fun i => lam i *
          (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
           Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c)) *
        Lmat G u l b c))) := by
    have hpt : ∀ i t,
        payoff G (mixStrategy B u i t) (mixStrategy B u i t) =
        fsum m (fun b => fsum m (fun c =>
          fsum K (fun j => fsum K (fun k =>
            B j i b * B k i c *
            payoff G (blockAvgVec K j.val n (by omega) (u b) t)
                     (blockAvgVec K k.val n (by omega) (u c) t))))) := by
      intro i t
      unfold mixStrategy
      have h1 : (fun a => fsum K (fun j => fsum m (fun b =>
          B j i b * blockAvgVec K j.val n (by omega) (u b) t a))) =
          (fun a => fsum m (fun b => (1 : Rat) * fsum K (fun j =>
          B j i b * blockAvgVec K j.val n (by omega) (u b) t a))) := by
        funext a; rw [fsum_swap K m]; apply fsum_congr; intro b; grind
      rw [h1, payoff_fsum_left]
      apply fsum_congr
      intro b
      rw [payoff_fsum_right]
      have hmul1 : (1 : Rat) * fsum m (fun c => (1 : Rat) *
          payoff G (fun a => fsum K (fun j => B j i b * blockAvgVec K j.val n (by omega) (u b) t a))
                   (fun a => fsum K (fun k => B k i c * blockAvgVec K k.val n (by omega) (u c) t a))) =
          fsum m (fun c =>
          payoff G (fun a => fsum K (fun j => B j i b * blockAvgVec K j.val n (by omega) (u b) t a))
                   (fun a => fsum K (fun k => B k i c * blockAvgVec K k.val n (by omega) (u c) t a))) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro c; grind
      rw [hmul1]
      apply fsum_congr
      intro c
      rw [payoff_fsum_left]
      apply fsum_congr
      intro j
      rw [payoff_fsum_right, ← fsum_mul_left]
      apply fsum_congr
      intro k
      grind
    have havg : ∀ i,
        fsum (2 ^ K) (fun t => payoff G (mixStrategy B u i t) (mixStrategy B u i t)) /
          ((2 ^ K : Nat) : Rat) =
        fsum K (fun l => fsum m (fun b => fsum m (fun c =>
          (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
           Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
          Lmat G u l b c))) := by
      intro i
      rw [fsum_congr (2 ^ K) _ _ (hpt i)]
      have hdiv1 : ∀ (s : Nat) (g : Fin s → Rat) (d : Rat),
          fsum s g / d = fsum s (fun x => g x / d) := by
        intro s g d
        have h1 : ∀ x, g x / d = g x * (1 / d) := fun x => by grind
        rw [fsum_congr s _ _ h1, fsum_mul_right]; grind
      rw [fsum_swap (2 ^ K) m, hdiv1]
      have hbc : ∀ b,
          fsum (2 ^ K) (fun t => fsum m (fun c => fsum K (fun j => fsum K (fun k =>
            B j i b * B k i c *
            payoff G (blockAvgVec K j.val n (by omega) (u b) t)
                     (blockAvgVec K k.val n (by omega) (u c) t))))) / ((2 ^ K : Nat) : Rat) =
          fsum m (fun c => fsum K (fun l =>
            (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
             Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
            Lmat G u l b c)) := by
        intro b
        rw [fsum_swap (2 ^ K) m, hdiv1]
        apply fsum_congr
        intro c
        rw [fsum_swap (2 ^ K) K, hdiv1]
        have hjk : fsum K (fun j =>
            fsum (2 ^ K) (fun t => fsum K (fun k =>
              B j i b * B k i c *
              payoff G (blockAvgVec K j.val n (by omega) (u b) t)
                       (blockAvgVec K k.val n (by omega) (u c) t))) / ((2 ^ K : Nat) : Rat)) =
            fsum K (fun j => fsum K (fun k =>
              B j i b * B k i c *
              Lmat G u ⟨max j.val k.val, Nat.max_lt.mpr ⟨j.isLt, k.isLt⟩⟩ b c)) := by
          apply fsum_congr
          intro j
          rw [fsum_swap (2 ^ K) K, hdiv1]
          apply fsum_congr
          intro k
          rw [fsum_mul_left, fsum_payoff_blockAvg_pair]
          unfold Lmat
          exact mul_div_assoc_rat _ _ _
        rw [hjk]
        exact double_sum_max_collapse K (fun j => B j i b) (fun k => B k i c)
          (fun l => Lmat G u l b c)
      rw [fsum_congr m _ _ hbc]
      -- Swap `b, c, l` to `l, b, c`
      have hswap1 : ∀ b,
          fsum m (fun c => fsum K (fun l =>
            (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
             Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
            Lmat G u l b c)) =
          fsum K (fun l => fsum m (fun c =>
            (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
             Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
            Lmat G u l b c)) := fun b => fsum_swap m K _
      rw [fsum_congr m _ _ hswap1, fsum_swap m K]
    rw [fsum_congr m _ _ (fun i => by rw [havg i, ← fsum_mul_left])]
    rw [fsum_swap m K]
    apply fsum_congr
    intro l
    have hsw1 : ∀ i, lam i * fsum m (fun b => fsum m (fun c =>
        (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
         Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
        Lmat G u l b c)) =
        fsum m (fun b => fsum m (fun c =>
        lam i * (Wprefix B (l.val + 1) (by omega) i b * Wprefix B (l.val + 1) (by omega) i c -
         Wprefix B l.val (by omega) i b * Wprefix B l.val (by omega) i c) *
        Lmat G u l b c)) := by
      intro i
      rw [← fsum_mul_left]
      apply fsum_congr; intro b
      rw [← fsum_mul_left]
      apply fsum_congr; intro c; grind
    rw [fsum_congr m _ _ hsw1, fsum_swap m m]
    apply fsum_congr
    intro b
    rw [fsum_swap m m]
    apply fsum_congr
    intro c
    rw [← fsum_mul_right]
  -- Combine `hterm1 - hterm2`
  have hlhs_split :
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t =>
          payoff G (u i t) (mixStrategy B u i t) -
          payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) =
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t => payoff G (u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) -
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t => payoff G (mixStrategy B u i t) (mixStrategy B u i t)) /
          ((2 ^ K : Nat) : Rat))) := by
    rw [← fsum_sub]
    apply fsum_congr
    intro i
    rw [fsum_sub]
    grind
  rw [hlhs_split, hterm1, hterm2, ← fsum_sub]
  apply fsum_congr
  intro j
  rw [← fsum_sub]
  apply fsum_congr
  intro b
  rw [← fsum_sub]
  apply fsum_congr
  intro c
  -- Show `Hdiff lam B j b c = lam b * B j b c - ∑_i lam i * (W_{j+1,ib} W_{j+1,ic} - W_{j,ib} W_{j,ic})`
  have hdiff_eq : Hdiff lam B j b c =
      lam b * B j b c -
      fsum m (fun i => lam i *
        (Wprefix B (j.val + 1) (by omega) i b * Wprefix B (j.val + 1) (by omega) i c -
         Wprefix B j.val (by omega) i b * Wprefix B j.val (by omega) i c)) := by
    unfold Hdiff Hmat
    have hWstep : Wprefix B (j.val + 1) (by omega) b c - Wprefix B j.val (by omega) b c = B j b c := by
      unfold Wprefix
      simp only [fsum, Fin.val_castSucc, Fin.val_last]
      have hlast : (⟨j.val, by omega⟩ : Fin K) = j := Fin.ext rfl
      rw [hlast]
      grind
    have hsum_sub :
        fsum m (fun i => lam i * Wprefix B (j.val + 1) (by omega) i b * Wprefix B (j.val + 1) (by omega) i c) -
        fsum m (fun i => lam i * Wprefix B j.val (by omega) i b * Wprefix B j.val (by omega) i c) =
        fsum m (fun i => lam i *
          (Wprefix B (j.val + 1) (by omega) i b * Wprefix B (j.val + 1) (by omega) i c -
           Wprefix B j.val (by omega) i b * Wprefix B j.val (by omega) i c)) := by
      rw [← fsum_sub]
      apply fsum_congr; intro i; grind
    grind
  rw [hdiff_eq]
  grind

/-- Diagonal entries of `L_j` satisfy `(L_j)_{bb} ≤ 1 - r` whenever every block mean
    `X_{bj}(t)` has regret at least `r`. -/
theorem Lmat_diag_le {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ b t, isDist n (u b t))
    (j : Fin K) (b : Fin m) (r : Rat)
    (hr : ∀ t, r ≤ regret G hn (blockAvgVec K j.val n (by omega) (u b) t)) :
    Lmat G u j b b ≤ 1 - r := by
  unfold Lmat
  have heq : fsum (2 ^ K) (fun t => payoff G (u b t) (blockAvgVec K j.val n (by omega) (u b) t)) =
      fsum (2 ^ K) (fun t =>
        payoff G (blockAvgVec K j.val n (by omega) (u b) t)
                 (blockAvgVec K j.val n (by omega) (u b) t)) := by
    have h := fsum_payoff_blockAvg_pair G K j.val j.val (by omega) (by omega) (u b) (u b)
    have hmax : max j.val j.val = j.val := Nat.max_self j.val
    rw [h]
    apply fsum_congr
    intro t
    unfold payoff
    apply fsum_congr; intro a; apply fsum_congr; intro c
    have hbc := blockAvg_scale_congr K (max j.val j.val) j.val hmax (by omega) (by omega)
      (fun s => u b s c) t
    unfold blockAvgVec
    rw [hbc]
  rw [heq]
  have hpt : ∀ t,
      payoff G (blockAvgVec K j.val n (by omega) (u b) t)
               (blockAvgVec K j.val n (by omega) (u b) t) ≤ 1 - r := by
    intro t
    have hdist := blockAvgVec_isDist K j.val n (by omega) (u b) (hu b) t
    have hbr := brVal_le_one G hn hdist
    have hrt := hr t
    unfold regret at hrt
    grind
  have hsum : fsum (2 ^ K) (fun t =>
      payoff G (blockAvgVec K j.val n (by omega) (u b) t)
               (blockAvgVec K j.val n (by omega) (u b) t)) ≤
      ((2 ^ K : Nat) : Rat) * (1 - r) := by
    rw [← fsum_const]
    exact fsum_le _ _ _ hpt
  exact div_le_of_le_mul (pow2_pos_rat K) hsum

theorem Lmat_nonneg {n K m : Nat} (G : SymGame n)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ b t, isDist n (u b t))
    (j : Fin K) (b c : Fin m) : 0 ≤ Lmat G u j b c := by
  unfold Lmat
  apply rat_div_nonneg _ (pow2_pos_rat K)
  apply fsum_nonneg
  intro t
  exact payoff_nonneg G (hu b t) (blockAvgVec_isDist K j.val n (by omega) (u c) (hu c) t)

theorem Lmat_le_one {n K m : Nat} (G : SymGame n)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ b t, isDist n (u b t))
    (j : Fin K) (b c : Fin m) : Lmat G u j b c ≤ 1 := by
  unfold Lmat
  have hsum : fsum (2 ^ K) (fun t => payoff G (u b t) (blockAvgVec K j.val n (by omega) (u c) t)) ≤
      ((2 ^ K : Nat) : Rat) * 1 := by
    rw [← fsum_const]
    apply fsum_le
    intro t
    exact payoff_le_one G (hu b t) (blockAvgVec_isDist K j.val n (by omega) (u c) (hu c) t)
  exact div_le_of_le_mul (pow2_pos_rat K) hsum

/-- **Variation upper bound from Lemma 3**:
    `∑_i λ_i E_t[U(u_i, p_i) - U(p_i, p_i)] ≤ A_+ * (1 - r) + B_+`. -/
theorem coarser_scale_variation_bound {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ b t, isDist n (u b t))
    (r : Rat)
    (hr : ∀ b (j : Fin K) t, r ≤ regret G hn (blockAvgVec K j.val n (by omega) (u b) t)) :
    fsum m (fun i => lam i *
      (fsum (2 ^ K) (fun t =>
        payoff G (u i t) (mixStrategy B u i t) -
        payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) ≤
    Apos lam B * (1 - r) + Bpos lam B := by
  rw [coarser_scale_identity]
  unfold Apos Bpos
  rw [← fsum_mul_right, ← fsum_add]
  apply fsum_le
  intro j
  rw [← fsum_mul_right, ← fsum_add]
  apply fsum_le
  intro b
  -- Split `∑_c Hdiff * Lmat` into `c = b` (diagonal) and `c ≠ b` (off-diagonal)
  have hdiag_term : posPart (Hdiff lam B j b b) * (1 - r) =
      fsum m (fun c => if b = c then posPart (Hdiff lam B j b b) * (1 - r) else 0) := by
    symm
    refine Eq.trans ?_ (fsum_single m b (posPart (Hdiff lam B j b b) * (1 - r)))
    apply fsum_congr
    intro c
    by_cases hbc : b = c
    · subst hbc; simp
    · have hcb : c ≠ b := fun h => hbc h.symm
      simp [hbc, hcb]
  rw [hdiag_term, ← fsum_add]
  apply fsum_le
  intro c
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    have h0 := Lmat_nonneg G u hu j b b
    have h1 := Lmat_diag_le G hn u hu j b r (hr b j)
    have hmul := mul_le_posPart_mul (x := Hdiff lam B j b b) h0 h1
    grind
  · simp only [hbc, ↓reduceIte]
    have h0 := Lmat_nonneg G u hu j b c
    have h1 := Lmat_le_one G u hu j b c
    have hmul := mul_le_posPart_mul (x := Hdiff lam B j b c) h0 h1
    grind

/-- **Theorem 1 rounding perturbation bound**:
    If `0 ≤ W' ≤ W`, every row of `W` sums to at most `1`, `W - W' ≤ δ` entrywise,
    and `λ ∈ Δ_m`, then `∑_{b,c} |H(W)_{bc} - H(W')_{bc}| ≤ 3 m δ`. -/
theorem rounding_perturbation_bound {m : Nat} (lam : Fin m → Rat)
    (hlam : isDist m lam) (W W' : Fin m → Fin m → Rat) (δ : Rat)
    (hW'0 : ∀ i j, 0 ≤ W' i j)
    (hWle : ∀ i j, W' i j ≤ W i j)
    (hrow : ∀ i, fsum m (fun j => W i j) ≤ 1)
    (hdiff : ∀ i j, W i j - W' i j ≤ δ) :
    fsum m (fun b => fsum m (fun c => rabs (Hmat lam W b c - Hmat lam W' b c))) ≤
    3 * (m : Rat) * δ := by
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j => by have := hW'0 i j; have := hWle i j; grind
  have hrow' : ∀ i, fsum m (fun j => W' i j) ≤ 1 := fun i => by
    have h1 := fsum_le m (fun j => W' i j) (fun j => W i j) (hWle i)
    have h2 := hrow i; grind
  have hδ0 : 0 ≤ δ := by
    cases m with
    | zero =>
      have := hlam.2
      simp only [fsum] at this
      grind
    | succ k =>
      have h1 := hWle ⟨0, by omega⟩ ⟨0, by omega⟩
      have h2 := hdiff ⟨0, by omega⟩ ⟨0, by omega⟩
      grind
  -- Entrywise triangle inequality:
  -- `|H(W)_{bc} - H(W')_{bc}| ≤ λ_b (W_{bc} - W'_{bc}) + ∑_i λ_i (W_{ib} W_{ic} - W'_{ib} W'_{ic})`
  have hpt : ∀ b c,
      rabs (Hmat lam W b c - Hmat lam W' b c) ≤
      lam b * (W b c - W' b c) +
      fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)) := by
    intro b c
    unfold Hmat
    have heq : (lam b * W b c - fsum m (fun i => lam i * W i b * W i c)) -
        (lam b * W' b c - fsum m (fun i => lam i * W' i b * W' i c)) =
        lam b * (W b c - W' b c) +
        (-(fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)))) := by
      have hs : fsum m (fun i => lam i * W i b * W i c) -
          fsum m (fun i => lam i * W' i b * W' i c) =
          fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)) := by
        rw [← fsum_sub]; apply fsum_congr; intro i; grind
      grind
    rw [heq]
    have htri := rabs_add (lam b * (W b c - W' b c))
      (-(fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c))))
    rw [rabs_neg] at htri
    have h1 : 0 ≤ lam b * (W b c - W' b c) :=
      Rat.mul_nonneg (hlam.1 b) (by have := hWle b c; grind)
    have h2 : 0 ≤ fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)) := by
      apply fsum_nonneg; intro i
      have hd1 : 0 ≤ W i b * (W i c - W' i c) :=
        Rat.mul_nonneg (hW0 i b) (by have := hWle i c; grind)
      have hd2 : 0 ≤ (W i b - W' i b) * W' i c :=
        Rat.mul_nonneg (by have := hWle i b; grind) (hW'0 i c)
      have hd : 0 ≤ W i b * W i c - W' i b * W' i c := by grind
      exact Rat.mul_nonneg (hlam.1 i) hd
    rw [rabs_of_nonneg h1, rabs_of_nonneg h2] at htri
    exact htri
  have hsum_le :
      fsum m (fun b => fsum m (fun c => rabs (Hmat lam W b c - Hmat lam W' b c))) ≤
      fsum m (fun b => fsum m (fun c => lam b * (W b c - W' b c))) +
      fsum m (fun b => fsum m (fun c =>
        fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)))) := by
    rw [← fsum_add]
    apply fsum_le; intro b
    rw [← fsum_add]
    apply fsum_le; intro c
    exact hpt b c
  -- Bound Part 1: `∑_b λ_b ∑_c (W_{bc} - W'_{bc}) ≤ ∑_b λ_b (m δ) = m δ`
  have hpart1 : fsum m (fun b => fsum m (fun c => lam b * (W b c - W' b c))) ≤ (m : Rat) * δ := by
    have h1 : fsum m (fun b => fsum m (fun c => lam b * (W b c - W' b c))) ≤
        fsum m (fun b => lam b * ((m : Rat) * δ)) := by
      apply fsum_le; intro b
      rw [fsum_mul_left]
      have hrowd : fsum m (fun c => W b c - W' b c) ≤ (m : Rat) * δ := by
        rw [← fsum_const]; exact fsum_le _ _ _ (hdiff b)
      have := Rat.mul_nonneg (hlam.1 b) (by grind : 0 ≤ (m : Rat) * δ - fsum m (fun c => W b c - W' b c))
      grind
    rw [fsum_mul_right, hlam.2] at h1
    grind
  -- Bound Part 2: `∑_i λ_i ((∑_b W_{ib})^2 - (∑_b W'_{ib})^2) ≤ 2 m δ`
  have hpart2 :
      fsum m (fun b => fsum m (fun c =>
        fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)))) ≤ 2 * (m : Rat) * δ := by
    -- Swap `i` to outermost
    have hswap1 :
        fsum m (fun b => fsum m (fun c =>
          fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c)))) =
        fsum m (fun i => lam i *
          ((fsum m (fun b => W i b)) * (fsum m (fun c => W i c)) -
           (fsum m (fun b => W' i b)) * (fsum m (fun c => W' i c)))) := by
      have hsw_c : ∀ b,
          fsum m (fun c => fsum m (fun i => lam i * (W i b * W i c - W' i b * W' i c))) =
          fsum m (fun i => fsum m (fun c => lam i * (W i b * W i c - W' i b * W' i c))) :=
        fun b => fsum_swap m m _
      rw [fsum_congr m _ _ hsw_c, fsum_swap m m]
      apply fsum_congr; intro i
      have hinner :
          fsum m (fun b => fsum m (fun c => lam i * (W i b * W i c - W' i b * W' i c))) =
          lam i * (fsum m (fun b => fsum m (fun c => W i b * W i c)) -
                   fsum m (fun b => fsum m (fun c => W' i b * W' i c))) := by
        have h1 : ∀ b, fsum m (fun c => lam i * (W i b * W i c - W' i b * W' i c)) =
            lam i * (fsum m (fun c => W i b * W i c) - fsum m (fun c => W' i b * W' i c)) := by
          intro b; rw [fsum_mul_left, fsum_sub]
        rw [fsum_congr m _ _ h1, fsum_mul_left, fsum_sub]
      rw [hinner]
      congr 1
      have hsq : ∀ (v : Fin m → Rat),
          fsum m (fun b => fsum m (fun c => v b * v c)) =
          fsum m (fun b => v b) * fsum m (fun c => v c) := by
        intro v
        have h1 : ∀ b, fsum m (fun c => v b * v c) = v b * fsum m (fun c => v c) :=
          fun b => fsum_mul_left m (v b) v
        rw [fsum_congr m _ _ h1, fsum_mul_right]
      rw [hsq (W i), hsq (W' i)]
    rw [hswap1]
    have h1 : fsum m (fun i => lam i *
        ((fsum m (fun b => W i b)) * (fsum m (fun c => W i c)) -
         (fsum m (fun b => W' i b)) * (fsum m (fun c => W' i c)))) ≤
        fsum m (fun i => lam i * (2 * (m : Rat) * δ)) := by
      apply fsum_le; intro i
      let s := fsum m (fun b => W i b)
      let s' := fsum m (fun b => W' i b)
      have hs0 : 0 ≤ s := fsum_nonneg _ _ (hW0 i)
      have hs'0 : 0 ≤ s' := fsum_nonneg _ _ (hW'0 i)
      have hs1 : s ≤ 1 := hrow i
      have hs'1 : s' ≤ 1 := hrow' i
      have hdiff_s : s - s' ≤ (m : Rat) * δ := by
        dsimp only [s, s']; rw [← fsum_sub, ← fsum_const]; exact fsum_le _ _ _ (hdiff i)
      have hge_s : 0 ≤ s - s' := by
        dsimp only [s, s']; rw [← fsum_sub]
        exact fsum_nonneg _ _ (fun b => by have := hWle i b; grind)
      have hsq_bound : s * s - s' * s' ≤ 2 * (m : Rat) * δ := by
        have hfact : s * s - s' * s' = (s + s') * (s - s') := by grind
        have h1 := Rat.mul_nonneg (show 0 ≤ 2 - (s + s') by grind) hge_s
        have h2 : (s + s') * (s - s') ≤ 2 * (s - s') := by grind
        grind
      have := Rat.mul_nonneg (hlam.1 i) (show 0 ≤ 2 * (m : Rat) * δ - (s * s - s' * s') by grind)
      grind
    rw [fsum_mul_right, hlam.2] at h1
    grind
  grind

end MultiscaleEquilibrium
