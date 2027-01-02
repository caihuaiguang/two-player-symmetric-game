/-
MultiscaleEquilibrium/Dyadic.lean — Aligned dyadic block averages P_j,
cyclic translations U_j, causal block predictors Phat_j, and L^2 inner-product
identities on Fin (2^K) with zero Mathlib dependencies.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum

namespace MultiscaleEquilibrium

/-- `2^j > 0` for all `j`. -/
theorem pow2_pos (j : Nat) : 0 < 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

/-- Cast of a positive `Nat` to `Rat` is strictly positive. -/
theorem natCast_pos_rat {m : Nat} (hm : 0 < m) : (0 : Rat) < (m : Rat) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk := ih (by omega)
      have hcast : ((k' + 2 : Nat) : Rat) = ((k' + 1 : Nat) : Rat) + 1 := by grind
      grind

theorem pow2_pos_rat (j : Nat) : (0 : Rat) < ((2 ^ j : Nat) : Rat) :=
  natCast_pos_rat (pow2_pos j)

theorem pow2_ne_zero_rat (j : Nat) : ((2 ^ j : Nat) : Rat) ≠ 0 := by
  have h := pow2_pos_rat j
  grind

theorem mul_div_cancel_left_rat {a : Rat} (ha : a ≠ 0) (b : Rat) : a * b / a = b := by
  grind

theorem mul_div_cancel_rat {a : Rat} (ha : a ≠ 0) (b : Rat) : a * (b / a) = b := by
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a / b < 0
  · have hpos : 0 < (-(a / b)) * b := Rat.mul_pos (by grind) hb
    have hmul : (-(a / b)) * b = -a := by grind
    grind
  · grind

/-- `2^K = 2^(K - j) * 2^j` whenever `j ≤ K`. -/
theorem pow2_split {K j : Nat} (hj : j ≤ K) : 2 ^ K = 2 ^ (K - j) * 2 ^ j := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hj]

/-- Index bound for an aligned `2^j`-block inside `2^K`. -/
theorem block_idx_lt {K j : Nat} (hj : j ≤ K) (t : Nat) (ht : t < 2 ^ K)
    (r : Nat) (hr : r < 2 ^ j) :
    (t / 2 ^ j) * 2 ^ j + r < 2 ^ K := by
  have hsplit := pow2_split hj
  have hb : 0 < 2 ^ j := pow2_pos j
  have hq : t / 2 ^ j < 2 ^ (K - j) := by
    rw [Nat.div_lt_iff_lt_mul hb]
    omega
  have hmul : (t / 2 ^ j + 1) * 2 ^ j ≤ 2 ^ (K - j) * 2 ^ j :=
    Nat.mul_le_mul_right (2 ^ j) hq
  have hsucc : (t / 2 ^ j + 1) * 2 ^ j = (t / 2 ^ j) * 2 ^ j + 2 ^ j :=
    Nat.succ_mul (t / 2 ^ j) (2 ^ j)
  omega

/-- Index bound for `q * 2^j + r < 2^K` when `q < 2^(K-j)` and `r < 2^j`. -/
theorem block_qr_lt {K j : Nat} (hj : j ≤ K) (q : Nat) (hq : q < 2 ^ (K - j))
    (r : Nat) (hr : r < 2 ^ j) :
    q * 2 ^ j + r < 2 ^ K := by
  have hsplit := pow2_split hj
  have hmul : (q + 1) * 2 ^ j ≤ 2 ^ (K - j) * 2 ^ j :=
    Nat.mul_le_mul_right (2 ^ j) hq
  have hsucc : (q + 1) * 2 ^ j = q * 2 ^ j + 2 ^ j := Nat.succ_mul q (2 ^ j)
  omega

/-- `(q * b + r) / b = q` when `r < b`. -/
theorem mul_add_div_eq (q b r : Nat) (hr : r < b) : (q * b + r) / b = q := by
  have hb : 0 < b := by omega
  rw [Nat.mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Sum of `g` over the `q`-th aligned `2^j`-block. -/
def blockSum (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat) (q : Fin (2 ^ (K - j))) : Rat :=
  fsum (2 ^ j) (fun r => g ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩)

/-- Aligned dyadic block average `P_j g` on `Fin (2^K)`. -/
def blockAvg (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  (fsum (2 ^ j) (fun r =>
    g ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩)) /
  ((2 ^ j : Nat) : Rat)

/-- On block `(q, r)`, `blockAvg` equals `blockSum q / 2^j`, independent of `r`. -/
theorem blockAvg_at_qr (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat)
    (q : Fin (2 ^ (K - j))) (r : Fin (2 ^ j)) :
    blockAvg K j hj g ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩ =
    blockSum K j hj g q / ((2 ^ j : Nat) : Rat) := by
  unfold blockAvg blockSum
  congr 1
  apply fsum_congr
  intro r'
  have hdiv : (q.val * 2 ^ j + r.val) / 2 ^ j = q.val :=
    mul_add_div_eq q.val (2 ^ j) r.val r.isLt
  congr 1
  exact Fin.ext (by simp only [hdiv])

/-- `P_0` is the identity operator. -/
theorem blockAvg_zero (K : Nat) (g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K 0 (Nat.zero_le K) g t = g t := by
  unfold blockAvg
  simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one]
  change (0 + g ⟨t.val + 0, _⟩) / (1 : Rat) = g t
  have hidx : (⟨t.val + 0, by have := t.isLt; omega⟩ : Fin (2 ^ K)) = t :=
    Fin.ext (Nat.add_zero t.val)
  rw [hidx]
  grind

/-- `blockAvg` is linear in `g`. -/
theorem blockAvg_add (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj (fun s => f s + g s) t = blockAvg K j hj f t + blockAvg K j hj g t := by
  unfold blockAvg
  rw [fsum_add]
  grind

theorem blockAvg_sub (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj (fun s => f s - g s) t = blockAvg K j hj f t - blockAvg K j hj g t := by
  unfold blockAvg
  rw [fsum_sub]
  grind

theorem blockAvg_mul_left (K j : Nat) (hj : j ≤ K) (c : Rat) (g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj (fun s => c * g s) t = c * blockAvg K j hj g t := by
  unfold blockAvg
  rw [fsum_mul_left]
  grind

theorem blockAvg_const (K j : Nat) (hj : j ≤ K) (c : Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj (fun _ => c) t = c := by
  unfold blockAvg
  rw [fsum_const]
  exact mul_div_cancel_left_rat (pow2_ne_zero_rat j) c

theorem blockAvg_nonneg (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat)
    (hg : ∀ s, 0 ≤ g s) (t : Fin (2 ^ K)) :
    0 ≤ blockAvg K j hj g t := by
  unfold blockAvg
  have hs : 0 ≤ fsum (2 ^ j) (fun r =>
      g ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩) :=
    fsum_nonneg _ _ (fun r => hg _)
  exact rat_div_nonneg hs (pow2_pos_rat j)

theorem blockAvg_le (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat)
    (hfg : ∀ s, f s ≤ g s) (t : Fin (2 ^ K)) :
    blockAvg K j hj f t ≤ blockAvg K j hj g t := by
  have h := blockAvg_nonneg K j hj (fun s => g s - f s) (fun s => by have := hfg s; grind) t
  rw [blockAvg_sub] at h
  grind

/-- Splitting a sum over `Fin (2^K)` into `2^(K-j)` blocks of size `2^j`. -/
theorem fsum_pow2_split (K j : Nat) (hj : j ≤ K) (f : Fin (2 ^ K) → Rat) :
    fsum (2 ^ K) f =
    fsum (2 ^ (K - j)) (fun q =>
      fsum (2 ^ j) (fun r => f ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩)) := by
  rw [fsum_cast (pow2_split hj) f
    (fun i : Fin (2 ^ (K - j) * 2 ^ j) => f ⟨i.val, by rw [pow2_split hj]; exact i.isLt⟩)
    (fun _ _ _ => rfl)]
  rw [fsum_mul_split (2 ^ (K - j)) (2 ^ j)]

/-- Unnormalized `L^2` inner product on `Fin (2^K)`. -/
def ip2 (K : Nat) (f g : Fin (2 ^ K) → Rat) : Rat :=
  fsum (2 ^ K) (fun t => f t * g t)

/-- Unnormalized `L^2` squared norm on `Fin (2^K)`. -/
def norm2Sq (K : Nat) (f : Fin (2 ^ K) → Rat) : Rat :=
  ip2 K f f

theorem ip2_comm (K : Nat) (f g : Fin (2 ^ K) → Rat) : ip2 K f g = ip2 K g f := by
  unfold ip2
  apply fsum_congr
  intro t
  grind

theorem ip2_add_left (K : Nat) (f₁ f₂ g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => f₁ t + f₂ t) g = ip2 K f₁ g + ip2 K f₂ g := by
  unfold ip2
  rw [← fsum_add]
  apply fsum_congr; intro t; grind

theorem ip2_sub_left (K : Nat) (f₁ f₂ g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => f₁ t - f₂ t) g = ip2 K f₁ g - ip2 K f₂ g := by
  unfold ip2
  rw [← fsum_sub]
  apply fsum_congr; intro t; grind

theorem ip2_add_right (K : Nat) (f g₁ g₂ : Fin (2 ^ K) → Rat) :
    ip2 K f (fun t => g₁ t + g₂ t) = ip2 K f g₁ + ip2 K f g₂ := by
  rw [ip2_comm, ip2_add_left, ip2_comm K g₁ f, ip2_comm K g₂ f]

theorem ip2_sub_right (K : Nat) (f g₁ g₂ : Fin (2 ^ K) → Rat) :
    ip2 K f (fun t => g₁ t - g₂ t) = ip2 K f g₁ - ip2 K f g₂ := by
  rw [ip2_comm, ip2_sub_left, ip2_comm K g₁ f, ip2_comm K g₂ f]

theorem ip2_mul_left (K : Nat) (c : Rat) (f g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => c * f t) g = c * ip2 K f g := by
  unfold ip2
  rw [← fsum_mul_left]
  apply fsum_congr; intro t; grind

theorem norm2Sq_nonneg (K : Nat) (f : Fin (2 ^ K) → Rat) : 0 ≤ norm2Sq K f := by
  unfold norm2Sq ip2
  exact fsum_nonneg _ _ (fun t => sq_nonneg (f t))

theorem ip2_cauchy_schwarz (K : Nat) (f g : Fin (2 ^ K) → Rat) :
    ip2 K f g * ip2 K f g ≤ norm2Sq K f * norm2Sq K g :=
  fsum_cauchy_schwarz (2 ^ K) f g

/-- Core symmetric block formula:
    `⟨P_j f, g⟩ = ∑_q (blockSum f q) * (blockSum g q) / 2^j`. -/
theorem ip2_blockAvg_eq (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat) :
    ip2 K (blockAvg K j hj f) g =
    fsum (2 ^ (K - j)) (fun q => (blockSum K j hj f q / ((2 ^ j : Nat) : Rat)) * blockSum K j hj g q) := by
  unfold ip2
  rw [fsum_pow2_split K j hj]
  apply fsum_congr
  intro q
  have hconst : fsum (2 ^ j) (fun r =>
      blockAvg K j hj f ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩ *
      g ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩) =
      fsum (2 ^ j) (fun r =>
      (blockSum K j hj f q / ((2 ^ j : Nat) : Rat)) *
      g ⟨q.val * 2 ^ j + r.val, block_qr_lt hj q.val q.isLt r.val r.isLt⟩) := by
    apply fsum_congr
    intro r
    rw [blockAvg_at_qr]
  rw [hconst, fsum_mul_left]
  rfl

/-- Self-adjointness: `⟨P_j f, g⟩ = ⟨f, P_j g⟩`. -/
theorem ip2_blockAvg_self_adjoint (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat) :
    ip2 K (blockAvg K j hj f) g = ip2 K f (blockAvg K j hj g) := by
  rw [ip2_blockAvg_eq, ip2_comm, ip2_blockAvg_eq]
  apply fsum_congr
  intro q
  grind

/-- `P_j` preserves total sum: `∑_t (P_j f)(t) = ∑_t f(t)`. -/
theorem fsum_blockAvg (K j : Nat) (hj : j ≤ K) (f : Fin (2 ^ K) → Rat) :
    fsum (2 ^ K) (blockAvg K j hj f) = fsum (2 ^ K) f := by
  have h1 : fsum (2 ^ K) (blockAvg K j hj f) = ip2 K (blockAvg K j hj f) (fun _ => 1) := by
    unfold ip2; apply fsum_congr; intro t; grind
  have h2 : fsum (2 ^ K) f = ip2 K f (fun _ => 1) := by
    unfold ip2; apply fsum_congr; intro t; grind
  rw [h1, h2, ip2_blockAvg_self_adjoint]
  unfold ip2
  apply fsum_congr
  intro t
  rw [blockAvg_const]

/-- Absorption of aligned dyadic projections: for `j ≤ k ≤ K`, `P_k (P_j f) = P_k f`. -/
theorem blockAvg_absorb_left (K j k : Nat) (hjk : j ≤ k) (hk : k ≤ K)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K k hk (blockAvg K j (Nat.le_trans hjk hk) f) t = blockAvg K k hk f t := by
  have hj : j ≤ K := Nat.le_trans hjk hk
  let base := (t.val / 2 ^ k) * 2 ^ k
  change (fsum (2 ^ k) (fun r =>
      blockAvg K j hj f ⟨base + r.val, block_idx_lt hk t.val t.isLt r.val r.isLt⟩)) /
      ((2 ^ k : Nat) : Rat) =
    (fsum (2 ^ k) (fun r =>
      f ⟨base + r.val, block_idx_lt hk t.val t.isLt r.val r.isLt⟩)) /
      ((2 ^ k : Nat) : Rat)
  congr 1
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := pow2_split hjk
  have hsplit_lhs :
      fsum (2 ^ k) (fun r =>
        blockAvg K j hj f ⟨base + r.val, block_idx_lt hk t.val t.isLt r.val r.isLt⟩) =
      fsum (2 ^ (k - j)) (fun q' =>
        fsum (2 ^ j) (fun r' =>
          blockAvg K j hj f ⟨base + (q'.val * 2 ^ j + r'.val),
            block_idx_lt hk t.val t.isLt (q'.val * 2 ^ j + r'.val)
              (block_qr_lt hjk q'.val q'.isLt r'.val r'.isLt)⟩)) := by
    rw [fsum_cast hpow _
      (fun i : Fin (2 ^ (k - j) * 2 ^ j) =>
        blockAvg K j hj f ⟨base + i.val, block_idx_lt hk t.val t.isLt i.val (by rw [hpow]; exact i.isLt)⟩)
      (fun _ _ _ => rfl)]
    rw [fsum_mul_split (2 ^ (k - j)) (2 ^ j)]
  have hsplit_rhs :
      fsum (2 ^ k) (fun r =>
        f ⟨base + r.val, block_idx_lt hk t.val t.isLt r.val r.isLt⟩) =
      fsum (2 ^ (k - j)) (fun q' =>
        fsum (2 ^ j) (fun r' =>
          f ⟨base + (q'.val * 2 ^ j + r'.val),
            block_idx_lt hk t.val t.isLt (q'.val * 2 ^ j + r'.val)
              (block_qr_lt hjk q'.val q'.isLt r'.val r'.isLt)⟩)) := by
    rw [fsum_cast hpow _
      (fun i : Fin (2 ^ (k - j) * 2 ^ j) =>
        f ⟨base + i.val, block_idx_lt hk t.val t.isLt i.val (by rw [hpow]; exact i.isLt)⟩)
      (fun _ _ _ => rfl)]
    rw [fsum_mul_split (2 ^ (k - j)) (2 ^ j)]
  rw [hsplit_lhs, hsplit_rhs]
  apply fsum_congr
  intro q'
  -- Express `base + (q' * 2^j + r')` as `Q * 2^j + r'`
  let Q_val := (t.val / 2 ^ k) * 2 ^ (k - j) + q'.val
  have hQ_eq : base + (q'.val * 2 ^ j + 0) = Q_val * 2 ^ j := by
    dsimp only [base, Q_val]
    rw [hpow, Nat.add_zero, ← Nat.mul_assoc, Nat.add_mul]
  have hQ_lt : Q_val < 2 ^ (K - j) := by
    have hb : 0 < 2 ^ j := pow2_pos j
    have hlt := block_idx_lt hk t.val t.isLt (q'.val * 2 ^ j + 0)
      (block_qr_lt hjk q'.val q'.isLt 0 hb)
    rw [hQ_eq, pow2_split hj] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  let Q : Fin (2 ^ (K - j)) := ⟨Q_val, hQ_lt⟩
  have hidx_eq : ∀ r' : Fin (2 ^ j),
      (⟨base + (q'.val * 2 ^ j + r'.val),
        block_idx_lt hk t.val t.isLt (q'.val * 2 ^ j + r'.val)
          (block_qr_lt hjk q'.val q'.isLt r'.val r'.isLt)⟩ : Fin (2 ^ K)) =
      ⟨Q.val * 2 ^ j + r'.val, block_qr_lt hj Q.val Q.isLt r'.val r'.isLt⟩ := by
    intro r'
    apply Fin.ext
    dsimp only [Q]
    omega
  have hlhs_sub : fsum (2 ^ j) (fun r' =>
      blockAvg K j hj f ⟨base + (q'.val * 2 ^ j + r'.val),
        block_idx_lt hk t.val t.isLt (q'.val * 2 ^ j + r'.val)
          (block_qr_lt hjk q'.val q'.isLt r'.val r'.isLt)⟩) =
      fsum (2 ^ j) (fun _ => blockSum K j hj f Q / ((2 ^ j : Nat) : Rat)) := by
    apply fsum_congr
    intro r'
    rw [hidx_eq r', blockAvg_at_qr]
  rw [hlhs_sub, fsum_const, mul_div_cancel_rat (pow2_ne_zero_rat j)]
  unfold blockSum
  apply fsum_congr
  intro r'
  rw [← hidx_eq r']

/-- Absorption on the right: for `j ≤ k ≤ K`, `P_j (P_k f) = P_k f`. -/
theorem blockAvg_absorb_right (K j k : Nat) (hjk : j ≤ k) (hk : k ≤ K)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j (Nat.le_trans hjk hk) (blockAvg K k hk f) t = blockAvg K k hk f t := by
  have hj : j ≤ K := Nat.le_trans hjk hk
  have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := pow2_split hjk
  -- Every point in the `2^j`-block of `t` lies in the same `2^k`-block as `t`
  have hsame : ∀ r : Fin (2 ^ j),
      ((t.val / 2 ^ j) * 2 ^ j + r.val) / 2 ^ k = t.val / 2 ^ k := by
    intro r
    have hdiv_step : ((t.val / 2 ^ j) * 2 ^ j + r.val) / 2 ^ k =
        (((t.val / 2 ^ j) * 2 ^ j + r.val) / 2 ^ j) / 2 ^ (k - j) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hjk]
    have hdiv_t : t.val / 2 ^ k = (t.val / 2 ^ j) / 2 ^ (k - j) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hjk]
    rw [hdiv_step, mul_add_div_eq (t.val / 2 ^ j) (2 ^ j) r.val r.isLt, hdiv_t]
  unfold blockAvg
  have hconst : fsum (2 ^ j) (fun r =>
      fsum (2 ^ k) (fun r' =>
        f ⟨(((t.val / 2 ^ j) * 2 ^ j + r.val) / 2 ^ k) * 2 ^ k + r'.val,
          block_idx_lt hk _ (block_idx_lt hj t.val t.isLt r.val r.isLt) r'.val r'.isLt⟩) /
        ((2 ^ k : Nat) : Rat)) =
      fsum (2 ^ j) (fun _ =>
      fsum (2 ^ k) (fun r' =>
        f ⟨(t.val / 2 ^ k) * 2 ^ k + r'.val, block_idx_lt hk t.val t.isLt r'.val r'.isLt⟩) /
        ((2 ^ k : Nat) : Rat)) := by
    apply fsum_congr
    intro r
    congr 1
    apply fsum_congr
    intro r'
    congr 1
    exact Fin.ext (by simp only [hsame r])
  rw [hconst, fsum_const]
  exact mul_div_cancel_left_rat (pow2_ne_zero_rat j) _

theorem blockAvg_scale_congr (K k₁ k₂ : Nat) (h : k₁ = k₂) (hk₁ : k₁ ≤ K) (hk₂ : k₂ ≤ K)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K k₁ hk₁ f t = blockAvg K k₂ hk₂ f t := by
  subst h
  rfl

/-- General absorption: `P_j (P_k f) = P_{max j k} f`. -/
theorem blockAvg_comp (K j k : Nat) (hj : j ≤ K) (hk : k ≤ K)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj (blockAvg K k hk f) t =
    blockAvg K (max j k) (Nat.max_le.mpr ⟨hj, hk⟩) f t := by
  by_cases hjk : j ≤ k
  · rw [blockAvg_absorb_right K j k hjk hk f t]
    exact blockAvg_scale_congr K k (max j k) (Nat.max_eq_right hjk).symm hk _ f t
  · have hkj : k ≤ j := by omega
    rw [blockAvg_absorb_left K k j hkj hj f t]
    exact blockAvg_scale_congr K j (max j k) (Nat.max_eq_left hkj).symm hj _ f t

/-- Coarser-scale scalar inner product identity:
    `⟨P_j f, P_k g⟩ = ⟨f, P_{max j k} g⟩`. -/
theorem ip2_blockAvg_pair (K j k : Nat) (hj : j ≤ K) (hk : k ≤ K)
    (f g : Fin (2 ^ K) → Rat) :
    ip2 K (blockAvg K j hj f) (blockAvg K k hk g) =
    ip2 K f (blockAvg K (max j k) (Nat.max_le.mpr ⟨hj, hk⟩) g) := by
  rw [ip2_blockAvg_self_adjoint]
  unfold ip2
  apply fsum_congr
  intro t
  rw [blockAvg_comp]

/-- Index bijection for cyclic translation by `2^j` on `Fin (2^K)`. -/
def shiftPastIdx (K j : Nat) (t : Fin (2 ^ K)) : Fin (2 ^ K) :=
  ⟨(t.val + 2 ^ K - 2 ^ j) % 2 ^ K, Nat.mod_lt _ (pow2_pos K)⟩

def shiftFutureIdx (K j : Nat) (t : Fin (2 ^ K)) : Fin (2 ^ K) :=
  ⟨(t.val + 2 ^ j) % 2 ^ K, Nat.mod_lt _ (pow2_pos K)⟩

/-- Cyclic translation by `2^j` positions into the past: `(U_j f)(t) = f((t - 2^j) mod 2^K)`. -/
def shiftPast (K j : Nat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  f (shiftPastIdx K j t)

/-- Cyclic translation by `2^j` positions into the future (adjoint of `U_j`). -/
def shiftFuture (K j : Nat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  f (shiftFutureIdx K j t)

theorem shift_cancel_left (M B x : Nat) (hB : B ≤ M) (hx : x < M) :
    ((x + M - B) % M + B) % M = x := by
  by_cases h : x < B
  · have h1 : (x + M - B) % M = x + M - B := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : x + M - B + B = x + M := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have h1 : x + M - B = (x - B) + M := by omega
    have hlt1 : x - B < M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have h2 : x - B + B = x := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

theorem shift_cancel_right (M B x : Nat) (hB : B ≤ M) (hx : x < M) :
    ((x + B) % M + M - B) % M = x := by
  by_cases h : x + B < M
  · rw [Nat.mod_eq_of_lt h]
    have h1 : x + B + M - B = x + M := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hlt1 : x + B - M < M := by omega
    have h1 : (x + B) % M = x + B - M := by
      have heq : x + B = (x + B - M) + M := by omega
      calc (x + B) % M = ((x + B - M) + M) % M := congrArg (· % M) heq
        _ = (x + B - M) % M := Nat.add_mod_right _ _
        _ = x + B - M := Nat.mod_eq_of_lt hlt1
    rw [h1]
    have h2 : x + B - M + M - B = x := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

theorem shiftFuture_shiftPastIdx (K j : Nat) (hj : j ≤ K) (t : Fin (2 ^ K)) :
    shiftFutureIdx K j (shiftPastIdx K j t) = t := by
  apply Fin.ext
  exact shift_cancel_left (2 ^ K) (2 ^ j) t.val (Nat.pow_le_pow_right (by decide) hj) t.isLt

theorem shiftPast_shiftFutureIdx (K j : Nat) (hj : j ≤ K) (t : Fin (2 ^ K)) :
    shiftPastIdx K j (shiftFutureIdx K j t) = t := by
  apply Fin.ext
  exact shift_cancel_right (2 ^ K) (2 ^ j) t.val (Nat.pow_le_pow_right (by decide) hj) t.isLt

/-- Adjointness of cyclic shifts: `⟨U_j f, g⟩ = ⟨f, U_j^T g⟩`. -/
theorem ip2_shiftPast_adjoint (K j : Nat) (hj : j ≤ K) (f g : Fin (2 ^ K) → Rat) :
    ip2 K (shiftPast K j f) g = ip2 K f (shiftFuture K j g) := by
  unfold ip2 shiftPast shiftFuture
  have h := fsum_reindex (2 ^ K) (shiftFutureIdx K j) (shiftPastIdx K j)
    (shiftPast_shiftFutureIdx K j hj) (shiftFuture_shiftPastIdx K j hj)
    (fun t => f (shiftPastIdx K j t) * g t)
  rw [← h]
  apply fsum_congr
  intro t
  rw [shiftPast_shiftFutureIdx K j hj t]

/-- `U_j` preserves total sum. -/
theorem fsum_shiftPast (K j : Nat) (hj : j ≤ K) (f : Fin (2 ^ K) → Rat) :
    fsum (2 ^ K) (shiftPast K j f) = fsum (2 ^ K) f := by
  unfold shiftPast
  exact fsum_reindex (2 ^ K) (shiftPastIdx K j) (shiftFutureIdx K j)
    (shiftFuture_shiftPastIdx K j hj) (shiftPast_shiftFutureIdx K j hj) f

/-- `U_j` preserves `L^2` norm. -/
theorem norm2Sq_shiftPast (K j : Nat) (hj : j ≤ K) (f : Fin (2 ^ K) → Rat) :
    norm2Sq K (shiftPast K j f) = norm2Sq K f := by
  unfold norm2Sq ip2 shiftPast
  exact fsum_reindex (2 ^ K) (shiftPastIdx K j) (shiftFutureIdx K j)
    (shiftFuture_shiftPastIdx K j hj) (shiftPast_shiftFutureIdx K j hj) (fun t => f t * f t)

/-- `U_j` commutes with `P_j` (and is constant on `2^j`-blocks): on `t < 2^j`,
    causal predictor `predPast` uses `x0`; on `t ≥ 2^j`, it equals `U_j (P_j f)`. -/
def predPast (K j : Nat) (hj : j ≤ K) (x0 : Rat) (f : Fin (2 ^ K) → Rat)
    (t : Fin (2 ^ K)) : Rat :=
  if t.val < 2 ^ j then x0 else shiftPast K j (blockAvg K j hj f) t

/-- Difference between causal predictor `predPast` and cyclic predictor `U_j P_j`:
    vanishes for all `t ≥ 2^j`, and on `t < 2^j` is `x0 - U_j (P_j f) t`. -/
theorem predPast_eq_shiftPast_of_ge (K j : Nat) (hj : j ≤ K) (x0 : Rat)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) (ht : 2 ^ j ≤ t.val) :
    predPast K j hj x0 f t = shiftPast K j (blockAvg K j hj f) t := by
  unfold predPast
  have hnot : ¬ (t.val < 2 ^ j) := by omega
  simp only [hnot, ↓reduceIte]

/-- Vectorized (coordinatewise) block average `P_j u` on `Fin (2^K) → Fin n → Rat`. -/
def blockAvgVec (K j n : Nat) (hj : j ≤ K) (u : Fin (2 ^ K) → Fin n → Rat)
    (t : Fin (2 ^ K)) (a : Fin n) : Rat :=
  blockAvg K j hj (fun s => u s a) t

/-- Vectorized causal predictor `Phat_j u` on `Fin (2^K) → Fin n → Rat`. -/
def predPastVec (K j n : Nat) (hj : j ≤ K) (x0 : Fin n → Rat)
    (u : Fin (2 ^ K) → Fin n → Rat) (t : Fin (2 ^ K)) (a : Fin n) : Rat :=
  predPast K j hj (x0 a) (fun s => u s a) t

/-- A vector `x : Fin n → Rat` is a probability distribution in `Δ_n`. -/
def isDist (n : Nat) (x : Fin n → Rat) : Prop :=
  (∀ a, 0 ≤ x a) ∧ fsum n x = 1

/-- Block averages preserve `Δ_n`. -/
theorem blockAvgVec_isDist (K j n : Nat) (hj : j ≤ K) (u : Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ t, isDist n (u t)) (t : Fin (2 ^ K)) :
    isDist n (blockAvgVec K j n hj u t) := by
  constructor
  · intro a
    exact blockAvg_nonneg K j hj (fun s => u s a) (fun s => (hu s).1 a) t
  · unfold blockAvgVec blockAvg
    have hdiv : fsum n (fun a => fsum (2 ^ j) (fun r =>
        u ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩ a) /
        ((2 ^ j : Nat) : Rat)) =
        fsum n (fun a => fsum (2 ^ j) (fun r =>
        u ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩ a)) /
        ((2 ^ j : Nat) : Rat) := by
      have h1 : ∀ a, fsum (2 ^ j) (fun r =>
          u ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩ a) /
          ((2 ^ j : Nat) : Rat) =
          fsum (2 ^ j) (fun r =>
          u ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩ a) *
          (1 / ((2 ^ j : Nat) : Rat)) := by
        intro a; grind
      rw [fsum_congr n _ _ h1, fsum_mul_right]
      grind
    rw [hdiv, fsum_swap]
    have hones : fsum (2 ^ j) (fun r => fsum n (fun a =>
        u ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩ a)) =
        fsum (2 ^ j) (fun _ => (1 : Rat)) := by
      apply fsum_congr
      intro r
      exact (hu _).2
    rw [hones, fsum_const]
    have hne := pow2_ne_zero_rat j
    grind

/-- Causal predictors preserve `Δ_n`. -/
theorem predPastVec_isDist (K j n : Nat) (hj : j ≤ K) (x0 : Fin n → Rat)
    (hx0 : isDist n x0) (u : Fin (2 ^ K) → Fin n → Rat)
    (hu : ∀ t, isDist n (u t)) (t : Fin (2 ^ K)) :
    isDist n (predPastVec K j n hj x0 u t) := by
  by_cases h : t.val < 2 ^ j
  · have heq : predPastVec K j n hj x0 u t = x0 := by
      funext a; unfold predPastVec predPast; simp only [h, ↓reduceIte]
    rw [heq]; exact hx0
  · have heq : predPastVec K j n hj x0 u t =
        blockAvgVec K j n hj u (shiftPastIdx K j t) := by
      funext a; unfold predPastVec predPast shiftPast blockAvgVec
      simp only [h, ↓reduceIte]
    rw [heq]
    exact blockAvgVec_isDist K j n hj u hu (shiftPastIdx K j t)

end MultiscaleEquilibrium
