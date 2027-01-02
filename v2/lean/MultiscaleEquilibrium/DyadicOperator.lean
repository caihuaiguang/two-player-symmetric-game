/-
MultiscaleEquilibrium/DyadicOperator.lean — Pure-Rat formalization of Appendix A
(L^2 contraction and Calderón–Zygmund weak-L^1 tail bound for the dyadic shift
operator V = (1/40) ∑_{j<K} c_j (I - U_j) P_j) and Lemma 4 (pure-Rat dyadic
information bound with zero sqrt, zero log, and zero Mathlib dependencies).
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic

namespace MultiscaleEquilibrium

/-! ### Part 1: Elementary `Nat`/`Rat` helpers and rational decay coefficients -/

theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := pow2_pos n
    omega

theorem nat_le_pow2_pred {j : Nat} (hj : 1 ≤ j) : j ≤ 2 ^ (j - 1) := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ m := pow2_pos m
      omega

theorem natCast_le_rat {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; grind
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; grind
    · have h1 := ih (by omega)
      have hcast : ((b + 1 : Nat) : Rat) = (b : Rat) + 1 := by grind
      grind

theorem intCast_le_rat {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hd : 0 ≤ b - a := by omega
  obtain ⟨k, hk⟩ : ∃ k : Nat, b - a = (k : Int) := ⟨(b - a).toNat, by omega⟩
  have hb : b = a + (k : Int) := by omega
  have hcast : (b : Rat) = (a : Rat) + (k : Rat) := by
    rw [hb, Rat.intCast_add, Rat.intCast_natCast]
  have hk0 : (0 : Rat) ≤ (k : Rat) := natCast_le_rat (Nat.zero_le k)
  grind

theorem one_le_den_mul_of_pos {x : Rat} (hx : 0 < x) : (1 : Rat) ≤ (x.den : Rat) * x := by
  have heq : x = (x.num : Rat) / (x.den : Rat) := by
    have h1 := (Rat.num_divInt_den x).symm
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at h1
    exact h1
  have hden_pos : (0 : Rat) < (x.den : Rat) := natCast_pos_rat (Rat.den_pos x)
  have hden_ne : (x.den : Rat) ≠ 0 := by grind
  have hmul : (x.den : Rat) * x = (x.num : Rat) := by
    calc (x.den : Rat) * x
        = (x.den : Rat) * ((x.num : Rat) / (x.den : Rat)) := congrArg ((x.den : Rat) * ·) heq
      _ = (x.num : Rat) := mul_div_cancel_rat hden_ne (x.num : Rat)
  rw [hmul]
  have hnum_pos : (0 : Rat) < (x.num : Rat) := by
    rw [← hmul]; exact Rat.mul_pos hden_pos hx
  have hint : (1 : Int) ≤ x.num := by
    by_cases hle : x.num ≤ 0
    · have hle_r : (x.num : Rat) ≤ ((0 : Int) : Rat) := intCast_le_rat hle
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rw [h0] at hle_r
      grind
    · omega
  have h1 : ((1 : Int) : Rat) ≤ (x.num : Rat) := intCast_le_rat hint
  have h1' : ((1 : Int) : Rat) = 1 := rfl
  rw [h1'] at h1
  exact h1

/-- Rational AM-GM without square roots:
    if `X^2 ≤ α^2 * A * B` with `α > 0`, `lam > 0`, `A ≥ 0`, `B ≥ 0`,
    then `|X| ≤ (α / 2) * (lam * A + B / lam)`. -/
theorem rabs_le_amgm {X A B α lam : Rat} (hα : 0 < α) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsq : X * X ≤ α * α * A * B) :
    rabs X ≤ (α / 2) * (lam * A + B / lam) := by
  let R := (α / 2) * (lam * A + B / lam)
  have hR_nonneg : 0 ≤ R := by
    have h1 : 0 ≤ lam * A := Rat.mul_nonneg (by grind) hA
    have h2 : 0 ≤ B / lam := rat_div_nonneg hB hlam
    have h3 : 0 ≤ α / 2 := rat_div_nonneg (by grind) (by decide)
    exact Rat.mul_nonneg h3 (by grind)
  have hdiff_sq : 0 ≤ (α / 2) * (lam * A - B / lam) * ((α / 2) * (lam * A - B / lam)) :=
    sq_nonneg _
  have hlam_ne : lam ≠ 0 := by grind
  have hRsq : R * R - α * α * A * B =
      (α / 2) * (lam * A - B / lam) * ((α / 2) * (lam * A - B / lam)) := by
    dsimp only [R]
    have hcancel : lam * (B / lam) = B := mul_div_cancel_rat hlam_ne B
    have hmul : (lam * A) * (B / lam) = A * B := by
      calc (lam * A) * (B / lam) = A * (lam * (B / lam)) := by grind
        _ = A * B := by rw [hcancel]
    have h1 : (lam * A + B / lam) * (lam * A + B / lam) -
        (lam * A - B / lam) * (lam * A - B / lam) = 4 * ((lam * A) * (B / lam)) := by grind
    rw [hmul] at h1
    grind
  have hXsq_le : rabs X * rabs X ≤ R * R := by
    rw [rabs_sq]; grind
  have hX_nonneg : 0 ≤ rabs X := rabs_nonneg X
  by_cases hgt : R < rabs X
  · have hpos1 : 0 < rabs X - R := by grind
    have hpos2 : 0 < rabs X + R := by grind
    have hprod : 0 < (rabs X - R) * (rabs X + R) := Rat.mul_pos hpos1 hpos2
    grind
  · grind

/-- Rational upper bound on `2 * 2^(-r/2)`:
    `α_{2q} = 2 / 2^q` and `α_{2q+1} = (71 / 50) / 2^q`. -/
def alphaCoeff (r : Nat) : Rat :=
  if r % 2 = 0 then (2 : Rat) / ((2 ^ (r / 2) : Nat) : Rat)
  else ((71 : Rat) / 50) / ((2 ^ (r / 2) : Nat) : Rat)

theorem alphaCoeff_pos (r : Nat) : 0 < alphaCoeff r := by
  unfold alphaCoeff
  have hp := pow2_pos_rat (r / 2)
  split
  · by_cases h : (2 : Rat) / ((2 ^ (r / 2) : Nat) : Rat) ≤ 0
    · have hne : ((2 ^ (r / 2) : Nat) : Rat) ≠ 0 := by grind
      have hmul : ((2 ^ (r / 2) : Nat) : Rat) * ((2 : Rat) / ((2 ^ (r / 2) : Nat) : Rat)) = 2 :=
        mul_div_cancel_rat hne 2
      have hle : ((2 ^ (r / 2) : Nat) : Rat) * ((2 : Rat) / ((2 ^ (r / 2) : Nat) : Rat)) ≤ 0 := by
        have := Rat.mul_nonneg (show 0 ≤ ((2 ^ (r / 2) : Nat) : Rat) by grind)
          (show 0 ≤ -((2 : Rat) / ((2 ^ (r / 2) : Nat) : Rat)) by grind)
        grind
      grind
    · grind
  · by_cases h : ((71 : Rat) / 50) / ((2 ^ (r / 2) : Nat) : Rat) ≤ 0
    · have hne : ((2 ^ (r / 2) : Nat) : Rat) ≠ 0 := by grind
      have hmul : ((2 ^ (r / 2) : Nat) : Rat) * (((71 : Rat) / 50) / ((2 ^ (r / 2) : Nat) : Rat)) = 71 / 50 :=
        mul_div_cancel_rat hne (71 / 50)
      have hle : ((2 ^ (r / 2) : Nat) : Rat) * (((71 : Rat) / 50) / ((2 ^ (r / 2) : Nat) : Rat)) ≤ 0 := by
        have := Rat.mul_nonneg (show 0 ≤ ((2 ^ (r / 2) : Nat) : Rat) by grind)
          (show 0 ≤ -(((71 : Rat) / 50) / ((2 ^ (r / 2) : Nat) : Rat)) by grind)
        grind
      grind
    · grind

theorem pow2_mul_pow2_rat (a b : Nat) :
    ((2 ^ (a + b) : Nat) : Rat) = ((2 ^ a : Nat) : Rat) * ((2 ^ b : Nat) : Rat) := by
  rw [Nat.pow_add, Rat.natCast_mul]

theorem four_div_pow2_le_alpha_sq (r : Nat) :
    (4 : Rat) / ((2 ^ r : Nat) : Rat) ≤ alphaCoeff r * alphaCoeff r := by
  unfold alphaCoeff
  let q := r / 2
  have hqp : (0 : Rat) < ((2 ^ q : Nat) : Rat) := pow2_pos_rat q
  have hqne : ((2 ^ q : Nat) : Rat) ≠ 0 := by grind
  split
  · rename_i heven
    have hr : r = q + q := by omega
    have hpow : ((2 ^ r : Nat) : Rat) = ((2 ^ q : Nat) : Rat) * ((2 ^ q : Nat) : Rat) := by
      rw [hr, pow2_mul_pow2_rat]
    rw [hpow]
    change (4 : Rat) / (((2 ^ q : Nat) : Rat) * ((2 ^ q : Nat) : Rat)) ≤
      ((2 : Rat) / ((2 ^ q : Nat) : Rat)) * ((2 : Rat) / ((2 ^ q : Nat) : Rat))
    generalize ((2 ^ q : Nat) : Rat) = D at hqp hqne ⊢
    clear heven hr hpow
    have heq : (4 : Rat) / (D * D) = (2 / D) * (2 / D) := by grind
    rw [heq]
    exact Rat.le_refl
  · rename_i hodd
    have hr : r = q + q + 1 := by omega
    have hpow : ((2 ^ r : Nat) : Rat) = ((2 ^ q : Nat) : Rat) * ((2 ^ q : Nat) : Rat) * 2 := by
      rw [hr, Nat.pow_succ, Rat.natCast_mul, pow2_mul_pow2_rat]; rfl
    rw [hpow]
    change (4 : Rat) / (((2 ^ q : Nat) : Rat) * ((2 ^ q : Nat) : Rat) * 2) ≤
      (((71 : Rat) / 50) / ((2 ^ q : Nat) : Rat)) * (((71 : Rat) / 50) / ((2 ^ q : Nat) : Rat))
    generalize ((2 ^ q : Nat) : Rat) = D at hqp hqne ⊢
    have hD2 : 0 < D * D := Rat.mul_pos hqp hqp
    have hdiff : ((71 / 50) / D) * ((71 / 50) / D) - 4 / (D * D * 2) =
        ((41 : Rat) / 2500) / (D * D) := by grind
    have h41 : (0 : Rat) ≤ (41 : Rat) / 2500 := rat_div_nonneg (by decide) (by decide)
    have hnn : 0 ≤ ((41 : Rat) / 2500) / (D * D) := rat_div_nonneg h41 hD2
    grind

theorem sum_even_alpha (Q : Nat) :
    fsum Q (fun q => (8 * (q.val : Rat) + 2) / ((2 ^ q.val : Nat) : Rat)) =
    20 - (16 * (Q : Rat) + 20) / ((2 ^ Q : Nat) : Rat) := by
  induction Q with
  | zero => simp only [fsum, Nat.pow_zero]; grind
  | succ Q ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : ((2 ^ (Q + 1) : Nat) : Rat) = ((2 ^ Q : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ, Rat.natCast_mul]; rfl
    have hQ1 : ((Q + 1 : Nat) : Rat) = (Q : Rat) + 1 := by grind
    have hne := pow2_ne_zero_rat Q
    rw [hpow, hQ1]
    generalize ((2 ^ Q : Nat) : Rat) = D at hne ⊢
    grind

theorem sum_odd_alpha (Q : Nat) :
    fsum Q (fun q => (4 * (q.val : Rat) + 3) / ((2 ^ q.val : Nat) : Rat)) =
    14 - (8 * (Q : Rat) + 14) / ((2 ^ Q : Nat) : Rat) := by
  induction Q with
  | zero => simp only [fsum, Nat.pow_zero]; grind
  | succ Q ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : ((2 ^ (Q + 1) : Nat) : Rat) = ((2 ^ Q : Nat) : Rat) * 2 := by
      rw [Nat.pow_succ, Rat.natCast_mul]; rfl
    have hQ1 : ((Q + 1 : Nat) : Rat) = (Q : Rat) + 1 := by grind
    have hne := pow2_ne_zero_rat Q
    rw [hpow, hQ1]
    generalize ((2 ^ Q : Nat) : Rat) = D at hne ⊢
    grind

theorem sum_weighted_alpha_le_40 (K : Nat) :
    fsum K (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) ≤ 40 := by
  -- Bound by summing up to `2 * K` (which splits cleanly into `K` even + `K` odd terms)
  have hle_2K : fsum K (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) ≤
      fsum (2 * K) (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) := by
    have hsplit := fsum_add_split K K
      (fun r : Fin (K + K) => (2 * (r.val : Rat) + 1) * alphaCoeff r.val)
    have hcast : fsum (2 * K) (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) =
        fsum (K + K) (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) :=
      fsum_cast (by omega) _ _ (fun _ _ _ => rfl)
    rw [hcast, hsplit]
    have hnn : 0 ≤ fsum K (fun r =>
        (2 * (((K + r.val : Nat) : Rat)) + 1) * alphaCoeff (K + r.val)) := by
      apply fsum_nonneg; intro r
      have h1 : (0 : Rat) ≤ (2 * (((K + r.val : Nat) : Rat)) + 1) := by
        have := natCast_le_rat (Nat.zero_le (K + r.val)); grind
      exact Rat.mul_nonneg h1 (by have := alphaCoeff_pos (K + r.val); grind)
    grind
  -- Split `fsum (2 * K)` into even and odd indices
  have heven_odd : ∀ M : Nat,
      fsum (2 * M) (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) =
      fsum M (fun q => (8 * (q.val : Rat) + 2) / ((2 ^ q.val : Nat) : Rat)) +
      ((71 : Rat) / 50) * fsum M (fun q => (4 * (q.val : Rat) + 3) / ((2 ^ q.val : Nat) : Rat)) := by
    intro M
    induction M with
    | zero => simp only [fsum]; grind
    | succ M ih =>
      have h2m : 2 * (M + 1) = 2 * M + 2 := by omega
      rw [fsum_cast h2m _ (fun r : Fin (2 * M + 2) => (2 * (r.val : Rat) + 1) * alphaCoeff r.val)
        (fun _ _ _ => rfl)]
      simp only [fsum, Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hα_even : alphaCoeff (2 * M) = (2 : Rat) / ((2 ^ M : Nat) : Rat) := by
        unfold alphaCoeff
        have hm : (2 * M) % 2 = 0 := by omega
        have hd : (2 * M) / 2 = M := by omega
        simp only [hm, ↓reduceIte, hd]
      have hα_odd : alphaCoeff (2 * M + 1) = ((71 : Rat) / 50) / ((2 ^ M : Nat) : Rat) := by
        unfold alphaCoeff
        have hm : ¬ ((2 * M + 1) % 2 = 0) := by omega
        have hd : (2 * M + 1) / 2 = M := by omega
        simp only [hm, ↓reduceIte, hd]
      rw [hα_even, hα_odd]
      have h2M : ((2 * M : Nat) : Rat) = 2 * (M : Rat) := by rw [Rat.natCast_mul]; rfl
      have h2M1 : ((2 * M + 1 : Nat) : Rat) = 2 * (M : Rat) + 1 := by grind
      rw [h2M, h2M1]
      generalize fsum M (fun q => (8 * (q.val : Rat) + 2) / ((2 ^ q.val : Nat) : Rat)) = SE
      generalize fsum M (fun q => (4 * (q.val : Rat) + 3) / ((2 ^ q.val : Nat) : Rat)) = SO
      generalize ((2 ^ M : Nat) : Rat) = D
      grind
  rw [heven_odd K, sum_even_alpha K, sum_odd_alpha K] at hle_2K
  have h1 : 0 ≤ (16 * (K : Rat) + 20) / ((2 ^ K : Nat) : Rat) :=
    rat_div_nonneg (by have := natCast_le_rat (Nat.zero_le K); grind) (pow2_pos_rat K)
  have h2 : 0 ≤ (8 * (K : Rat) + 14) / ((2 ^ K : Nat) : Rat) :=
    rat_div_nonneg (by have := natCast_le_rat (Nat.zero_le K); grind) (pow2_pos_rat K)
  grind

/-- Counting pairs `(p, q) ∈ Fin K × Fin K` grouped by `max p q = r`. -/
theorem fsum_pair_max (K : Nat) (w : Nat → Rat) :
    fsum K (fun p => fsum K (fun q => w (max p.val q.val))) =
    fsum K (fun r => (2 * (r.val : Rat) + 1) * w r.val) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hsplit : ∀ p : Fin (K + 1),
        fsum (K + 1) (fun q => w (max p.val q.val)) =
        fsum K (fun q => w (max p.val q.val)) + w K := by
      intro p
      simp only [fsum, Fin.val_castSucc, Fin.val_last]
      have hmax : max p.val K = K := by have := p.isLt; omega
      rw [hmax]
    rw [fsum_congr (K + 1) _ _ hsplit]
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [fsum_add, ih, fsum_const]
    have hrow : fsum K (fun q => w (max K q.val)) = (K : Rat) * w K := by
      rw [fsum_congr K _ (fun _ => w K) (fun q => by have := q.isLt; congr 1; omega), fsum_const]
    rw [hrow]
    grind

/-! ### Part 2: Martingale differences and `L^2` orthogonality -/

/-- Martingale difference at scale `l : Fin K`: `d_l f = P_l f - P_{l+1} f`. -/
def martDiff (K : Nat) (l : Fin K) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  blockAvg K l.val (by omega) f t - blockAvg K (l.val + 1) (by omega) f t

/-- The coarsest block average `P_K f` is constant and equals `fsum (2^K) f / 2^K`. -/
theorem blockAvg_top_const (K : Nat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K K (Nat.le_refl K) f t = fsum (2 ^ K) f / ((2 ^ K : Nat) : Rat) := by
  unfold blockAvg
  congr 1
  apply fsum_congr
  intro r
  have hdiv : t.val / 2 ^ K = 0 := Nat.div_eq_of_lt t.isLt
  congr 1
  exact Fin.ext (by simp only [hdiv, Nat.zero_mul, Nat.zero_add])

/-- `U_j` fixes `P_K f` because `P_K f` is constant. -/
theorem shiftPast_blockAvg_top (K j : Nat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    shiftPast K j (blockAvg K K (Nat.le_refl K) f) t = blockAvg K K (Nat.le_refl K) f t := by
  unfold shiftPast
  rw [blockAvg_top_const, blockAvg_top_const]

/-- Telescoping: `P_j f - P_K f = ∑_{l : Fin K, j ≤ l} d_l f`. -/
theorem blockAvg_sub_top_eq_sum_martDiff (K j : Nat) (hj : j ≤ K)
    (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    blockAvg K j hj f t - blockAvg K K (Nat.le_refl K) f t =
    fsum K (fun l => if j ≤ l.val then martDiff K l f t else 0) := by
  -- Prove `fsum m (fun l => if j ≤ l then d_l else 0) = P_j - P_m` for all `j ≤ m ≤ K`
  suffices hgen : ∀ (m : Nat) (hm : m ≤ K), j ≤ m →
      fsum m (fun l : Fin m =>
        if j ≤ l.val then martDiff K ⟨l.val, by omega⟩ f t else 0) =
      blockAvg K j hj f t - blockAvg K m hm f t by
    exact (hgen K (Nat.le_refl K) hj).symm
  intro m hm hjm
  induction m with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [fsum]
    grind
  | succ m ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    by_cases hjeq : j = m + 1
    · subst hjeq
      have h0 : fsum m (fun l : Fin m =>
          if m + 1 ≤ l.val then martDiff K ⟨l.val, by omega⟩ f t else 0) = 0 := by
        rw [fsum_congr m _ (fun _ => 0)]
        · exact fsum_zero m
        · intro l; have hnot : ¬ (m + 1 ≤ l.val) := by have := l.isLt; omega
          simp only [hnot, ↓reduceIte]
      have hnot : ¬ (m + 1 ≤ m) := by omega
      rw [h0]; simp only [hnot, ↓reduceIte]; grind
    · have hle : j ≤ m := by omega
      rw [ih (by omega) hle]
      simp only [hle, ↓reduceIte]
      unfold martDiff
      grind

/-- Orthogonality of martingale differences at distinct scales. -/
theorem ip2_martDiff_eq_zero (K : Nat) (l l' : Fin K) (hne : l ≠ l')
    (f g : Fin (2 ^ K) → Rat) :
    ip2 K (martDiff K l f) (martDiff K l' g) = 0 := by
  have hlt : ∀ (a b : Fin K), a.val < b.val →
      ∀ (u v : Fin (2 ^ K) → Rat), ip2 K (martDiff K a u) (martDiff K b v) = 0 := by
    intro a b hab u v
    unfold martDiff
    rw [ip2_sub_left, ip2_sub_right, ip2_sub_right]
    rw [ip2_blockAvg_pair, ip2_blockAvg_pair, ip2_blockAvg_pair, ip2_blockAvg_pair]
    have hm1 : max a.val b.val = b.val := by omega
    have hm2 : max a.val (b.val + 1) = b.val + 1 := by omega
    have hm3 : max (a.val + 1) b.val = b.val := by omega
    have hm4 : max (a.val + 1) (b.val + 1) = b.val + 1 := by omega
    have h1 : ip2 K u (blockAvg K (max a.val b.val) (by omega) v) =
        ip2 K u (blockAvg K b.val (by omega) v) := by
      unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm1]
    have h2 : ip2 K u (blockAvg K (max a.val (b.val + 1)) (by omega) v) =
        ip2 K u (blockAvg K (b.val + 1) (by omega) v) := by
      unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm2]
    have h3 : ip2 K u (blockAvg K (max (a.val + 1) b.val) (by omega) v) =
        ip2 K u (blockAvg K b.val (by omega) v) := by
      unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm3]
    have h4 : ip2 K u (blockAvg K (max (a.val + 1) (b.val + 1)) (by omega) v) =
        ip2 K u (blockAvg K (b.val + 1) (by omega) v) := by
      unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm4]
    rw [h1, h2, h3, h4]
    grind
  by_cases h : l.val < l'.val
  · exact hlt l l' h f g
  · have h' : l'.val < l.val := by
      have hv : l.val ≠ l'.val := fun heq => hne (Fin.ext heq)
      omega
    rw [ip2_comm]
    exact hlt l' l h' g f

/-- Every martingale difference is orthogonal to `P_K g`. -/
theorem ip2_martDiff_top_eq_zero (K : Nat) (l : Fin K) (f g : Fin (2 ^ K) → Rat) :
    ip2 K (martDiff K l f) (blockAvg K K (Nat.le_refl K) g) = 0 := by
  unfold martDiff
  rw [ip2_sub_left, ip2_blockAvg_pair, ip2_blockAvg_pair]
  have hm1 : max l.val K = K := by omega
  have hm2 : max (l.val + 1) K = K := by omega
  have h1 : ip2 K f (blockAvg K (max l.val K) (by omega) g) =
      ip2 K f (blockAvg K K (Nat.le_refl K) g) := by
    unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm1]
  have h2 : ip2 K f (blockAvg K (max (l.val + 1) K) (by omega) g) =
      ip2 K f (blockAvg K K (Nat.le_refl K) g) := by
    unfold ip2; apply fsum_congr; intro t; rw [blockAvg_scale_congr K _ _ hm2]
  rw [h1, h2]; grind

/-- Linearity of `ip2` in a finite sum (left argument). -/
theorem ip2_fsum_left (K m : Nat) (F : Fin m → Fin (2 ^ K) → Rat) (g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => fsum m (fun i => F i t)) g = fsum m (fun i => ip2 K (F i) g) := by
  induction m with
  | zero =>
    simp only [fsum]
    unfold ip2
    rw [fsum_congr (2 ^ K) _ (fun _ => 0) (fun t => by grind), fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ip2_add_left, ih (fun i => F i.castSucc)]

/-- Linearity of `ip2` in a finite sum (right argument). -/
theorem ip2_fsum_right (K m : Nat) (f : Fin (2 ^ K) → Rat) (G : Fin m → Fin (2 ^ K) → Rat) :
    ip2 K f (fun t => fsum m (fun i => G i t)) = fsum m (fun i => ip2 K f (G i)) := by
  rw [ip2_comm, ip2_fsum_left]
  apply fsum_congr
  intro i
  exact ip2_comm K (G i) f

/-- `f = P_K f + ∑_{l : Fin K} d_l f`. -/
theorem eq_top_add_sum_martDiff (K : Nat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    f t = blockAvg K K (Nat.le_refl K) f t + fsum K (fun l => martDiff K l f t) := by
  have h0 := blockAvg_sub_top_eq_sum_martDiff K 0 (Nat.zero_le K) f t
  rw [blockAvg_zero] at h0
  have hsum : fsum K (fun l => if 0 ≤ l.val then martDiff K l f t else 0) =
      fsum K (fun l => martDiff K l f t) := by
    apply fsum_congr; intro l; simp
  rw [hsum] at h0
  grind

/-- Pythagoras for martingale differences: `∑_l ‖d_l f‖_2^2 ≤ ‖f‖_2^2`. -/
theorem sum_norm2Sq_martDiff_le (K : Nat) (f : Fin (2 ^ K) → Rat) :
    fsum K (fun l => norm2Sq K (martDiff K l f)) ≤ norm2Sq K f := by
  have hdecomp : norm2Sq K f =
      norm2Sq K (blockAvg K K (Nat.le_refl K) f) + fsum K (fun l => norm2Sq K (martDiff K l f)) := by
    let pK := blockAvg K K (Nat.le_refl K) f
    let D := fun t => fsum K (fun l => martDiff K l f t)
    have hf : f = fun t => pK t + D t := funext (eq_top_add_sum_martDiff K f)
    have h1 : norm2Sq K f = ip2 K (fun t => pK t + D t) (fun t => pK t + D t) := by
      unfold norm2Sq; exact congrArg (fun h => ip2 K h h) hf
    rw [h1, ip2_add_left, ip2_add_right, ip2_add_right]
    have hcross : ip2 K D pK = 0 := by
      dsimp only [D, pK]
      rw [ip2_fsum_left]
      rw [fsum_congr K _ (fun _ => 0) (fun l => ip2_martDiff_top_eq_zero K l f f), fsum_zero]
    have hcross' : ip2 K pK D = 0 := by rw [ip2_comm, hcross]
    have hD : ip2 K D D = fsum K (fun l => norm2Sq K (martDiff K l f)) := by
      dsimp only [D]
      rw [ip2_fsum_left]
      apply fsum_congr
      intro l
      rw [ip2_fsum_right]
      refine Eq.trans ?_ (fsum_single K l (norm2Sq K (martDiff K l f)))
      apply fsum_congr
      intro l'
      by_cases h : l' = l
      · subst h; simp only [↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]
        exact ip2_martDiff_eq_zero K l l' (fun heq => h heq.symm) f f
    rw [hcross, hcross', hD]
    unfold norm2Sq
    grind
  have htop := norm2Sq_nonneg K (blockAvg K K (Nat.le_refl K) f)
  grind

/-! ### Part 3: Single-scale shift estimates for `U_j` and `U_j^T` (zero `sqrt`) -/

/-- A function `g` is constant on aligned `2^l`-blocks. -/
def isBlockConst (K l : Nat) (g : Fin (2 ^ K) → Rat) : Prop :=
  ∀ t t' : Fin (2 ^ K), t.val / 2 ^ l = t'.val / 2 ^ l → g t = g t'

theorem blockAvg_isBlockConst (K j l : Nat) (hj : j ≤ K) (hlj : l ≤ j)
    (f : Fin (2 ^ K) → Rat) :
    isBlockConst K l (blockAvg K j hj f) := by
  intro t t' hdiv
  have hdiv_j : t.val / 2 ^ j = t'.val / 2 ^ j := by
    have h1 : t.val / 2 ^ j = (t.val / 2 ^ l) / 2 ^ (j - l) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hlj]
    have h2 : t'.val / 2 ^ j = (t'.val / 2 ^ l) / 2 ^ (j - l) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hlj]
    rw [h1, h2, hdiv]
  unfold blockAvg
  congr 1
  apply fsum_congr
  intro r
  congr 1
  exact Fin.ext (by simp only [hdiv_j])

theorem martDiff_isBlockConst (K : Nat) (l : Fin K) (f : Fin (2 ^ K) → Rat) :
    isBlockConst K l.val (martDiff K l f) := by
  intro t t' hdiv
  unfold martDiff
  have h1 := blockAvg_isBlockConst K l.val l.val (by omega) (Nat.le_refl _) f t t' hdiv
  have h2 := blockAvg_isBlockConst K (l.val + 1) l.val (by omega) (by omega) f t t' hdiv
  rw [h1, h2]

theorem isBlockConst_of_le {K j l : Nat} (hjl : j ≤ l) {g : Fin (2 ^ K) → Rat}
    (hg : isBlockConst K l g) : isBlockConst K j g := by
  intro t t' hdiv
  apply hg
  have h1 : t.val / 2 ^ l = (t.val / 2 ^ j) / 2 ^ (l - j) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hjl]
  have h2 : t'.val / 2 ^ l = (t'.val / 2 ^ j) / 2 ^ (l - j) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le hjl]
  rw [h1, h2, hdiv]

theorem isBlockConst_shiftPast {K j : Nat} (hj : j ≤ K) {g : Fin (2 ^ K) → Rat}
    (hg : isBlockConst K j g) : isBlockConst K j (shiftPast K j g) := by
  intro t t' hdiv
  unfold shiftPast
  apply hg
  -- Both `(t + 2^K - 2^j) % 2^K / 2^j` and `(t' + 2^K - 2^j) % 2^K / 2^j` depend only on `t / 2^j`
  have hdiv_shift : ∀ s : Fin (2 ^ K),
      (shiftPastIdx K j s).val / 2 ^ j =
      (s.val / 2 ^ j + 2 ^ (K - j) - 1) % 2 ^ (K - j) := by
    intro s
    unfold shiftPastIdx
    simp only []
    have hsplit := pow2_split hj
    have h2j_le : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hj
    have hb : 0 < 2 ^ j := pow2_pos j
    have hq_lt : s.val / 2 ^ j < 2 ^ (K - j) := by
      rw [Nat.div_lt_iff_lt_mul hb]; have := s.isLt; omega
    have hr_lt : s.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ hb
    have hs_eq : s.val = (s.val / 2 ^ j) * 2 ^ j + s.val % 2 ^ j := by
      have := Nat.div_add_mod s.val (2 ^ j); rw [Nat.mul_comm]; omega
    by_cases hq0 : s.val / 2 ^ j = 0
    · rw [hq0, Nat.zero_mul, Nat.zero_add] at hs_eq
      have hs_lt : s.val < 2 ^ j := by omega
      have hsub_lt : s.val + 2 ^ K - 2 ^ j < 2 ^ K := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hpos : 1 ≤ 2 ^ (K - j) := pow2_pos (K - j)
      have h2K : 2 ^ K - 2 ^ j = (2 ^ (K - j) - 1) * 2 ^ j := by
        rw [Nat.sub_mul, Nat.one_mul, ← hsplit]
      have heq : s.val + 2 ^ K - 2 ^ j = (2 ^ (K - j) - 1) * 2 ^ j + s.val := by omega
      rw [heq, mul_add_div_eq _ (2 ^ j) s.val hs_lt, hq0, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]
    · have hq1 : 1 ≤ s.val / 2 ^ j := Nat.pos_of_ne_zero hq0
      have hmul_ge : 2 ^ j ≤ (s.val / 2 ^ j) * 2 ^ j := by
        have := Nat.mul_le_mul_right (2 ^ j) hq1; simpa using this
      have hs_ge : 2 ^ j ≤ s.val := by omega
      have heq1 : s.val + 2 ^ K - 2 ^ j = (s.val - 2 ^ j) + 2 ^ K := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := s.isLt; omega)]
      have heq2 : s.val - 2 ^ j = (s.val / 2 ^ j - 1) * 2 ^ j + s.val % 2 ^ j := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      rw [heq2, mul_add_div_eq _ (2 ^ j) (s.val % 2 ^ j) hr_lt]
      have hmod : (s.val / 2 ^ j + 2 ^ (K - j) - 1) % 2 ^ (K - j) = s.val / 2 ^ j - 1 := by
        have heq3 : s.val / 2 ^ j + 2 ^ (K - j) - 1 = (s.val / 2 ^ j - 1) + 2 ^ (K - j) := by omega
        rw [heq3, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hdiv_shift t, hdiv_shift t', hdiv]

theorem blockAvg_of_isBlockConst (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat)
    (hg : isBlockConst K j g) (t : Fin (2 ^ K)) :
    blockAvg K j hj g t = g t := by
  unfold blockAvg
  have hconst : fsum (2 ^ j) (fun r =>
      g ⟨(t.val / 2 ^ j) * 2 ^ j + r.val, block_idx_lt hj t.val t.isLt r.val r.isLt⟩) =
      fsum (2 ^ j) (fun _ => g t) := by
    apply fsum_congr
    intro r
    apply hg
    exact mul_add_div_eq (t.val / 2 ^ j) (2 ^ j) r.val r.isLt
  rw [hconst, fsum_const]
  exact mul_div_cancel_left_rat (pow2_ne_zero_rat j) (g t)

/-- For `k < j ≤ l`, `(I - U_j) d_l f` is orthogonal to `d_k g` (and to `P_K g`). -/
theorem ip2_shiftDiff_martDiff_eq_zero (K : Nat) (j l k : Fin K)
    (hjl : j.val ≤ l.val) (hkj : k.val < j.val)
    (f g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
          (martDiff K k g) = 0 := by
  have hconst : isBlockConst K j.val (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) := by
    have hl := isBlockConst_of_le hjl (martDiff_isBlockConst K l f)
    have hsh := isBlockConst_shiftPast (by omega : j.val ≤ K) hl
    intro t t' hdiv
    dsimp only []
    rw [hl t t' hdiv, hsh t t' hdiv]
  have hfix : (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) =
      blockAvg K j.val (by omega) (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) :=
    funext (fun t => (blockAvg_of_isBlockConst K j.val (by omega) _ hconst t).symm)
  have h1 : ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g) =
      ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
            (blockAvg K j.val (by omega) (martDiff K k g)) := by
    calc ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
        = ip2 K (blockAvg K j.val (by omega) (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t))
                (martDiff K k g) := congrArg (fun h => ip2 K h (martDiff K k g)) hfix
      _ = ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
                (blockAvg K j.val (by omega) (martDiff K k g)) := ip2_blockAvg_self_adjoint _ _ _ _ _
  rw [h1]
  have hzero : blockAvg K j.val (by omega) (martDiff K k g) = fun _ => 0 := by
    funext t
    unfold martDiff
    rw [blockAvg_sub, blockAvg_absorb_left K k.val j.val (by omega) (by omega),
        blockAvg_absorb_left K (k.val + 1) j.val (by omega) (by omega)]
    grind
  rw [hzero]
  unfold ip2
  rw [fsum_congr (2 ^ K) _ (fun _ => 0) (fun t => by grind), fsum_zero]

/-- `(I - U_j) h` is orthogonal to `P_K g` (mean-zero property). -/
theorem ip2_shiftDiff_top_eq_zero (K j : Nat) (hj : j ≤ K) (h g : Fin (2 ^ K) → Rat) :
    ip2 K (fun t => h t - shiftPast K j h t) (blockAvg K K (Nat.le_refl K) g) = 0 := by
  let c := fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat)
  have hconst : ip2 K (fun t => h t - shiftPast K j h t) (blockAvg K K (Nat.le_refl K) g) =
      fsum (2 ^ K) (fun t => h t - shiftPast K j h t) * c := by
    unfold ip2
    rw [← fsum_mul_right]
    apply fsum_congr; intro t; rw [blockAvg_top_const]
  rw [hconst, fsum_sub, fsum_shiftPast K j hj h]
  grind

/-- Helper: `norm2Sq K g = 2^l * ∑_q v(q)^2` when `g` is constant on `2^l`-blocks. -/
theorem norm2Sq_of_isBlockConst (K l : Nat) (hl : l ≤ K) (g : Fin (2 ^ K) → Rat)
    (hg : isBlockConst K l g) :
    norm2Sq K g = ((2 ^ l : Nat) : Rat) *
      fsum (2 ^ (K - l)) (fun q =>
        let vq := g ⟨q.val * 2 ^ l, block_qr_lt hl q.val q.isLt 0 (pow2_pos l)⟩
        vq * vq) := by
  unfold norm2Sq ip2
  rw [fsum_pow2_split K l hl, ← fsum_mul_left]
  apply fsum_congr
  intro q
  have hconst : fsum (2 ^ l) (fun r =>
      g ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val r.isLt⟩ *
      g ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val r.isLt⟩) =
      fsum (2 ^ l) (fun _ =>
        let vq := g ⟨q.val * 2 ^ l, block_qr_lt hl q.val q.isLt 0 (pow2_pos l)⟩
        vq * vq) := by
    apply fsum_congr
    intro r
    have heq : g ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val r.isLt⟩ =
        g ⟨q.val * 2 ^ l, block_qr_lt hl q.val q.isLt 0 (pow2_pos l)⟩ := by
      apply hg
      rw [mul_add_div_eq q.val (2 ^ l) r.val r.isLt]
      have h0 := mul_add_div_eq q.val (2 ^ l) 0 (pow2_pos l)
      simpa using h0.symm
    rw [heq]
  rw [hconst, fsum_const]

/-- **Squared single-scale shift estimate for `U_j` (zero `sqrt`)**:
    For `j ≤ l ≤ K` and `g` constant on `2^l`-blocks,
    `2^(l - j) * ‖g - U_j g‖_2^2 ≤ 4 * ‖g‖_2^2`. -/
theorem norm2Sq_sub_shiftPast_le (K j l : Nat) (hjl : j ≤ l) (hl : l ≤ K)
    (g : Fin (2 ^ K) → Rat) (hg : isBlockConst K l g) :
    ((2 ^ (l - j) : Nat) : Rat) * norm2Sq K (fun t => g t - shiftPast K j g t) ≤
    4 * norm2Sq K g := by
  let v : Fin (2 ^ (K - l)) → Rat := fun q =>
    g ⟨q.val * 2 ^ l, block_qr_lt hl q.val q.isLt 0 (pow2_pos l)⟩
  have hnorm : norm2Sq K g = ((2 ^ l : Nat) : Rat) * fsum (2 ^ (K - l)) (fun q => v q * v q) :=
    norm2Sq_of_isBlockConst K l hl g hg
  have hpow_jl : 2 ^ j ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hjl
  have hsplit_l : 2 ^ l = 2 ^ j + (2 ^ l - 2 ^ j) := by omega
  have hdiff_le : norm2Sq K (fun t => g t - shiftPast K j g t) ≤
      ((2 ^ j : Nat) : Rat) * (4 * fsum (2 ^ (K - l)) (fun q => v q * v q)) := by
    unfold norm2Sq ip2
    rw [fsum_pow2_split K l hl]
    have hq_le : ∀ q : Fin (2 ^ (K - l)),
        fsum (2 ^ l) (fun r =>
          let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val r.isLt⟩
          (g t - shiftPast K j g t) * (g t - shiftPast K j g t)) ≤
        ((2 ^ j : Nat) : Rat) *
          (2 * (v q * v q + v (shiftPastIdx (K - l) 0 q) * v (shiftPastIdx (K - l) 0 q))) := by
      intro q
      rw [fsum_cast hsplit_l _ (fun r : Fin (2 ^ j + (2 ^ l - 2 ^ j)) =>
        let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val (by omega)⟩
        (g t - shiftPast K j g t) * (g t - shiftPast K j g t)) (fun _ _ _ => rfl)]
      rw [fsum_add_split (2 ^ j) (2 ^ l - 2 ^ j)]
      -- Part 2 (`r ≥ 2^j`): stays inside the same `2^l`-block, so difference = 0
      have htail_zero : fsum (2 ^ l - 2 ^ j) (fun r =>
          let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + (2 ^ j + r.val), block_qr_lt hl q.val q.isLt (2 ^ j + r.val) (by omega)⟩
          (g t - shiftPast K j g t) * (g t - shiftPast K j g t)) = 0 := by
        rw [fsum_congr (2 ^ l - 2 ^ j) _ (fun _ => 0)]
        · exact fsum_zero _
        · intro r
          have hrlt : r.val < 2 ^ l - 2 ^ j := r.isLt
          have hr_l : r.val < 2 ^ l := Nat.lt_of_lt_of_le hrlt (Nat.sub_le _ _)
          have hr_jl : 2 ^ j + r.val < 2 ^ l :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hrlt (2 ^ j)) (Nat.le_of_eq hsplit_l.symm)
          let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + (2 ^ j + r.val), block_qr_lt hl q.val q.isLt (2 ^ j + r.val) hr_jl⟩
          have hsame : g t = shiftPast K j g t := by
            unfold shiftPast
            apply hg
            unfold shiftPastIdx
            simp only [t]
            have heq1 : q.val * 2 ^ l + (2 ^ j + r.val) + 2 ^ K - 2 ^ j =
                (q.val * 2 ^ l + r.val) + 2 ^ K := by
              have hcomm : q.val * 2 ^ l + (2 ^ j + r.val) + 2 ^ K =
                  ((q.val * 2 ^ l + r.val) + 2 ^ K) + 2 ^ j := by
                rw [Nat.add_comm (2 ^ j) r.val, ← Nat.add_assoc, Nat.add_assoc (q.val * 2 ^ l + r.val) (2 ^ j) (2 ^ K),
                    Nat.add_comm (2 ^ j) (2 ^ K), ← Nat.add_assoc]
              rw [hcomm, Nat.add_sub_cancel]
            have hlt_K : q.val * 2 ^ l + r.val < 2 ^ K :=
              block_qr_lt hl q.val q.isLt r.val hr_l
            rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_K]
            rw [mul_add_div_eq q.val (2 ^ l) (2 ^ j + r.val) hr_jl,
                mul_add_div_eq q.val (2 ^ l) r.val hr_l]
          dsimp only [t]; rw [hsame]; grind
      -- Part 1 (`r < 2^j`): crosses into block `shiftPastIdx (K - l) 0 q`
      have hhead_le : fsum (2 ^ j) (fun r =>
          let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val (by omega)⟩
          (g t - shiftPast K j g t) * (g t - shiftPast K j g t)) ≤
          ((2 ^ j : Nat) : Rat) *
            (2 * (v q * v q + v (shiftPastIdx (K - l) 0 q) * v (shiftPastIdx (K - l) 0 q))) := by
        rw [← fsum_const]
        apply fsum_le
        intro r
        have hrlt : r.val < 2 ^ j := r.isLt
        let t : Fin (2 ^ K) := ⟨q.val * 2 ^ l + r.val, block_qr_lt hl q.val q.isLt r.val (by omega)⟩
        have hgt : g t = v q := by
          apply hg
          dsimp only [t]
          rw [mul_add_div_eq q.val (2 ^ l) r.val (by omega)]
          have h0 := mul_add_div_eq q.val (2 ^ l) 0 (pow2_pos l)
          simpa using h0.symm
        have hsh : shiftPast K j g t = v (shiftPastIdx (K - l) 0 q) := by
          unfold shiftPast
          apply hg
          unfold shiftPastIdx
          simp only [t, Nat.pow_zero]
          have hsplit := pow2_split hl
          have h2j_K : 2 ^ j ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (Nat.le_trans hjl hl)
          have h0 := mul_add_div_eq ((q.val + 2 ^ (K - l) - 1) % 2 ^ (K - l)) (2 ^ l) 0 (pow2_pos l)
          rw [Nat.add_zero] at h0
          rw [h0]
          by_cases hq0 : q.val = 0
          · rw [hq0, Nat.zero_mul, Nat.zero_add]
            have hlt1 : r.val + 2 ^ K - 2 ^ j < 2 ^ K := by omega
            rw [Nat.mod_eq_of_lt hlt1]
            have hpos : 1 ≤ 2 ^ (K - l) := pow2_pos (K - l)
            have h2K : 2 ^ K - 2 ^ l = (2 ^ (K - l) - 1) * 2 ^ l := by
              rw [Nat.sub_mul, Nat.one_mul, ← hsplit]
            have hrem_lt : 2 ^ l - 2 ^ j + r.val < 2 ^ l := by omega
            have heq : r.val + 2 ^ K - 2 ^ j = (2 ^ (K - l) - 1) * 2 ^ l + (2 ^ l - 2 ^ j + r.val) := by
              have hpos_l : 2 ^ l ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hl
              omega
            rw [heq, mul_add_div_eq _ (2 ^ l) _ hrem_lt]
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          · have hq1 : 1 ≤ q.val := by omega
            have hmul_ge : 2 ^ l ≤ q.val * 2 ^ l := by
              have := Nat.mul_le_mul_right (2 ^ l) hq1; simpa using this
            have hge : 2 ^ j ≤ q.val * 2 ^ l + r.val := by omega
            have heq1 : q.val * 2 ^ l + r.val + 2 ^ K - 2 ^ j =
                (q.val * 2 ^ l + r.val - 2 ^ j) + 2 ^ K := by omega
            have hlt1 : q.val * 2 ^ l + r.val - 2 ^ j < 2 ^ K := by
              have := block_qr_lt hl q.val q.isLt r.val (by omega); omega
            rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
            have hrem_lt : 2 ^ l - 2 ^ j + r.val < 2 ^ l := by omega
            have heq2 : q.val * 2 ^ l + r.val - 2 ^ j =
                (q.val - 1) * 2 ^ l + (2 ^ l - 2 ^ j + r.val) := by
              rw [Nat.sub_mul, Nat.one_mul]; omega
            rw [heq2, mul_add_div_eq _ (2 ^ l) _ hrem_lt]
            have heq3 : q.val + 2 ^ (K - l) - 1 = (q.val - 1) + 2 ^ (K - l) := by omega
            rw [heq3, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := q.isLt; omega)]
        dsimp only [t]
        rw [hgt, hsh]
        exact sub_sq_le_two_sum_sq (v q) (v (shiftPastIdx (K - l) 0 q))
      rw [htail_zero]; grind
    have hsum_q := fsum_le (2 ^ (K - l)) _ _ hq_le
    rw [fsum_mul_left, fsum_mul_left, fsum_add] at hsum_q
    have hreidx : fsum (2 ^ (K - l)) (fun q =>
        v (shiftPastIdx (K - l) 0 q) * v (shiftPastIdx (K - l) 0 q)) =
        fsum (2 ^ (K - l)) (fun q => v q * v q) :=
      fsum_reindex (2 ^ (K - l)) (shiftPastIdx (K - l) 0) (shiftFutureIdx (K - l) 0)
        (shiftFuture_shiftPastIdx (K - l) 0 (Nat.zero_le _))
        (shiftPast_shiftFutureIdx (K - l) 0 (Nat.zero_le _))
        (fun q => v q * v q)
    rw [hreidx] at hsum_q
    grind
  rw [hnorm]
  have hmul := Rat.mul_nonneg (show (0 : Rat) ≤ ((2 ^ (l - j) : Nat) : Rat) by
    have := pow2_pos_rat (l - j); grind)
    (show 0 ≤ ((2 ^ j : Nat) : Rat) * (4 * fsum (2 ^ (K - l)) (fun q => v q * v q)) -
      norm2Sq K (fun t => g t - shiftPast K j g t) by grind)
  have hpow_eq : ((2 ^ (l - j) : Nat) : Rat) * ((2 ^ j : Nat) : Rat) = ((2 ^ l : Nat) : Rat) := by
    rw [← pow2_mul_pow2_rat, Nat.sub_add_cancel hjl]
  generalize norm2Sq K (fun t => g t - shiftPast K j g t) = N1 at hdiff_le hmul ⊢
  generalize fsum (2 ^ (K - l)) (fun q => v q * v q) = S at hdiff_le hmul ⊢
  generalize ((2 ^ (l - j) : Nat) : Rat) = A at hmul hpow_eq ⊢
  generalize ((2 ^ j : Nat) : Rat) = B at hdiff_le hmul hpow_eq ⊢
  generalize ((2 ^ l : Nat) : Rat) = C at hpow_eq ⊢
  rw [← hpow_eq]
  grind

/-- **Squared single-scale shift estimate for the adjoint `U_j^T` (zero `sqrt`)**:
    `2^(l - j) * ‖g - U_j^T g‖_2^2 ≤ 4 * ‖g‖_2^2`. -/
theorem norm2Sq_sub_shiftFuture_le (K j l : Nat) (hjl : j ≤ l) (hl : l ≤ K)
    (g : Fin (2 ^ K) → Rat) (hg : isBlockConst K l g) :
    ((2 ^ (l - j) : Nat) : Rat) * norm2Sq K (fun t => g t - shiftFuture K j g t) ≤
    4 * norm2Sq K g := by
  -- Reduce directly to `norm2Sq_sub_shiftPast_le` by unitary invariance of `U_j`!
  -- `‖g - U_j^T g‖_2^2 = ‖U_j (g - U_j^T g)‖_2^2 = ‖U_j g - g‖_2^2 = ‖g - U_j g‖_2^2`!!
  have heq : norm2Sq K (fun t => g t - shiftFuture K j g t) =
      norm2Sq K (fun t => g t - shiftPast K j g t) := by
    have hj : j ≤ K := Nat.le_trans hjl hl
    rw [← norm2Sq_shiftPast K j hj (fun t => g t - shiftFuture K j g t)]
    unfold norm2Sq ip2 shiftPast shiftFuture
    apply fsum_congr
    intro t
    dsimp only []
    rw [shiftFuture_shiftPastIdx K j hj t]
    grind
  rw [heq]
  exact norm2Sq_sub_shiftPast_le K j l hjl hl g hg

/-! ### Part 4: `L^2` contraction of `V = (1/40) ∑_{j<K} c_j (I - U_j) P_j` -/

/-- Unnormalized cyclic dyadic shift operator `S = ∑_{j<K} c_j (I - U_j) P_j`. -/
def cyclicOp (K : Nat) (c : Fin K → Rat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  fsum K (fun j => c j * (blockAvg K j.val (by omega) f t -
    shiftPast K j.val (blockAvg K j.val (by omega) f) t))

/-- Normalized dyadic shift operator `V = S / 40`. -/
def normOp (K : Nat) (c : Fin K → Rat) (f : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) : Rat :=
  cyclicOp K c f t / 40

theorem cyclicOp_add (K : Nat) (c : Fin K → Rat) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    cyclicOp K c (fun s => f s + g s) t = cyclicOp K c f t + cyclicOp K c g t := by
  unfold cyclicOp shiftPast
  rw [← fsum_add]
  apply fsum_congr; intro j
  rw [blockAvg_add, blockAvg_add]; grind

theorem normOp_add (K : Nat) (c : Fin K → Rat) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    normOp K c (fun s => f s + g s) t = normOp K c f t + normOp K c g t := by
  unfold normOp; rw [cyclicOp_add]; grind

theorem cyclicOp_sub (K : Nat) (c : Fin K → Rat) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    cyclicOp K c (fun s => f s - g s) t = cyclicOp K c f t - cyclicOp K c g t := by
  unfold cyclicOp shiftPast
  rw [← fsum_sub]
  apply fsum_congr; intro j
  rw [blockAvg_sub, blockAvg_sub]; grind

theorem normOp_sub (K : Nat) (c : Fin K → Rat) (f g : Fin (2 ^ K) → Rat) (t : Fin (2 ^ K)) :
    normOp K c (fun s => f s - g s) t = normOp K c f t - normOp K c g t := by
  unfold normOp; rw [cyclicOp_sub]; grind

/-- 1D shift-index reindexing identity on `Fin K`:
    `∑_{l : Fin K} (if j ≤ l then G l else 0) = ∑_{p : Fin K} (if j + p < K then G (j + p) else 0)`. -/
theorem fsum_shift_ge_eq (K j : Nat) (hj : j ≤ K) (G : Fin K → Rat) :
    fsum K (fun l => if j ≤ l.val then G l else 0) =
    fsum K (fun p => if h : j + p.val < K then G ⟨j + p.val, h⟩ else 0) := by
  have hL : fsum K (fun l => if j ≤ l.val then G l else 0) =
      fsum (K - j) (fun p => G ⟨j + p.val, by have := p.isLt; omega⟩) := by
    have hcast : K = j + (K - j) := by omega
    rw [fsum_cast hcast _ (fun l : Fin (j + (K - j)) =>
      if j ≤ l.val then G ⟨l.val, by omega⟩ else 0) (fun _ _ _ => rfl)]
    rw [fsum_add_split j (K - j)]
    have hfirst : fsum j (fun i : Fin j =>
        if j ≤ i.val then G ⟨i.val, by omega⟩ else 0) = 0 := by
      rw [fsum_congr j _ (fun _ => 0)]
      · exact fsum_zero j
      · intro i; have hnot : ¬ (j ≤ i.val) := by have := i.isLt; omega
        simp only [hnot, ↓reduceIte]
    rw [hfirst]
    have hsec : fsum (K - j) (fun r : Fin (K - j) =>
        if j ≤ j + r.val then G ⟨j + r.val, by omega⟩ else 0) =
        fsum (K - j) (fun p => G ⟨j + p.val, by have := p.isLt; omega⟩) := by
      apply fsum_congr; intro r; simp
    rw [hsec]; grind
  have hR : fsum K (fun p => if h : j + p.val < K then G ⟨j + p.val, h⟩ else 0) =
      fsum (K - j) (fun p => G ⟨j + p.val, by have := p.isLt; omega⟩) := by
    have hcast : K = (K - j) + j := by omega
    rw [fsum_cast hcast _ (fun p : Fin ((K - j) + j) =>
      if h : j + p.val < K then G ⟨j + p.val, h⟩ else 0) (fun _ _ _ => rfl)]
    rw [fsum_add_split (K - j) j]
    have hsec : fsum j (fun r : Fin j =>
        if h : j + ((K - j) + r.val) < K then G ⟨j + ((K - j) + r.val), h⟩ else 0) = 0 := by
      rw [fsum_congr j _ (fun _ => 0)]
      · exact fsum_zero j
      · intro r; have hnot : ¬ (j + ((K - j) + r.val) < K) := by omega
        simp only [hnot, ↓reduceDIte]
    rw [hsec]
    have hfirst : fsum (K - j) (fun r : Fin (K - j) =>
        if h : j + r.val < K then G ⟨j + r.val, h⟩ else 0) =
        fsum (K - j) (fun p => G ⟨j + p.val, by have := p.isLt; omega⟩) := by
      apply fsum_congr; intro r
      have hlt : j + r.val < K := by have := r.isLt; omega
      simp only [hlt, ↓reduceDIte]
    rw [hfirst]; grind
  rw [hL, hR]

/-- Single triple `(j, l, k)` squared pairing bound:
    `⟨(I - U_j) d_l f, d_k g⟩^2 ≤ α_{max(l-j, k-j)}^2 * ‖d_l f‖_2^2 * ‖d_k g‖_2^2`. -/
theorem ip2_shiftDiff_martDiff_sq_le (K : Nat) (j l k : Fin K)
    (hjl : j.val ≤ l.val) (hjk : j.val ≤ k.val)
    (f g : Fin (2 ^ K) → Rat) :
    let X := ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
    let r := max (l.val - j.val) (k.val - j.val)
    X * X ≤ alphaCoeff r * alphaCoeff r * norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) := by
  intro X r
  have hα := four_div_pow2_le_alpha_sq r
  have hA := norm2Sq_nonneg K (martDiff K l f)
  have hB := norm2Sq_nonneg K (martDiff K k g)
  have hAB : 0 ≤ norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) := Rat.mul_nonneg hA hB
  suffices h4 : X * X ≤ ((4 : Rat) / ((2 ^ r : Nat) : Rat)) *
      norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) by
    have hdiff := Rat.mul_nonneg (show 0 ≤ alphaCoeff r * alphaCoeff r - (4 : Rat) / ((2 ^ r : Nat) : Rat) by grind) hAB
    grind
  have hrpos := pow2_pos_rat r
  have hrne := pow2_ne_zero_rat r
  by_cases hcase : k.val - j.val ≤ l.val - j.val
  · have hr : r = l.val - j.val := Nat.max_eq_left hcase
    have hcs := ip2_cauchy_schwarz K
      (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
    have hsh := norm2Sq_sub_shiftPast_le K j.val l.val hjl (by omega)
      (martDiff K l f) (martDiff_isBlockConst K l f)
    rw [← hr] at hsh
    let N := norm2Sq K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
    have hcs' : X * X ≤ N * norm2Sq K (martDiff K k g) := hcs
    have hsh' : ((2 ^ r : Nat) : Rat) * N ≤ 4 * norm2Sq K (martDiff K l f) := hsh
    have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ ((2 ^ r : Nat) : Rat) by grind)
      (show 0 ≤ N * norm2Sq K (martDiff K k g) - X * X by grind)
    have h2 := Rat.mul_nonneg
      (show 0 ≤ 4 * norm2Sq K (martDiff K l f) - ((2 ^ r : Nat) : Rat) * N by grind) hB
    have hmul : ((2 ^ r : Nat) : Rat) * (X * X) ≤
        4 * norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) := by
      generalize ((2 ^ r : Nat) : Rat) = D at h1 h2 ⊢
      generalize norm2Sq K (martDiff K l f) = A at h2 ⊢
      generalize norm2Sq K (martDiff K k g) = B at h1 h2 ⊢
      generalize X = x at h1 ⊢
      generalize N = n at h1 h2
      grind
    have hdiv := rat_div_nonneg (show 0 ≤ 4 * norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) -
      ((2 ^ r : Nat) : Rat) * (X * X) by grind) hrpos
    change X * X ≤ ((4 : Rat) / ((2 ^ r : Nat) : Rat)) *
      norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g)
    generalize ((2 ^ r : Nat) : Rat) = D at hrpos hrne hdiv ⊢
    generalize norm2Sq K (martDiff K l f) = A at hdiv ⊢
    generalize norm2Sq K (martDiff K k g) = B at hdiv ⊢
    generalize X = x at hdiv ⊢
    clear hA hB hα hcase hr hcs hsh hcs' hsh' h1 h2 hmul
    have heq : (4 * A * B - D * (x * x)) / D = (4 / D) * A * B - x * x := by grind
    grind
  · have hr : r = k.val - j.val := Nat.max_eq_right (by omega)
    have hX_adj : X = ip2 K (martDiff K l f)
        (fun t => martDiff K k g t - shiftFuture K j.val (martDiff K k g) t) := by
      dsimp only [X]
      rw [ip2_sub_left, ip2_sub_right, ip2_shiftPast_adjoint K j.val (by omega)]
    have hcs := ip2_cauchy_schwarz K (martDiff K l f)
      (fun t => martDiff K k g t - shiftFuture K j.val (martDiff K k g) t)
    rw [← hX_adj] at hcs
    have hsh := norm2Sq_sub_shiftFuture_le K j.val k.val hjk (by omega)
      (martDiff K k g) (martDiff_isBlockConst K k g)
    rw [← hr] at hsh
    let N := norm2Sq K (fun t => martDiff K k g t - shiftFuture K j.val (martDiff K k g) t)
    have hcs' : X * X ≤ norm2Sq K (martDiff K l f) * N := hcs
    have hsh' : ((2 ^ r : Nat) : Rat) * N ≤ 4 * norm2Sq K (martDiff K k g) := hsh
    have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ ((2 ^ r : Nat) : Rat) by grind)
      (show 0 ≤ norm2Sq K (martDiff K l f) * N - X * X by grind)
    have h2 := Rat.mul_nonneg hA
      (show 0 ≤ 4 * norm2Sq K (martDiff K k g) - ((2 ^ r : Nat) : Rat) * N by grind)
    have hmul : ((2 ^ r : Nat) : Rat) * (X * X) ≤
        4 * norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) := by
      generalize ((2 ^ r : Nat) : Rat) = D at h1 h2 ⊢
      generalize norm2Sq K (martDiff K l f) = A at h1 h2 ⊢
      generalize norm2Sq K (martDiff K k g) = B at h2 ⊢
      generalize X = x at h1 ⊢
      generalize N = n at h1 h2
      grind
    have hdiv := rat_div_nonneg (show 0 ≤ 4 * norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g) -
      ((2 ^ r : Nat) : Rat) * (X * X) by grind) hrpos
    change X * X ≤ ((4 : Rat) / ((2 ^ r : Nat) : Rat)) *
      norm2Sq K (martDiff K l f) * norm2Sq K (martDiff K k g)
    generalize ((2 ^ r : Nat) : Rat) = D at hrpos hrne hdiv ⊢
    generalize norm2Sq K (martDiff K l f) = A at hdiv ⊢
    generalize norm2Sq K (martDiff K k g) = B at hdiv ⊢
    generalize X = x at hdiv ⊢
    clear hA hB hα hcase hr hX_adj hcs hsh hcs' hsh' h1 h2 hmul
    have heq : (4 * A * B - D * (x * x)) / D = (4 / D) * A * B - x * x := by grind
    grind

/-- Bilinear `L^2` bound for `S` with parameter `lam > 0`:
    `|⟨S f, g⟩| ≤ 20 * (lam * ‖f‖_2^2 + ‖g‖_2^2 / lam)`. -/
theorem ip2_cyclicOp_le (K : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (f g : Fin (2 ^ K) → Rat) (lam : Rat) (hlam : 0 < lam) :
    rabs (ip2 K (cyclicOp K c f) g) ≤ 20 * (lam * norm2Sq K f + norm2Sq K g / lam) := by
  -- Step 1: Expand `⟨S f, g⟩` into triple sum over `j ≤ l` and `j ≤ k`
  have hexpand : ip2 K (cyclicOp K c f) g =
      fsum K (fun j => fsum K (fun l => fsum K (fun k =>
        if j.val ≤ l.val ∧ j.val ≤ k.val then
          c j * ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
        else 0))) := by
    unfold cyclicOp
    rw [ip2_fsum_left]
    apply fsum_congr
    intro j
    rw [ip2_mul_left]
    -- Rewrite `(I - U_j) P_j f = ∑_{l ≥ j} (I - U_j) d_l f`
    have hP : (fun t => blockAvg K j.val (by omega) f t -
        shiftPast K j.val (blockAvg K j.val (by omega) f) t) =
        fun t => fsum K (fun l =>
          if j.val ≤ l.val then martDiff K l f t - shiftPast K j.val (martDiff K l f) t else 0) := by
      funext t
      have h1 := blockAvg_sub_top_eq_sum_martDiff K j.val (by omega) f t
      have h2 := blockAvg_sub_top_eq_sum_martDiff K j.val (by omega) f (shiftPastIdx K j.val t)
      have htop : blockAvg K K (Nat.le_refl K) f t =
          blockAvg K K (Nat.le_refl K) f (shiftPastIdx K j.val t) := by
        rw [blockAvg_top_const, blockAvg_top_const]
      have hsub : blockAvg K j.val (by omega) f t -
          shiftPast K j.val (blockAvg K j.val (by omega) f) t =
          (blockAvg K j.val (by omega) f t - blockAvg K K (Nat.le_refl K) f t) -
          (blockAvg K j.val (by omega) f (shiftPastIdx K j.val t) -
           blockAvg K K (Nat.le_refl K) f (shiftPastIdx K j.val t)) := by
        unfold shiftPast; rw [htop]; grind
      rw [hsub, h1, h2, ← fsum_sub]
      apply fsum_congr; intro l
      by_cases hjl : j.val ≤ l.val
      · simp only [hjl, ↓reduceIte]; rfl
      · simp only [hjl, ↓reduceIte]; grind
    rw [hP, ip2_fsum_left, ← fsum_mul_left]
    apply fsum_congr
    intro l
    by_cases hjl : j.val ≤ l.val
    · simp only [hjl, ↓reduceIte, true_and]
      -- Expand `g = P_K g + ∑_k d_k g`
      have hg_eq : g = fun t => blockAvg K K (Nat.le_refl K) g t + fsum K (fun k => martDiff K k g t) :=
        funext (eq_top_add_sum_martDiff K g)
      have hip_g : ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) g =
          fsum K (fun k => if j.val ≤ k.val then
            ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
            else 0) := by
        calc ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) g
            = ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
                    (fun t => blockAvg K K (Nat.le_refl K) g t + fsum K (fun k => martDiff K k g t)) :=
              congrArg (fun h => ip2 K _ h) hg_eq
          _ = ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
                    (blockAvg K K (Nat.le_refl K) g) +
              fsum K (fun k => ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t)
                    (martDiff K k g)) := by rw [ip2_add_right, ip2_fsum_right]
          _ = fsum K (fun k => if j.val ≤ k.val then
                ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
                else 0) := by
              rw [ip2_shiftDiff_top_eq_zero K j.val (by omega)]
              have h0 : (0 : Rat) + fsum K (fun k =>
                  ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)) =
                  fsum K (fun k =>
                  ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)) := by grind
              rw [h0]
              apply fsum_congr; intro k
              by_cases hjk : j.val ≤ k.val
              · simp only [hjk, ↓reduceIte]
              · simp only [hjk, ↓reduceIte]
                exact ip2_shiftDiff_martDiff_eq_zero K j l k hjl (by omega) f g
      rw [hip_g, ← fsum_mul_left]
      apply fsum_congr; intro k
      by_cases hjk : j.val ≤ k.val <;> simp [hjk]
    · simp only [hjl, ↓reduceIte, false_and]
      have hzero : ip2 K (fun _ => (0 : Rat)) g = 0 := by
        unfold ip2; rw [fsum_congr (2 ^ K) _ (fun _ => 0) (fun t => by grind), fsum_zero]
      rw [hzero, fsum_zero]; grind
  -- Step 2: Apply triangle inequality + `|c_j| ≤ 1` + AM-GM to every term
  rw [hexpand]
  have htri : rabs (fsum K (fun j => fsum K (fun l => fsum K (fun k =>
      if j.val ≤ l.val ∧ j.val ≤ k.val then
        c j * ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)
      else 0)))) ≤
      fsum K (fun j => fsum K (fun l => fsum K (fun k =>
        if j.val ≤ l.val ∧ j.val ≤ k.val then
          (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
          (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam)
        else 0))) := by
    refine Rat.le_trans (rabs_fsum_le K _) ?_
    apply fsum_le; intro j
    refine Rat.le_trans (rabs_fsum_le K _) ?_
    apply fsum_le; intro l
    refine Rat.le_trans (rabs_fsum_le K _) ?_
    apply fsum_le; intro k
    by_cases hcond : j.val ≤ l.val ∧ j.val ≤ k.val
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      rw [rabs_mul]
      have hX_le : rabs (ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)) ≤
          (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
          (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam) :=
        rabs_le_amgm (alphaCoeff_pos _) hlam (norm2Sq_nonneg _ _) (norm2Sq_nonneg _ _)
          (ip2_shiftDiff_martDiff_sq_le K j l k hcond.1 hcond.2 f g)
      have hcj := hc j
      have hcj0 := rabs_nonneg (c j)
      have hX0 := rabs_nonneg (ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g))
      have h1 : rabs (c j) * rabs (ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)) ≤
          1 * rabs (ip2 K (fun t => martDiff K l f t - shiftPast K j.val (martDiff K l f) t) (martDiff K k g)) := by
        have := Rat.mul_nonneg (show 0 ≤ 1 - rabs (c j) by grind) hX0; grind
      grind
    · simp only [hcond, ↓reduceIte]
      rw [rabs_of_nonneg (by decide : (0 : Rat) ≤ 0)]
      grind
  -- Step 3: Reindex `(j, l, k) ↦ (p = l - j, q = k - j, j)` using `fsum_shift_ge_eq`
  have hreidx :
      fsum K (fun j => fsum K (fun l => fsum K (fun k =>
        if j.val ≤ l.val ∧ j.val ≤ k.val then
          (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
          (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam)
        else 0))) =
      fsum K (fun p => fsum K (fun q =>
        (alphaCoeff (max p.val q.val) / 2) *
        fsum K (fun j =>
          if h : j.val + p.val < K ∧ j.val + q.val < K then
            lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
            norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
          else 0))) := by
    have h1 : ∀ j : Fin K,
        fsum K (fun l => fsum K (fun k =>
          if j.val ≤ l.val ∧ j.val ≤ k.val then
            (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
            (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam)
          else 0)) =
        fsum K (fun p => fsum K (fun q =>
          if h : j.val + p.val < K ∧ j.val + q.val < K then
            (alphaCoeff (max p.val q.val) / 2) *
            (lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
             norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam)
          else 0)) := by
      intro j
      have hL : fsum K (fun l => fsum K (fun k =>
          if j.val ≤ l.val ∧ j.val ≤ k.val then
            (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
            (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam)
          else 0)) =
          fsum K (fun l => if j.val ≤ l.val then
            fsum K (fun k => if j.val ≤ k.val then
              (alphaCoeff (max (l.val - j.val) (k.val - j.val)) / 2) *
              (lam * norm2Sq K (martDiff K l f) + norm2Sq K (martDiff K k g) / lam)
            else 0) else 0) := by
        apply fsum_congr; intro l
        by_cases hjl : j.val ≤ l.val
        · simp only [hjl, ↓reduceIte, true_and]
        · simp only [hjl, ↓reduceIte, false_and, fsum_zero]
      rw [hL, fsum_shift_ge_eq K j.val (by omega)]
      apply fsum_congr; intro p
      by_cases hp : j.val + p.val < K
      · simp only [hp, ↓reduceDIte]
        rw [fsum_shift_ge_eq K j.val (by omega)]
        apply fsum_congr; intro q
        by_cases hq : j.val + q.val < K
        · simp only [hq, and_self, ↓reduceDIte]
          have hs1 : j.val + p.val - j.val = p.val := by omega
          have hs2 : j.val + q.val - j.val = q.val := by omega
          simp only [hs1, hs2]
        · simp only [hq, and_false, ↓reduceDIte]
      · simp only [hp, ↓reduceDIte]
        symm
        rw [fsum_congr K _ (fun _ => 0)]
        · exact fsum_zero K
        · intro q
          simp only [false_and, ↓reduceDIte]
    rw [fsum_congr K _ _ h1]
    rw [fsum_swap K K]
    apply fsum_congr; intro p
    rw [fsum_swap K K]
    apply fsum_congr; intro q
    rw [← fsum_mul_left]
    apply fsum_congr; intro j
    by_cases h : j.val + p.val < K ∧ j.val + q.val < K <;> simp [h]
  -- Step 4: For each `(p, q)`, bound the inner sum over `j` by `lam * ‖f‖_2^2 + ‖g‖_2^2 / lam`
  have hinner_le : ∀ p q : Fin K,
      fsum K (fun j =>
        if h : j.val + p.val < K ∧ j.val + q.val < K then
          lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
          norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
        else 0) ≤
      lam * norm2Sq K f + norm2Sq K g / lam := by
    intro p q
    have hsplit_le : fsum K (fun j =>
        if h : j.val + p.val < K ∧ j.val + q.val < K then
          lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
          norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
        else 0) ≤
        fsum K (fun j => if h : p.val + j.val < K then
          lam * norm2Sq K (martDiff K ⟨p.val + j.val, h⟩ f) else 0) +
        fsum K (fun j => if h : q.val + j.val < K then
          norm2Sq K (martDiff K ⟨q.val + j.val, h⟩ g) / lam else 0) := by
      rw [← fsum_add]
      apply fsum_le; intro j
      have hA_nn : ∀ l : Fin K, 0 ≤ lam * norm2Sq K (martDiff K l f) :=
        fun l => Rat.mul_nonneg (by grind) (norm2Sq_nonneg _ _)
      have hB_nn : ∀ k : Fin K, 0 ≤ norm2Sq K (martDiff K k g) / lam :=
        fun k => rat_div_nonneg (norm2Sq_nonneg _ _) hlam
      by_cases hp : j.val + p.val < K <;> by_cases hq : j.val + q.val < K
      · have hp' : p.val + j.val < K := by omega
        have hq' : q.val + j.val < K := by omega
        simp only [hp, hq, and_self, hp', hq', ↓reduceDIte]
        have h1 : martDiff K ⟨j.val + p.val, hp⟩ f = martDiff K ⟨p.val + j.val, hp'⟩ f :=
          congrArg (fun x => martDiff K x f) (Fin.ext (Nat.add_comm _ _))
        have h2 : martDiff K ⟨j.val + q.val, hq⟩ g = martDiff K ⟨q.val + j.val, hq'⟩ g :=
          congrArg (fun x => martDiff K x g) (Fin.ext (Nat.add_comm _ _))
        rw [h1, h2]; exact Rat.le_refl
      · have hp' : p.val + j.val < K := by omega
        have hq' : ¬ (q.val + j.val < K) := by omega
        simp only [hp, hq, and_false, hp', hq', ↓reduceDIte]
        have := hA_nn ⟨p.val + j.val, hp'⟩; grind
      · have hp' : ¬ (p.val + j.val < K) := by omega
        have hq' : q.val + j.val < K := by omega
        simp only [hp, hq, false_and, hp', hq', ↓reduceDIte]
        have := hB_nn ⟨q.val + j.val, hq'⟩; grind
      · have hp' : ¬ (p.val + j.val < K) := by omega
        have hq' : ¬ (q.val + j.val < K) := by omega
        simp only [hp, hq, false_and, hp', hq', ↓reduceDIte]; grind
    have hP_le : fsum K (fun j => if h : p.val + j.val < K then
        lam * norm2Sq K (martDiff K ⟨p.val + j.val, h⟩ f) else 0) ≤ lam * norm2Sq K f := by
      have hre := (fsum_shift_ge_eq K p.val (by omega)
        (fun l => lam * norm2Sq K (martDiff K l f))).symm
      rw [hre]
      have h1 : fsum K (fun l => if p.val ≤ l.val then lam * norm2Sq K (martDiff K l f) else 0) ≤
          fsum K (fun l => lam * norm2Sq K (martDiff K l f)) := by
        apply fsum_le; intro l
        by_cases h : p.val ≤ l.val
        · simp only [h, ↓reduceIte]; grind
        · simp only [h, ↓reduceIte]; exact Rat.mul_nonneg (by grind) (norm2Sq_nonneg _ _)
      rw [fsum_mul_left] at h1
      have hpyth := sum_norm2Sq_martDiff_le K f
      have h2 := Rat.mul_nonneg (show 0 ≤ lam by grind) (show 0 ≤ norm2Sq K f - fsum K (fun l => norm2Sq K (martDiff K l f)) by grind)
      grind
    have hQ_le : fsum K (fun j => if h : q.val + j.val < K then
        norm2Sq K (martDiff K ⟨q.val + j.val, h⟩ g) / lam else 0) ≤ norm2Sq K g / lam := by
      have hre := (fsum_shift_ge_eq K q.val (by omega)
        (fun k => norm2Sq K (martDiff K k g) / lam)).symm
      rw [hre]
      have h1 : fsum K (fun k => if q.val ≤ k.val then norm2Sq K (martDiff K k g) / lam else 0) ≤
          fsum K (fun k => norm2Sq K (martDiff K k g) / lam) := by
        apply fsum_le; intro k
        by_cases h : q.val ≤ k.val
        · simp only [h, ↓reduceIte]; grind
        · simp only [h, ↓reduceIte]; exact rat_div_nonneg (norm2Sq_nonneg _ _) hlam
      have hdiv : fsum K (fun k => norm2Sq K (martDiff K k g) / lam) =
          fsum K (fun k => norm2Sq K (martDiff K k g)) / lam := by
        have hm : ∀ k, norm2Sq K (martDiff K k g) / lam = norm2Sq K (martDiff K k g) * (1 / lam) :=
          fun k => by grind
        rw [fsum_congr K _ _ hm, fsum_mul_right]; grind
      rw [hdiv] at h1
      have hpyth := sum_norm2Sq_martDiff_le K g
      have h2 := rat_div_nonneg (show 0 ≤ norm2Sq K g - fsum K (fun k => norm2Sq K (martDiff K k g)) by grind) hlam
      have hsub : (norm2Sq K g - fsum K (fun k => norm2Sq K (martDiff K k g))) / lam =
          norm2Sq K g / lam - fsum K (fun k => norm2Sq K (martDiff K k g)) / lam := by grind
      grind
    grind
  -- Step 5: Combine everything with `fsum_pair_max` and `sum_weighted_alpha_le_40`
  rw [hreidx] at htri
  let M := lam * norm2Sq K f + norm2Sq K g / lam
  have hM0 : 0 ≤ M := by
    have h1 := Rat.mul_nonneg (show 0 ≤ lam by grind) (norm2Sq_nonneg K f)
    have h2 := rat_div_nonneg (norm2Sq_nonneg K g) hlam
    grind
  have hbound : fsum K (fun p => fsum K (fun q =>
      (alphaCoeff (max p.val q.val) / 2) *
      fsum K (fun j =>
        if h : j.val + p.val < K ∧ j.val + q.val < K then
          lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
          norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
        else 0))) ≤
      (fsum K (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) / 2) * M := by
    have h1 : fsum K (fun p => fsum K (fun q =>
        (alphaCoeff (max p.val q.val) / 2) *
        fsum K (fun j =>
          if h : j.val + p.val < K ∧ j.val + q.val < K then
            lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
            norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
          else 0))) ≤
        fsum K (fun p => fsum K (fun q => (alphaCoeff (max p.val q.val) / 2) * M)) := by
      apply fsum_le; intro p; apply fsum_le; intro q
      have hα_pos := alphaCoeff_pos (max p.val q.val)
      have h2 := Rat.mul_nonneg (show 0 ≤ alphaCoeff (max p.val q.val) / 2 by
        exact rat_div_nonneg (by grind) (by decide))
        (show 0 ≤ M - fsum K (fun j =>
          if h : j.val + p.val < K ∧ j.val + q.val < K then
            lam * norm2Sq K (martDiff K ⟨j.val + p.val, h.1⟩ f) +
            norm2Sq K (martDiff K ⟨j.val + q.val, h.2⟩ g) / lam
          else 0) by have := hinner_le p q; grind)
      grind
    have h2 : fsum K (fun p => fsum K (fun q => (alphaCoeff (max p.val q.val) / 2) * M)) =
        (fsum K (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) / 2) * M := by
      have hpull : fsum K (fun p => fsum K (fun q => (alphaCoeff (max p.val q.val) / 2) * M)) =
          (fsum K (fun p => fsum K (fun q => alphaCoeff (max p.val q.val))) / 2) * M := by
        have hstep : ∀ p : Fin K, fsum K (fun q => (alphaCoeff (max p.val q.val) / 2) * M) =
            fsum K (fun q => alphaCoeff (max p.val q.val)) * (M / 2) := by
          intro p
          have hm : ∀ q : Fin K, (alphaCoeff (max p.val q.val) / 2) * M =
              alphaCoeff (max p.val q.val) * (M / 2) := fun q => by grind
          rw [fsum_congr K _ _ hm, fsum_mul_right]
        rw [fsum_congr K _ _ hstep, fsum_mul_right]; grind
      rw [hpull, fsum_pair_max]
    rw [h2] at h1
    exact h1
  have h40 := sum_weighted_alpha_le_40 K
  have hfinal := Rat.mul_nonneg (show 0 ≤ 20 - fsum K (fun r => (2 * (r.val : Rat) + 1) * alphaCoeff r.val) / 2 by grind) hM0
  grind

/-- **Appendix A (`L^2` contraction of `V = S / 40`)**:
    For any `c` with `|c_j| ≤ 1`, `‖V f‖_2^2 ≤ ‖f‖_2^2`. -/
theorem norm2Sq_normOp_le (K : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (f : Fin (2 ^ K) → Rat) :
    norm2Sq K (normOp K c f) ≤ norm2Sq K f := by
  have hip := ip2_cyclicOp_le K c hc f (cyclicOp K c f) 40 (by decide)
  have hnn := norm2Sq_nonneg K (cyclicOp K c f)
  have hS : norm2Sq K (cyclicOp K c f) ≤ 1600 * norm2Sq K f := by
    have h1 : norm2Sq K (cyclicOp K c f) ≤ rabs (ip2 K (cyclicOp K c f) (cyclicOp K c f)) :=
      le_rabs _
    grind
  have hV : norm2Sq K (normOp K c f) = norm2Sq K (cyclicOp K c f) / 1600 := by
    unfold norm2Sq ip2 normOp
    have h1 : ∀ t, (cyclicOp K c f t / 40) * (cyclicOp K c f t / 40) =
        (cyclicOp K c f t * cyclicOp K c f t) * ((1 : Rat) / 1600) := fun t => by grind
    rw [fsum_congr (2 ^ K) _ _ h1, fsum_mul_right]; grind
  rw [hV]
  grind

/-! ### Part 5: Calderón–Zygmund weak-`L^1` tail bound (`cz_tail_bound`) -/

/-- Splitting `blockSum` at scale `j + 1` into its two aligned `2^j` sub-blocks. -/
theorem blockSum_succ_eq (K j : Nat) (hj : j + 1 ≤ K) (g : Fin (2 ^ K) → Rat)
    (q : Fin (2 ^ (K - (j + 1)))) :
    blockSum K (j + 1) hj g q =
    blockSum K j (by omega) g ⟨2 * q.val, by
      have hpow : 2 ^ (K - j) = 2 ^ (K - (j + 1)) * 2 := by
        have hk : K - j = (K - (j + 1)) + 1 := by omega
        rw [hk, Nat.pow_succ]
      have := q.isLt; omega⟩ +
    blockSum K j (by omega) g ⟨2 * q.val + 1, by
      have hpow : 2 ^ (K - j) = 2 ^ (K - (j + 1)) * 2 := by
        have hk : K - j = (K - (j + 1)) + 1 := by omega
        rw [hk, Nat.pow_succ]
      have := q.isLt; omega⟩ := by
  unfold blockSum
  have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  rw [fsum_cast h2 _ (fun r : Fin (2 ^ j + 2 ^ j) =>
    g ⟨q.val * 2 ^ (j + 1) + r.val, block_qr_lt hj q.val q.isLt r.val (by omega)⟩) (fun _ _ _ => rfl)]
  rw [fsum_add_split (2 ^ j) (2 ^ j)]
  congr 1
  · apply fsum_congr; intro r; congr 1
    apply Fin.ext; simp only [Nat.pow_succ]
    rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q.val 2]
  · apply fsum_congr; intro r; congr 1
    apply Fin.ext; simp only [Nat.pow_succ]
    have hmul : q.val * (2 ^ j * 2) = 2 * q.val * 2 ^ j := by
      rw [Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q.val 2]
    have hsucc : (2 * q.val + 1) * 2 ^ j = 2 * q.val * 2 ^ j + 2 ^ j := Nat.succ_mul (2 * q.val) (2 ^ j)
    omega

/-- Doubling property of dyadic averages for nonnegative `g`: `P_j g ≤ 2 * P_{j+1} g`. -/
theorem blockAvg_le_two_mul_succ (K j : Nat) (hj : j + 1 ≤ K)
    (g : Fin (2 ^ K) → Rat) (hg : ∀ s, 0 ≤ g s) (t : Fin (2 ^ K)) :
    blockAvg K j (by omega) g t ≤ 2 * blockAvg K (j + 1) hj g t := by
  have hb : 0 < 2 ^ j := pow2_pos j
  have hb1 : 0 < 2 ^ (j + 1) := pow2_pos (j + 1)
  have hpow_Kj : 2 ^ (K - j) = 2 ^ (K - (j + 1)) * 2 := by
    have hk : K - j = (K - (j + 1)) + 1 := by omega
    rw [hk, Nat.pow_succ]
  have hq1_lt : t.val / 2 ^ (j + 1) < 2 ^ (K - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul hb1, ← pow2_split hj]; exact t.isLt
  let q1 : Fin (2 ^ (K - (j + 1))) := ⟨t.val / 2 ^ (j + 1), hq1_lt⟩
  let qL : Fin (2 ^ (K - j)) := ⟨2 * q1.val, by have := q1.isLt; omega⟩
  let qR : Fin (2 ^ (K - j)) := ⟨2 * q1.val + 1, by have := q1.isLt; omega⟩
  have hsum_eq := blockSum_succ_eq K j hj g q1
  have hsumL_nn : 0 ≤ blockSum K j (by omega) g qL := fsum_nonneg _ _ (fun _ => hg _)
  have hsumR_nn : 0 ≤ blockSum K j (by omega) g qR := fsum_nonneg _ _ (fun _ => hg _)
  have havg1 : blockAvg K (j + 1) hj g t = blockSum K (j + 1) hj g q1 / ((2 ^ (j + 1) : Nat) : Rat) := by
    have hr1 : t.val % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ hb1
    let r1 : Fin (2 ^ (j + 1)) := ⟨t.val % 2 ^ (j + 1), hr1⟩
    have ht_eq : t = ⟨q1.val * 2 ^ (j + 1) + r1.val,
        block_qr_lt hj q1.val q1.isLt r1.val r1.isLt⟩ := by
      apply Fin.ext; dsimp only [q1, r1]; have := Nat.div_add_mod t.val (2 ^ (j + 1))
      rw [Nat.mul_comm] at this; omega
    calc blockAvg K (j + 1) hj g t
        = blockAvg K (j + 1) hj g ⟨q1.val * 2 ^ (j + 1) + r1.val,
            block_qr_lt hj q1.val q1.isLt r1.val r1.isLt⟩ := congrArg (blockAvg K (j + 1) hj g) ht_eq
      _ = blockSum K (j + 1) hj g q1 / ((2 ^ (j + 1) : Nat) : Rat) :=
          blockAvg_at_qr K (j + 1) hj g q1 r1
  have hq0_lt : t.val / 2 ^ j < 2 ^ (K - j) := by
    rw [Nat.div_lt_iff_lt_mul hb, ← pow2_split (by omega : j ≤ K)]; exact t.isLt
  let q0 : Fin (2 ^ (K - j)) := ⟨t.val / 2 ^ j, hq0_lt⟩
  have havg0 : blockAvg K j (by omega) g t = blockSum K j (by omega) g q0 / ((2 ^ j : Nat) : Rat) := by
    have hr0 : t.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ hb
    let r0 : Fin (2 ^ j) := ⟨t.val % 2 ^ j, hr0⟩
    have ht_eq : t = ⟨q0.val * 2 ^ j + r0.val,
        block_qr_lt (by omega) q0.val q0.isLt r0.val r0.isLt⟩ := by
      apply Fin.ext; dsimp only [q0, r0]; have := Nat.div_add_mod t.val (2 ^ j)
      rw [Nat.mul_comm] at this; omega
    calc blockAvg K j (by omega) g t
        = blockAvg K j (by omega) g ⟨q0.val * 2 ^ j + r0.val,
            block_qr_lt (by omega) q0.val q0.isLt r0.val r0.isLt⟩ :=
          congrArg (blockAvg K j (by omega) g) ht_eq
      _ = blockSum K j (by omega) g q0 / ((2 ^ j : Nat) : Rat) :=
          blockAvg_at_qr K j (by omega) g q0 r0
  have hdiv_rel : q0.val / 2 = q1.val := by
    dsimp only [q0, q1]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hq0_cases : q0 = qL ∨ q0 = qR := by
    by_cases hmod : q0.val % 2 = 0
    · left; apply Fin.ext; dsimp only [qL]; omega
    · right; apply Fin.ext; dsimp only [qR]; omega
  have hsum_le : blockSum K j (by omega) g q0 ≤ blockSum K (j + 1) hj g q1 := by
    cases hq0_cases with
    | inl h => rw [h, hsum_eq]; grind
    | inr h => rw [h, hsum_eq]; grind
  rw [havg0, havg1]
  have hpow_rat : ((2 ^ (j + 1) : Nat) : Rat) = 2 * ((2 ^ j : Nat) : Rat) := by
    rw [Nat.pow_succ, Rat.natCast_mul]; grind
  have hj_pos := pow2_pos_rat j
  have hdiv_le := rat_div_nonneg (show 0 ≤ blockSum K (j + 1) hj g q1 - blockSum K j (by omega) g q0 by grind) hj_pos
  rw [hpow_rat]
  have hj_ne := pow2_ne_zero_rat j
  generalize ((2 ^ j : Nat) : Rat) = D at hj_pos hj_ne hdiv_le ⊢
  generalize blockSum K j (by omega) g q0 = A at hsum_le hdiv_le ⊢
  generalize blockSum K (j + 1) hj g q1 = B at hsum_le hdiv_le ⊢
  have heq : 2 * (B / (2 * D)) = B / D := by grind
  have hsub : (B - A) / D = B / D - A / D := by grind
  grind

/-- Scan from `k - 1` down to `0` for the largest scale `m < k` where `y < P_m g(t)`. -/
def maxBadScaleAux (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) :
    (k : Nat) → k ≤ K → Option (Fin K)
  | 0, _ => none
  | k + 1, hk =>
    if y < blockAvg K k (by omega) g t then some ⟨k, by omega⟩
    else maxBadScaleAux K g y t k (by omega)

/-- Maximal bad scale `< K` for `g` at height `y` and time `t`. -/
def maxBadScale (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) : Option (Fin K) :=
  maxBadScaleAux K g y t K (Nat.le_refl K)

theorem maxBadScaleAux_some_lt (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) (m : Fin K) (h : maxBadScaleAux K g y t k hk = some m) :
    m.val < k := by
  induction k with
  | zero => simp [maxBadScaleAux] at h
  | succ k ih =>
    simp only [maxBadScaleAux] at h
    split at h
    · injection h with hm; subst hm; simp only []; omega
    · have := ih (by omega) h; omega

theorem maxBadScaleAux_some_gt (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) (m : Fin K) (h : maxBadScaleAux K g y t k hk = some m) :
    y < blockAvg K m.val (by omega) g t := by
  induction k with
  | zero => simp [maxBadScaleAux] at h
  | succ k ih =>
    simp only [maxBadScaleAux] at h
    split at h
    · rename_i hlt; injection h with hm; subst hm; exact hlt
    · exact ih (by omega) h

theorem maxBadScaleAux_none_le (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) (h : maxBadScaleAux K g y t k hk = none) :
    ∀ j (hj : j < k), blockAvg K j (by omega) g t ≤ y := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [maxBadScaleAux] at h
    split at h
    · cases h
    · rename_i hnot
      intro j hj
      by_cases hjk : j = k
      · subst hjk; grind
      · exact ih (by omega) h j (by omega)

theorem maxBadScaleAux_some_max (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) (m : Fin K) (h : maxBadScaleAux K g y t k hk = some m) :
    ∀ j (_ : m.val < j) (hjk : j < k), blockAvg K j (by omega) g t ≤ y := by
  induction k with
  | zero => simp [maxBadScaleAux] at h
  | succ k ih =>
    simp only [maxBadScaleAux] at h
    split at h
    · injection h with hm; subst hm; intro j hjm _hjk; simp only [] at hjm; omega
    · rename_i hnot
      intro j hjm hjk
      by_cases hjk' : j = k
      · subst hjk'; grind
      · exact ih (by omega) h j hjm (by omega)

theorem maxBadScaleAux_eq_of_div (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat)
    (t t' : Fin (2 ^ K)) (j : Nat) (hdiv : t.val / 2 ^ j = t'.val / 2 ^ j)
    (k : Nat) (hk : k ≤ K) (m : Fin K) (hjm : j ≤ m.val)
    (h : maxBadScaleAux K g y t k hk = some m) :
    maxBadScaleAux K g y t' k hk = some m := by
  induction k with
  | zero => simp [maxBadScaleAux] at h
  | succ k ih =>
    simp only [maxBadScaleAux] at h ⊢
    split at h
    · rename_i hlt
      injection h with hm; subst hm
      have havg : blockAvg K k (by omega) g t = blockAvg K k (by omega) g t' :=
        blockAvg_isBlockConst K k j (by omega) hjm g t t' hdiv
      rw [← havg]; simp only [hlt, ↓reduceIte]
    · rename_i hnot
      have hmk := maxBadScaleAux_some_lt K g y t k (by omega) m h
      have hjk : j ≤ k := by omega
      have havg : blockAvg K k (by omega) g t = blockAvg K k (by omega) g t' :=
        blockAvg_isBlockConst K k j (by omega) hjk g t t' hdiv
      rw [← havg]; simp only [hnot, ↓reduceIte]
      exact ih (by omega) h

theorem maxBadScale_blockConst (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat)
    (t t' : Fin (2 ^ K)) (m : Fin K)
    (h : maxBadScale K g y t = some m)
    (hdiv : t.val / 2 ^ m.val = t'.val / 2 ^ m.val) :
    maxBadScale K g y t' = some m :=
  maxBadScaleAux_eq_of_div K g y t t' m.val hdiv K (Nat.le_refl K) m (Nat.le_refl _) h

theorem maxBadScale_none_above_of_div (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat)
    (t t' : Fin (2 ^ K)) (j : Nat) (hdiv : t.val / 2 ^ j = t'.val / 2 ^ j)
    (hno : ∀ m : Fin K, j ≤ m.val → maxBadScale K g y t ≠ some m) :
    ∀ m : Fin K, j ≤ m.val → maxBadScale K g y t' ≠ some m := by
  intro m hjm heq
  exact hno m hjm (maxBadScaleAux_eq_of_div K g y t' t j hdiv.symm K (Nat.le_refl K) m hjm heq)

/-- Good part of the Calderón–Zygmund decomposition of `g` at height `y`. -/
def czGood (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) : Rat :=
  match maxBadScale K g y t with
  | some m => blockAvg K m.val (by omega) g t
  | none => g t

theorem czGood_nonneg (K : Nat) (g : Fin (2 ^ K) → Rat) (hg : ∀ s, 0 ≤ g s)
    (y : Rat) (t : Fin (2 ^ K)) : 0 ≤ czGood K g y t := by
  unfold czGood
  cases maxBadScale K g y t with
  | none => exact hg t
  | some m => exact blockAvg_nonneg K m.val (by omega) g hg t

theorem czGood_le_two_mul (K : Nat) (g : Fin (2 ^ K) → Rat) (hg : ∀ s, 0 ≤ g s)
    (y : Rat) (hy : 0 < y) (hmean : fsum (2 ^ K) g ≤ ((2 ^ K : Nat) : Rat) * y)
    (t : Fin (2 ^ K)) : czGood K g y t ≤ 2 * y := by
  have htop : blockAvg K K (Nat.le_refl K) g t ≤ y := by
    rw [blockAvg_top_const]
    have hpos := pow2_pos_rat K
    have hne := pow2_ne_zero_rat K
    have hd := rat_div_nonneg (show 0 ≤ ((2 ^ K : Nat) : Rat) * y - fsum (2 ^ K) g by grind) hpos
    generalize ((2 ^ K : Nat) : Rat) = D at hpos hne hd ⊢
    generalize fsum (2 ^ K) g = S at hd ⊢
    have heq : (D * y - S) / D = y - S / D := by grind
    grind
  unfold czGood
  cases h : maxBadScale K g y t with
  | none =>
    by_cases hK : K = 0
    · subst hK
      have h0 : g t = blockAvg 0 0 (Nat.le_refl 0) g t := (blockAvg_zero 0 g t).symm
      rw [h0]; grind
    · have h0 := maxBadScaleAux_none_le K g y t K (Nat.le_refl K) h 0 (by omega)
      rw [blockAvg_zero] at h0; grind
  | some m =>
    have hsucc_le : blockAvg K (m.val + 1) (by omega) g t ≤ y := by
      by_cases hmk : m.val + 1 < K
      · exact maxBadScaleAux_some_max K g y t K (Nat.le_refl K) m h (m.val + 1) (by omega) hmk
      · have heq : m.val + 1 = K := by omega
        rw [blockAvg_scale_congr K (m.val + 1) K heq (by omega) (Nat.le_refl K)]
        exact htop
    have h2 := blockAvg_le_two_mul_succ K m.val (by omega) g hg t
    grind

/-- Core mass-preservation identity on any `2^j`-block having no bad ancestor at scale `≥ j`. -/
theorem czGood_blockSum_eq (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) :
    ∀ (j : Nat) (hj : j ≤ K) (q : Fin (2 ^ (K - j))),
      (∀ m : Fin K, j ≤ m.val →
        maxBadScale K g y ⟨q.val * 2 ^ j, block_qr_lt hj q.val q.isLt 0 (pow2_pos j)⟩ ≠ some m) →
      blockSum K j hj (czGood K g y) q = blockSum K j hj g q := by
  intro j
  induction j with
  | zero =>
    intro hj q hno
    unfold blockSum
    simp only [Nat.pow_zero, Nat.mul_one]
    change 0 + czGood K g y ⟨q.val + 0, _⟩ = 0 + g ⟨q.val + 0, _⟩
    congr 1
    let t0 : Fin (2 ^ K) := ⟨q.val * 2 ^ 0, block_qr_lt hj q.val q.isLt 0 (pow2_pos 0)⟩
    have ht_eq : (⟨q.val + 0, by have hlt := q.isLt; simp only [Nat.sub_zero] at hlt; omega⟩ : Fin (2 ^ K)) = t0 := by
      apply Fin.ext; dsimp only [t0]; simp
    rw [ht_eq]
    unfold czGood
    cases h : maxBadScale K g y t0 with
    | none => rfl
    | some m => exact absurd h (hno m (Nat.zero_le m.val))
  | succ j ih =>
    intro hj q hno
    have hpow_Kj : 2 ^ (K - j) = 2 ^ (K - (j + 1)) * 2 := by
      have hk : K - j = (K - (j + 1)) + 1 := by omega
      rw [hk, Nat.pow_succ]
    have hsub : ∀ q' : Fin (2 ^ (K - j)),
        (∀ m : Fin K, j + 1 ≤ m.val →
          maxBadScale K g y ⟨q'.val * 2 ^ j, block_qr_lt (by omega) q'.val q'.isLt 0 (pow2_pos j)⟩ ≠ some m) →
        blockSum K j (by omega) (czGood K g y) q' = blockSum K j (by omega) g q' := by
      intro q' hno'
      let t' : Fin (2 ^ K) := ⟨q'.val * 2 ^ j, block_qr_lt (by omega) q'.val q'.isLt 0 (pow2_pos j)⟩
      by_cases hbadj : maxBadScale K g y t' = some ⟨j, by omega⟩
      · unfold blockSum
        have hconst : ∀ r : Fin (2 ^ j),
            czGood K g y ⟨q'.val * 2 ^ j + r.val, block_qr_lt (by omega) q'.val q'.isLt r.val r.isLt⟩ =
            blockSum K j (by omega) g q' / ((2 ^ j : Nat) : Rat) := by
          intro r
          let s : Fin (2 ^ K) := ⟨q'.val * 2 ^ j + r.val, block_qr_lt (by omega) q'.val q'.isLt r.val r.isLt⟩
          have hdiv : t'.val / 2 ^ j = s.val / 2 ^ j := by
            dsimp only [t', s]
            rw [mul_add_div_eq q'.val (2 ^ j) r.val r.isLt]
            have h0 := mul_add_div_eq q'.val (2 ^ j) 0 (pow2_pos j)
            simpa using h0
          have hs : maxBadScale K g y s = some ⟨j, by omega⟩ :=
            maxBadScale_blockConst K g y t' s ⟨j, by omega⟩ hbadj hdiv
          show czGood K g y s = _
          unfold czGood
          rw [hs]
          exact blockAvg_at_qr K j (by omega) g q' r
        rw [fsum_congr (2 ^ j) _ _ hconst, fsum_const]
        exact mul_div_cancel_rat (pow2_ne_zero_rat j) _
      · apply ih (by omega) q'
        intro m hjm
        by_cases hmj : m.val = j
        · have hm : m = ⟨j, by omega⟩ := Fin.ext hmj
          rw [hm]; exact hbadj
        · exact hno' m (by omega)
    rw [blockSum_succ_eq K j hj (czGood K g y) q, blockSum_succ_eq K j hj g q]
    let t0 : Fin (2 ^ K) := ⟨q.val * 2 ^ (j + 1), block_qr_lt hj q.val q.isLt 0 (pow2_pos (j + 1))⟩
    let qL : Fin (2 ^ (K - j)) := ⟨2 * q.val, by have := q.isLt; omega⟩
    let qR : Fin (2 ^ (K - j)) := ⟨2 * q.val + 1, by have := q.isLt; omega⟩
    have hdivL : t0.val / 2 ^ (j + 1) = (qL.val * 2 ^ j) / 2 ^ (j + 1) := by
      dsimp only [t0, qL]
      have heq : 2 * q.val * 2 ^ j = q.val * 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q.val 2]
      rw [heq]
    have hdivR : t0.val / 2 ^ (j + 1) = (qR.val * 2 ^ j) / 2 ^ (j + 1) := by
      dsimp only [t0, qR]
      have heq : (2 * q.val + 1) * 2 ^ j = q.val * 2 ^ (j + 1) + 2 ^ j := by
        rw [Nat.succ_mul, Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm q.val 2]
      rw [heq]
      have h0 := mul_add_div_eq q.val (2 ^ (j + 1)) 0 (pow2_pos (j + 1))
      have h1 := mul_add_div_eq q.val (2 ^ (j + 1)) (2 ^ j) (by rw [Nat.pow_succ]; have := pow2_pos j; omega)
      simpa using h0.trans h1.symm
    have hL := hsub qL (maxBadScale_none_above_of_div K g y t0 _ (j + 1) hdivL hno)
    have hR := hsub qR (maxBadScale_none_above_of_div K g y t0 _ (j + 1) hdivR hno)
    rw [hL, hR]

/-- Total mass of `czGood` equals total mass of `g`. -/
theorem fsum_czGood (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) :
    fsum (2 ^ K) (czGood K g y) = fsum (2 ^ K) g := by
  have h := czGood_blockSum_eq K g y K (Nat.le_refl K) ⟨0, by simp⟩ (fun m hm => by have := m.isLt; omega)
  unfold blockSum at h
  have h1 : fsum (2 ^ K) (czGood K g y) =
      fsum (2 ^ K) (fun r => czGood K g y ⟨0 * 2 ^ K + r.val, block_qr_lt (Nat.le_refl K) 0 (by simp) r.val r.isLt⟩) := by
    apply fsum_congr; intro r; congr 1; apply Fin.ext; simp
  have h2 : fsum (2 ^ K) g =
      fsum (2 ^ K) (fun r => g ⟨0 * 2 ^ K + r.val, block_qr_lt (Nat.le_refl K) 0 (by simp) r.val r.isLt⟩) := by
    apply fsum_congr; intro r; congr 1; apply Fin.ext; simp
  rw [h1, h2, h]

/-- `P_j (czGood) s = P_j g s` whenever `s` has no bad scale `≥ j`. -/
theorem blockAvg_czGood_eq (K j : Nat) (hj : j ≤ K) (g : Fin (2 ^ K) → Rat) (y : Rat)
    (s : Fin (2 ^ K)) (hno : ∀ m : Fin K, j ≤ m.val → maxBadScale K g y s ≠ some m) :
    blockAvg K j hj (czGood K g y) s = blockAvg K j hj g s := by
  have hb : 0 < 2 ^ j := pow2_pos j
  have hq_lt : s.val / 2 ^ j < 2 ^ (K - j) := by
    rw [Nat.div_lt_iff_lt_mul hb, ← pow2_split hj]; exact s.isLt
  let q : Fin (2 ^ (K - j)) := ⟨s.val / 2 ^ j, hq_lt⟩
  have hr : s.val % 2 ^ j < 2 ^ j := Nat.mod_lt _ hb
  let r0 : Fin (2 ^ j) := ⟨s.val % 2 ^ j, hr⟩
  have hs_eq : s = ⟨q.val * 2 ^ j + r0.val, block_qr_lt hj q.val q.isLt r0.val r0.isLt⟩ := by
    apply Fin.ext; dsimp only [q, r0]; have := Nat.div_add_mod s.val (2 ^ j); rw [Nat.mul_comm] at this; omega
  have hdiv : s.val / 2 ^ j = (q.val * 2 ^ j) / 2 ^ j := by
    have h0 := mul_add_div_eq q.val (2 ^ j) 0 hb
    simpa [q] using h0.symm
  have hno' := maxBadScale_none_above_of_div K g y s
    ⟨q.val * 2 ^ j, block_qr_lt hj q.val q.isLt 0 hb⟩ j hdiv hno
  have hsum := czGood_blockSum_eq K g y j hj q hno'
  rw [hs_eq, blockAvg_at_qr K j hj (czGood K g y) q r0, blockAvg_at_qr K j hj g q r0, hsum]

/-- Dichotomy for cyclic shifts: for `j < m < K`, `(U_j^{-1} t)` lies either in `t`'s own
    `2^m`-block or in `(U_m^{-1} t)`'s `2^m`-block. -/
theorem shiftPast_block_dichotomy (K j m : Nat) (hjm : j < m) (hm : m < K) (t : Fin (2 ^ K)) :
    (shiftPastIdx K j t).val / 2 ^ m = t.val / 2 ^ m ∨
    (shiftPastIdx K j t).val / 2 ^ m = (shiftPastIdx K m t).val / 2 ^ m := by
  have hbm : 0 < 2 ^ m := pow2_pos m
  have h2j_lt_2m : 2 ^ j < 2 ^ m := Nat.pow_lt_pow_right (by decide) hjm
  have h2m_le_2K : 2 ^ m ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
  have h2j_le_2K : 2 ^ j ≤ 2 ^ K := by omega
  have hsplit := pow2_split (show m ≤ K by omega)
  let q := t.val / 2 ^ m
  let r := t.val % 2 ^ m
  have hq_lt : q < 2 ^ (K - m) := by
    dsimp only [q]; rw [Nat.div_lt_iff_lt_mul hbm, ← hsplit]; exact t.isLt
  have hr_lt : r < 2 ^ m := Nat.mod_lt _ hbm
  have ht_decomp : t.val = q * 2 ^ m + r := by
    dsimp only [q, r]; have := Nat.div_add_mod t.val (2 ^ m); rw [Nat.mul_comm] at this; omega
  by_cases hrj : 2 ^ j ≤ r
  · left
    have hval : (shiftPastIdx K j t).val = q * 2 ^ m + (r - 2 ^ j) := by
      unfold shiftPastIdx; simp only []
      have hr_sub : r - 2 ^ j + 2 ^ j = r := Nat.sub_add_cancel hrj
      have hsub : t.val + 2 ^ K - 2 ^ j = (q * 2 ^ m + (r - 2 ^ j)) + 2 ^ K := by
        have h1 : t.val + 2 ^ K = ((q * 2 ^ m + (r - 2 ^ j)) + 2 ^ K) + 2 ^ j := by
          rw [ht_decomp, ← hr_sub]; omega
        rw [h1, Nat.add_sub_cancel]
      have hlt : q * 2 ^ m + (r - 2 ^ j) < 2 ^ K := by
        have hle : q * 2 ^ m + (r - 2 ^ j) ≤ q * 2 ^ m + r := Nat.add_le_add_left (Nat.sub_le r (2 ^ j)) _
        rw [← ht_decomp] at hle
        exact Nat.lt_of_le_of_lt hle t.isLt
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hval, mul_add_div_eq q (2 ^ m) (r - 2 ^ j) (Nat.lt_of_le_of_lt (Nat.sub_le r (2 ^ j)) hr_lt)]
  · right
    by_cases hq0 : q = 0
    · have htr : t.val = r := by rw [ht_decomp, hq0, Nat.zero_mul, Nat.zero_add]
      have hposKm : 1 ≤ 2 ^ (K - m) := pow2_pos (K - m)
      have hK_pred : 2 ^ K = (2 ^ (K - m) - 1) * 2 ^ m + 2 ^ m := by
        have h1 : (2 ^ (K - m) - 1 + 1) * 2 ^ m = (2 ^ (K - m) - 1) * 2 ^ m + 2 ^ m := by
          rw [← Nat.succ_eq_add_one, Nat.succ_mul]
        have h2 : 2 ^ (K - m) - 1 + 1 = 2 ^ (K - m) := by omega
        rw [h2] at h1; omega
      have hval_j : (shiftPastIdx K j t).val = (2 ^ (K - m) - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j) := by
        unfold shiftPastIdx; simp only []
        have hlt : t.val + 2 ^ K - 2 ^ j < 2 ^ K := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : t.val + 2 ^ K = ((2 ^ (K - m) - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j)) + 2 ^ j := by
          have hsub : 2 ^ m + r - 2 ^ j + 2 ^ j = 2 ^ m + r := Nat.sub_add_cancel (by omega)
          rw [htr, hK_pred]; omega
        rw [h1, Nat.add_sub_cancel]
      have hval_m : (shiftPastIdx K m t).val = (2 ^ (K - m) - 1) * 2 ^ m + r := by
        unfold shiftPastIdx; simp only []
        have hlt : t.val + 2 ^ K - 2 ^ m < 2 ^ K := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have h1 : t.val + 2 ^ K = ((2 ^ (K - m) - 1) * 2 ^ m + r) + 2 ^ m := by
          rw [htr, hK_pred]; omega
        rw [h1, Nat.add_sub_cancel]
      rw [hval_j, hval_m,
          mul_add_div_eq (2 ^ (K - m) - 1) (2 ^ m) (2 ^ m + r - 2 ^ j) (by omega),
          mul_add_div_eq (2 ^ (K - m) - 1) (2 ^ m) r hr_lt]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hq_pred : q * 2 ^ m = (q - 1) * 2 ^ m + 2 ^ m := by
        have h1 : (q - 1 + 1) * 2 ^ m = (q - 1) * 2 ^ m + 2 ^ m := by
          rw [← Nat.succ_eq_add_one, Nat.succ_mul]
        have h2 : q - 1 + 1 = q := Nat.sub_add_cancel hq1
        rw [h2] at h1; exact h1
      have hval_j : (shiftPastIdx K j t).val = (q - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j) := by
        unfold shiftPastIdx; simp only []
        have hsub : t.val + 2 ^ K - 2 ^ j = ((q - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j)) + 2 ^ K := by
          have h1 : t.val + 2 ^ K = (((q - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j)) + 2 ^ K) + 2 ^ j := by
            have h2 : 2 ^ m + r - 2 ^ j + 2 ^ j = 2 ^ m + r := Nat.sub_add_cancel (by omega)
            rw [ht_decomp, hq_pred]; omega
          rw [h1, Nat.add_sub_cancel]
        have hlt : (q - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j) < 2 ^ K := by
          have hle : (q - 1) * 2 ^ m + (2 ^ m + r - 2 ^ j) ≤ t.val := by
            rw [ht_decomp, hq_pred]; omega
          exact Nat.lt_of_le_of_lt hle t.isLt
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have hval_m : (shiftPastIdx K m t).val = (q - 1) * 2 ^ m + r := by
        unfold shiftPastIdx; simp only []
        have hsub : t.val + 2 ^ K - 2 ^ m = ((q - 1) * 2 ^ m + r) + 2 ^ K := by
          have h1 : t.val + 2 ^ K = (((q - 1) * 2 ^ m + r) + 2 ^ K) + 2 ^ m := by
            rw [ht_decomp, hq_pred]; omega
          rw [h1, Nat.add_sub_cancel]
        have hlt : (q - 1) * 2 ^ m + r < 2 ^ K := by
          have hle : (q - 1) * 2 ^ m + r ≤ t.val := by rw [ht_decomp, hq_pred]; omega
          exact Nat.lt_of_le_of_lt hle t.isLt
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hval_j, hval_m,
          mul_add_div_eq (q - 1) (2 ^ m) (2 ^ m + r - 2 ^ j) (by omega),
          mul_add_div_eq (q - 1) (2 ^ m) r hr_lt]

/-- Bad indicator `t ∈ Ω`. -/
def isBad (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) : Bool :=
  (maxBadScale K g y t).isSome

/-- Auxiliary shifted-bad check over scales `< k`. -/
def anyBadShiftAux (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) :
    (k : Nat) → k ≤ K → Bool
  | 0, _ => false
  | k + 1, hk =>
    (maxBadScale K g y (shiftPastIdx K k t) == some ⟨k, by omega⟩) ||
    anyBadShiftAux K g y t k (by omega)

/-- Shifted-bad indicator `t ∈ ⋃_{m<K} U_m(Ω_m)`. -/
def anyBadShift (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K)) : Bool :=
  anyBadShiftAux K g y t K (Nat.le_refl K)

theorem anyBadShiftAux_false_imp (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) (hf : anyBadShiftAux K g y t k hk = false) :
    ∀ m : Fin K, m.val < k → maxBadScale K g y (shiftPastIdx K m.val t) ≠ some m := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    simp only [anyBadShiftAux, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
    intro m hm
    by_cases hmk : m.val = k
    · have hmeq : m = ⟨k, by omega⟩ := Fin.ext hmk
      rw [hmeq]; exact hf.1
    · exact ih (by omega) hf.2 m (by omega)

theorem indicator_anyBadShiftAux_le (K : Nat) (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (k : Nat) (hk : k ≤ K) :
    (if anyBadShiftAux K g y t k hk then (1 : Rat) else 0) ≤
    fsum k (fun m => if maxBadScale K g y (shiftPastIdx K m.val t) = some ⟨m.val, by omega⟩ then (1 : Rat) else 0) := by
  induction k with
  | zero => simp [anyBadShiftAux, fsum]
  | succ k ih =>
    simp only [anyBadShiftAux, fsum, Fin.val_castSucc, Fin.val_last]
    have hih := ih (by omega)
    have hnn : 0 ≤ fsum k (fun m : Fin k =>
        if maxBadScale K g y (shiftPastIdx K m.val t) = some ⟨m.val, by omega⟩ then (1 : Rat) else 0) :=
      fsum_nonneg _ _ (fun _ => by split <;> decide)
    by_cases hlast : maxBadScale K g y (shiftPastIdx K k t) = some ⟨k, by omega⟩
    · simp only [hlast, beq_self_eq_true, Bool.true_or, ↓reduceIte]; grind
    · have hbeq : (maxBadScale K g y (shiftPastIdx K k t) == some ⟨k, by omega⟩) = false :=
        beq_eq_false_iff_ne.mpr hlast
      simp only [hbeq, Bool.false_or, hlast, ↓reduceIte]; grind

/-- Outside `Ω ∪ Ω_shift`, `V g` and `V (czGood)` agree pointwise. -/
theorem normOp_eq_czGood_outside (K : Nat) (c : Fin K → Rat)
    (g : Fin (2 ^ K) → Rat) (y : Rat) (t : Fin (2 ^ K))
    (h1 : isBad K g y t = false) (h2 : anyBadShift K g y t = false) :
    normOp K c g t = normOp K c (czGood K g y) t := by
  have hnone : maxBadScale K g y t = none := by
    unfold isBad at h1
    cases hm : maxBadScale K g y t with
    | none => rfl
    | some m => simp [hm] at h1
  have hno_shift : ∀ m : Fin K, maxBadScale K g y (shiftPastIdx K m.val t) ≠ some m :=
    fun m => anyBadShiftAux_false_imp K g y t K (Nat.le_refl K) h2 m m.isLt
  unfold normOp cyclicOp
  congr 1
  apply fsum_congr
  intro j
  congr 1
  have hcur : blockAvg K j.val (by omega) (czGood K g y) t = blockAvg K j.val (by omega) g t :=
    blockAvg_czGood_eq K j.val (by omega) g y t (fun m _ heq => by rw [hnone] at heq; cases heq)
  have hsh : shiftPast K j.val (blockAvg K j.val (by omega) (czGood K g y)) t =
      shiftPast K j.val (blockAvg K j.val (by omega) g) t := by
    unfold shiftPast
    apply blockAvg_czGood_eq K j.val (by omega) g y (shiftPastIdx K j.val t)
    intro m hjm heq
    by_cases hmj : j.val = m.val
    · have hmeq : j = m := Fin.ext hmj
      rw [hmeq] at heq
      exact hno_shift m heq
    · cases shiftPast_block_dichotomy K j.val m.val (by omega) m.isLt t with
      | inl hdiv =>
        have ht := maxBadScale_blockConst K g y (shiftPastIdx K j.val t) t m heq hdiv
        rw [hnone] at ht; cases ht
      | inr hdiv =>
        have hsm := maxBadScale_blockConst K g y (shiftPastIdx K j.val t) (shiftPastIdx K m.val t) m heq hdiv
        exact hno_shift m hsm
  rw [hcur, hsh]

/-- **Appendix A (Calderón–Zygmund weak-`L^1` tail bound for `V`)**:
    For `g ≥ 0` and `y > 0`, `y * |{t : |V g(t)| > y}| ≤ 4 * ∑_t g(t)`. -/
theorem cz_tail_bound (K : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (g : Fin (2 ^ K) → Rat) (hg : ∀ t, 0 ≤ g t) (y : Rat) (hy : 0 < y) :
    y * fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
    4 * fsum (2 ^ K) g := by
  have hsum_nn : 0 ≤ fsum (2 ^ K) g := fsum_nonneg _ _ hg
  by_cases hmean : fsum (2 ^ K) g ≤ ((2 ^ K : Nat) : Rat) * y
  · -- Main case: global average ≤ y
    -- 1. Pointwise split: `|V g| > y` implies `isBad ∨ anyBadShift ∨ |V (czGood)| > y`
    have hpt : ∀ t : Fin (2 ^ K),
        (if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
        (if isBad K g y t then (1 : Rat) else 0) +
        (if anyBadShift K g y t then (1 : Rat) else 0) +
        (if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0) := by
      intro t
      by_cases hb1 : isBad K g y t = true
      · simp only [hb1, ↓reduceIte]
        have h1 : (0 : Rat) ≤ if anyBadShift K g y t then 1 else 0 := by split <;> decide
        have h2 : (0 : Rat) ≤ if y < rabs (normOp K c (czGood K g y) t) then 1 else 0 := by split <;> decide
        have h3 : (if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤ 1 := by split <;> decide
        grind
      · have hb1f : isBad K g y t = false := by cases h : isBad K g y t <;> simp_all
        by_cases hb2 : anyBadShift K g y t = true
        · simp only [hb1f, hb2, ↓reduceIte]
          have h2 : (0 : Rat) ≤ if y < rabs (normOp K c (czGood K g y) t) then 1 else 0 := by split <;> decide
          have h3 : (if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤ 1 := by split <;> decide
          grind
        · have hb2f : anyBadShift K g y t = false := by cases h : anyBadShift K g y t <;> simp_all
          have heq := normOp_eq_czGood_outside K c g y t hb1f hb2f
          simp only [hb1f, hb2f, heq]; grind
    have hsplit_sum :
        fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
        fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) +
        fsum (2 ^ K) (fun t => if anyBadShift K g y t then (1 : Rat) else 0) +
        fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0) := by
      have h1 := fsum_le (2 ^ K) _ _ hpt
      rw [fsum_add, fsum_add] at h1
      exact h1
    -- 2. Bad set bound: `y * |Ω| ≤ ∑ czGood = ∑ g`
    have hbad_le : y * fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) ≤ fsum (2 ^ K) g := by
      rw [← fsum_mul_left, ← fsum_czGood K g y]
      apply fsum_le; intro t
      unfold isBad czGood
      cases hm : maxBadScale K g y t with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; have := hg t; grind
      | some m =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hgt := maxBadScaleAux_some_gt K g y t K (Nat.le_refl K) m hm
        grind
    -- 3. Shifted-bad set bound: `|Ω_shift| ≤ |Ω|`
    have hshift_le :
        fsum (2 ^ K) (fun t => if anyBadShift K g y t then (1 : Rat) else 0) ≤
        fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) := by
      have h1 : fsum (2 ^ K) (fun t => if anyBadShift K g y t then (1 : Rat) else 0) ≤
          fsum (2 ^ K) (fun t => fsum K (fun m =>
            if maxBadScale K g y (shiftPastIdx K m.val t) = some m then (1 : Rat) else 0)) := by
        apply fsum_le; intro t
        exact indicator_anyBadShiftAux_le K g y t K (Nat.le_refl K)
      have h2 : fsum (2 ^ K) (fun t => fsum K (fun m =>
            if maxBadScale K g y (shiftPastIdx K m.val t) = some m then (1 : Rat) else 0)) =
          fsum (2 ^ K) (fun t => fsum K (fun m =>
            if maxBadScale K g y t = some m then (1 : Rat) else 0)) := by
        rw [fsum_swap (2 ^ K) K]
        have hshift : ∀ m : Fin K,
            fsum (2 ^ K) (fun t => if maxBadScale K g y (shiftPastIdx K m.val t) = some m then (1 : Rat) else 0) =
            fsum (2 ^ K) (fun t => if maxBadScale K g y t = some m then (1 : Rat) else 0) := by
          intro m
          exact fsum_shiftPast K m.val (by omega)
            (fun s => if maxBadScale K g y s = some m then (1 : Rat) else 0)
        rw [fsum_congr K _ _ hshift, fsum_swap K (2 ^ K)]
      have h3 : fsum (2 ^ K) (fun t => fsum K (fun m =>
            if maxBadScale K g y t = some m then (1 : Rat) else 0)) =
          fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) := by
        apply fsum_congr; intro t
        unfold isBad
        cases hm : maxBadScale K g y t with
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [fsum_congr K _ (fun _ => 0) (fun m => by simp), fsum_zero]
        | some m0 =>
          simp only [Option.isSome_some, ↓reduceIte]
          refine Eq.trans ?_ (fsum_single K m0 (1 : Rat))
          apply fsum_congr; intro m
          by_cases hmeq : m = m0
          · subst hmeq; simp
          · have hne : (some m0 : Option (Fin K)) ≠ some m := by intro he; injection he with h'; exact hmeq h'.symm
            simp [hmeq, hne]
      rw [h2, h3] at h1
      exact h1
    -- 4. Good part Chebyshev + `L^2` contraction: `y * |{|V(czGood)| > y}| ≤ 2 * ∑ g`
    have hgood_le :
        y * fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0) ≤
        2 * fsum (2 ^ K) g := by
      have hcheb : (y * y) * fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0) ≤
          norm2Sq K (normOp K c (czGood K g y)) := by
        rw [← fsum_mul_left]
        unfold norm2Sq ip2
        apply fsum_le; intro t
        by_cases hlt : y < rabs (normOp K c (czGood K g y) t)
        · simp only [hlt, ↓reduceIte]
          let v := normOp K c (czGood K g y) t
          have hvsq : rabs v * rabs v = v * v := by unfold rabs; split <;> grind
          have hpos : 0 ≤ (rabs v - y) * (rabs v + y) :=
            Rat.mul_nonneg (by grind) (by have := rabs_nonneg v; grind)
          grind
        · simp only [hlt, ↓reduceIte]
          have := sq_nonneg (normOp K c (czGood K g y) t); grind
      have hl2 := norm2Sq_normOp_le K c hc (czGood K g y)
      have hsq_le : norm2Sq K (czGood K g y) ≤ (2 * y) * fsum (2 ^ K) g := by
        rw [← fsum_czGood K g y, ← fsum_mul_left]
        unfold norm2Sq ip2
        apply fsum_le; intro t
        have hnn := czGood_nonneg K g hg y t
        have h2y := czGood_le_two_mul K g hg y hy hmean t
        have hprod := Rat.mul_nonneg hnn (show 0 ≤ 2 * y - czGood K g y t by grind)
        grind
      have hmul_le : y * (y * fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0)) ≤
          y * (2 * fsum (2 ^ K) g) := by
        grind
      by_cases hgt : 2 * fsum (2 ^ K) g <
          y * fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0)
      · have hpos := Rat.mul_pos hy (show 0 < y * fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0) - 2 * fsum (2 ^ K) g by grind)
        grind
      · grind
    -- 5. Combine all three pieces
    have hmul_split := Rat.mul_nonneg (show 0 ≤ y by grind)
      (show 0 ≤ (fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) +
          fsum (2 ^ K) (fun t => if anyBadShift K g y t then (1 : Rat) else 0) +
          fsum (2 ^ K) (fun t => if y < rabs (normOp K c (czGood K g y) t) then (1 : Rat) else 0)) -
          fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) by grind)
    have hmul_shift := Rat.mul_nonneg (show 0 ≤ y by grind)
      (show 0 ≤ fsum (2 ^ K) (fun t => if isBad K g y t then (1 : Rat) else 0) -
          fsum (2 ^ K) (fun t => if anyBadShift K g y t then (1 : Rat) else 0) by grind)
    grind
  · -- Trivial case: `2^K * y < ∑ g`
    have hcard : fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
        ((2 ^ K : Nat) : Rat) := by
      have h1 : fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
          fsum (2 ^ K) (fun _ => (1 : Rat)) := by
        apply fsum_le; intro t; split <;> decide
      rw [fsum_const] at h1; grind
    have hmul := Rat.mul_nonneg (show 0 ≤ y by grind)
      (show 0 ≤ ((2 ^ K : Nat) : Rat) - fsum (2 ^ K) (fun t => if y < rabs (normOp K c g t) then (1 : Rat) else 0) by grind)
    grind

/-! ### Part 6: Dyadic layer-cake, dyadic entropy, and Lemma 4 (`dyadic_info_bound`) -/

/-- Exact integer ceiling `⌈log_2 n⌉` (`0` for `n ≤ 1`), computed by bounded descent. -/
def dlog2NatAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if n ≤ 2 ^ k then dlog2NatAux n k else k + 1

def dlog2Nat (n : Nat) : Nat := dlog2NatAux n n

theorem le_pow2_dlog2NatAux (n : Nat) : ∀ k, n ≤ 2 ^ k → n ≤ 2 ^ (dlog2NatAux n k)
  | 0, h => h
  | k + 1, h => by
    simp only [dlog2NatAux]
    by_cases hk : n ≤ 2 ^ k
    · simp only [hk, ↓reduceIte]; exact le_pow2_dlog2NatAux n k hk
    · simp only [hk, ↓reduceIte]; exact h

theorem le_pow2_dlog2Nat (n : Nat) : n ≤ 2 ^ (dlog2Nat n) :=
  le_pow2_dlog2NatAux n n (nat_le_pow2 n)

/-- Smallest `d : Nat` with `1 ≤ 2^d * x` (for `x > 0`), pure `Rat` with zero `Real.log`. -/
def dlog2RatAux (x : Rat) (d : Nat) : Nat → Nat
  | 0 => d
  | fuel + 1 =>
    if (1 : Rat) ≤ ((2 ^ d : Nat) : Rat) * x then d
    else dlog2RatAux x (d + 1) fuel

def dlog2Rat (x : Rat) : Nat := dlog2RatAux x 0 x.den

theorem one_le_pow2_dlog2RatAux (x : Rat) :
    ∀ (fuel d : Nat), (1 : Rat) ≤ ((2 ^ (d + fuel) : Nat) : Rat) * x →
      (1 : Rat) ≤ ((2 ^ dlog2RatAux x d fuel : Nat) : Rat) * x
  | 0, d, h => by simpa [dlog2RatAux] using h
  | fuel + 1, d, h => by
    simp only [dlog2RatAux]
    by_cases hd : (1 : Rat) ≤ ((2 ^ d : Nat) : Rat) * x
    · simp only [hd, ↓reduceIte]
    · simp only [hd, ↓reduceIte]
      apply one_le_pow2_dlog2RatAux x fuel (d + 1)
      have hidx : d + 1 + fuel = d + (fuel + 1) := by omega
      rw [hidx]; exact h

theorem pow2_mul_lt_one_of_lt_dlog2RatAux (x : Rat) :
    ∀ (fuel d : Nat), (∀ k, k < d → ((2 ^ k : Nat) : Rat) * x < 1) →
      ∀ k, k < dlog2RatAux x d fuel → ((2 ^ k : Nat) : Rat) * x < 1
  | 0, d, h, k, hk => h k hk
  | fuel + 1, d, h, k, hk => by
    simp only [dlog2RatAux] at hk
    by_cases hd : (1 : Rat) ≤ ((2 ^ d : Nat) : Rat) * x
    · simp only [hd, ↓reduceIte] at hk; exact h k hk
    · simp only [hd, ↓reduceIte] at hk
      apply pow2_mul_lt_one_of_lt_dlog2RatAux x fuel (d + 1) ?_ k hk
      intro j hj
      by_cases hjd : j < d
      · exact h j hjd
      · have hjeq : j = d := by omega
        subst hjeq; grind

theorem one_le_pow2_dlog2Rat_mul {x : Rat} (hx : 0 < x) :
    (1 : Rat) ≤ ((2 ^ dlog2Rat x : Nat) : Rat) * x := by
  unfold dlog2Rat
  apply one_le_pow2_dlog2RatAux x x.den 0
  simp only [Nat.zero_add]
  have h1 := one_le_den_mul_of_pos hx
  have h2 : (x.den : Rat) ≤ ((2 ^ x.den : Nat) : Rat) := natCast_le_rat (nat_le_pow2 x.den)
  have h3 := Rat.mul_nonneg (show 0 ≤ ((2 ^ x.den : Nat) : Rat) - (x.den : Rat) by grind) (show 0 ≤ x by grind)
  grind

theorem pow2_mul_lt_one_of_lt_dlog2Rat {x : Rat} {k : Nat} (hk : k < dlog2Rat x) :
    ((2 ^ k : Nat) : Rat) * x < 1 :=
  pow2_mul_lt_one_of_lt_dlog2RatAux x x.den 0 (fun _ h => by omega) k hk

/-- Pure-`Rat` dyadic entropy bound: for any `p ∈ Δ_n`,
    `∑_a p_a * dlog2Rat(p_a) ≤ dlog2Nat(n) + 1`. -/
theorem dyadic_entropy_le (n : Nat) (p : Fin n → Rat) (hp : isDist n p) :
    fsum n (fun a => p a * (dlog2Rat (p a) : Rat)) ≤ (dlog2Nat n : Rat) + 1 := by
  let D := dlog2Nat n
  have hDpos : (0 : Rat) < ((2 ^ D : Nat) : Rat) := pow2_pos_rat D
  have hDne : ((2 ^ D : Nat) : Rat) ≠ 0 := pow2_ne_zero_rat D
  have hpt : ∀ a : Fin n,
      p a * (dlog2Rat (p a) : Rat) ≤ p a * (D : Rat) + (1 : Rat) / ((2 ^ D : Nat) : Rat) := by
    intro a
    have hpa : 0 ≤ p a := hp.1 a
    by_cases hle : dlog2Rat (p a) ≤ D
    · have hcast : (dlog2Rat (p a) : Rat) ≤ (D : Rat) := natCast_le_rat hle
      have hm := Rat.mul_nonneg hpa (show 0 ≤ (D : Rat) - (dlog2Rat (p a) : Rat) by grind)
      have hinv : 0 ≤ (1 : Rat) / ((2 ^ D : Nat) : Rat) := rat_div_nonneg (by decide) hDpos
      grind
    · let j := dlog2Rat (p a) - D
      have hj1 : 1 ≤ j := by dsimp only [j]; omega
      have hlt : D + (j - 1) < dlog2Rat (p a) := by dsimp only [j]; omega
      have hbound := pow2_mul_lt_one_of_lt_dlog2Rat hlt
      have hpow_add : ((2 ^ (D + (j - 1)) : Nat) : Rat) =
          ((2 ^ D : Nat) : Rat) * ((2 ^ (j - 1) : Nat) : Rat) := by
        rw [Nat.pow_add, Rat.natCast_mul]
      have hj_pow : (j : Rat) ≤ ((2 ^ (j - 1) : Nat) : Rat) := natCast_le_rat (nat_le_pow2_pred hj1)
      have hm1 := Rat.mul_nonneg hpa (show 0 ≤ ((2 ^ (j - 1) : Nat) : Rat) - (j : Rat) by grind)
      have hm2 := Rat.mul_nonneg (show 0 ≤ ((2 ^ D : Nat) : Rat) by grind)
        (show 0 ≤ ((2 ^ (j - 1) : Nat) : Rat) * p a - p a * (j : Rat) by grind)
      have hDj_lt : ((2 ^ D : Nat) : Rat) * (p a * (j : Rat)) < 1 := by
        rw [hpow_add] at hbound; grind
      have hdiv := rat_div_nonneg
        (show 0 ≤ 1 - ((2 ^ D : Nat) : Rat) * (p a * (j : Rat)) by grind) hDpos
      have hdiv_eq : (1 - ((2 ^ D : Nat) : Rat) * (p a * (j : Rat))) / ((2 ^ D : Nat) : Rat) =
          (1 : Rat) / ((2 ^ D : Nat) : Rat) - p a * (j : Rat) := by
        generalize ((2 ^ D : Nat) : Rat) = Q at hDne ⊢
        generalize p a * (j : Rat) = Z
        grind
      have hd_eq : (dlog2Rat (p a) : Rat) = (D : Rat) + (j : Rat) := by
        have hnat : dlog2Rat (p a) = D + j := by dsimp only [j]; omega
        rw [hnat, Rat.natCast_add]
      rw [hd_eq]
      grind
  have hsum := fsum_le n _ _ hpt
  rw [fsum_add, fsum_mul_right, fsum_const, hp.2] at hsum
  have hn_le : (n : Rat) ≤ ((2 ^ D : Nat) : Rat) := natCast_le_rat (le_pow2_dlog2Nat n)
  have hfrac : (n : Rat) * ((1 : Rat) / ((2 ^ D : Nat) : Rat)) ≤ 1 := by
    have hd := rat_div_nonneg (show 0 ≤ ((2 ^ D : Nat) : Rat) - (n : Rat) by grind) hDpos
    have heq : (((2 ^ D : Nat) : Rat) - (n : Rat)) / ((2 ^ D : Nat) : Rat) =
        1 - (n : Rat) * ((1 : Rat) / ((2 ^ D : Nat) : Rat)) := by
      generalize ((2 ^ D : Nat) : Rat) = Q at hDne ⊢
      grind
    grind
  grind

/-- Exact geometric sum `1 + ∑_{k < M} 2^k = 2^M`. -/
theorem fsum_pow2_geom (M : Nat) :
    (1 : Rat) + fsum M (fun k => ((2 ^ k.val : Nat) : Rat)) = ((2 ^ M : Nat) : Rat) := by
  induction M with
  | zero => simp [fsum]; grind
  | succ M ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    have hpow : ((2 ^ (M + 1) : Nat) : Rat) = 2 * ((2 ^ M : Nat) : Rat) := by
      rw [Nat.pow_succ, Rat.natCast_mul]; grind
    grind

/-- Pure-`Rat` dyadic layer-cake bound: for `0 ≤ x ≤ 2^M * y0` (`y0 > 0`),
    `x ≤ y0 + ∑_{k < M} 2^k * y0 * [2^k * y0 < x]`. -/
theorem rat_le_dyadic_layercake (M : Nat) (y0 x : Rat) (hy0 : 0 < y0)
    (_hx0 : 0 ≤ x) (hxM : x ≤ ((2 ^ M : Nat) : Rat) * y0) :
    x ≤ y0 + fsum M (fun k => ((2 ^ k.val : Nat) : Rat) * y0 *
      (if ((2 ^ k.val : Nat) : Rat) * y0 < x then (1 : Rat) else 0)) := by
  induction M with
  | zero =>
    simp only [fsum, Nat.pow_zero] at hxM ⊢
    grind
  | succ M ih =>
    by_cases hle : x ≤ ((2 ^ M : Nat) : Rat) * y0
    · simp only [fsum, Fin.val_castSucc, Fin.val_last]
      have hih := ih hle
      have hlast : 0 ≤ ((2 ^ M : Nat) : Rat) * y0 *
          (if ((2 ^ M : Nat) : Rat) * y0 < x then (1 : Rat) else 0) := by
        split
        · exact Rat.mul_nonneg (Rat.mul_nonneg (by have := pow2_pos_rat M; grind) (by grind)) (by decide)
        · grind
      grind
    · have hall : ∀ k : Fin (M + 1), ((2 ^ k.val : Nat) : Rat) * y0 < x := by
        intro k
        have hpow : ((2 ^ k.val : Nat) : Rat) ≤ ((2 ^ M : Nat) : Rat) :=
          natCast_le_rat (Nat.pow_le_pow_right (by decide) (by have := k.isLt; omega))
        have hm := Rat.mul_nonneg (show 0 ≤ ((2 ^ M : Nat) : Rat) - ((2 ^ k.val : Nat) : Rat) by grind) (show 0 ≤ y0 by grind)
        grind
      have hsum_eq : fsum (M + 1) (fun k => ((2 ^ k.val : Nat) : Rat) * y0 *
          (if ((2 ^ k.val : Nat) : Rat) * y0 < x then (1 : Rat) else 0)) =
          fsum (M + 1) (fun k => ((2 ^ k.val : Nat) : Rat)) * y0 := by
        rw [← fsum_mul_right]
        apply fsum_congr; intro k
        simp only [hall k, ↓reduceIte]; grind
      rw [hsum_eq]
      have hgeom := fsum_pow2_geom (M + 1)
      have hmul : y0 + fsum (M + 1) (fun k => ((2 ^ k.val : Nat) : Rat)) * y0 =
          ((2 ^ (M + 1) : Nat) : Rat) * y0 := by
        have h1 : y0 + fsum (M + 1) (fun k => ((2 ^ k.val : Nat) : Rat)) * y0 =
            (1 + fsum (M + 1) (fun k => ((2 ^ k.val : Nat) : Rat))) * y0 := by grind
        rw [h1, hgeom]
      rw [hmul]; exact hxM

/-- Exact tail geometric identity:
    `∑_{a ≤ k < b} 1 / 2^k + 2 / 2^b = 2 / 2^a` for `a ≤ b`. -/
theorem fsum_inv_pow2_tail_eq (a b : Nat) (hab : a ≤ b) :
    fsum b (fun k => if a ≤ k.val then (1 : Rat) / ((2 ^ k.val : Nat) : Rat) else 0) +
      (2 : Rat) / ((2 ^ b : Nat) : Rat) = (2 : Rat) / ((2 ^ a : Nat) : Rat) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp [fsum]; grind
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      have h0 : fsum (b + 1) (fun k : Fin (b + 1) =>
          if b + 1 ≤ k.val then (1 : Rat) / ((2 ^ k.val : Nat) : Rat) else 0) = 0 := by
        rw [fsum_congr (b + 1) _ (fun _ => 0)]
        · exact fsum_zero _
        · intro k; have hnot : ¬ (b + 1 ≤ k.val) := by have := k.isLt; omega
          simp only [hnot, ↓reduceIte]
      rw [h0]; grind
    · have hab' : a ≤ b := by omega
      simp only [fsum, Fin.val_castSucc, Fin.val_last, hab', ↓reduceIte]
      have hih := ih hab'
      have hpow : ((2 ^ (b + 1) : Nat) : Rat) = 2 * ((2 ^ b : Nat) : Rat) := by
        rw [Nat.pow_succ, Rat.natCast_mul]; grind
      have hne := pow2_ne_zero_rat b
      rw [hpow]
      generalize ((2 ^ b : Nat) : Rat) = D at hne hih ⊢
      have hstep : (1 : Rat) / D + (2 : Rat) / (2 * D) = (2 : Rat) / D := by grind
      grind

/-- First index `k < M` where `x ≤ 2^k * m` (returns `M` if none). -/
def firstGe (x m : Rat) : Nat → Nat
  | 0 => 0
  | k + 1 => if x ≤ ((2 ^ k : Nat) : Rat) * m then firstGe x m k else k + 1

theorem firstGe_le (x m : Rat) : ∀ M, firstGe x m M ≤ M
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [firstGe]
    split
    · have := firstGe_le x m k; omega
    · exact Nat.le_refl (k + 1)

theorem lt_firstGe_imp_gt (x m : Rat) (hm : 0 < m) :
    ∀ M k, k < firstGe x m M → ((2 ^ k : Nat) : Rat) * m < x
  | 0, _, hk => by simp [firstGe] at hk
  | j + 1, k, hk => by
    simp only [firstGe] at hk
    split at hk
    · exact lt_firstGe_imp_gt x m hm j k hk
    · rename_i hnot
      have hpow : ((2 ^ k : Nat) : Rat) ≤ ((2 ^ j : Nat) : Rat) :=
        natCast_le_rat (Nat.pow_le_pow_right (by decide) (by omega))
      have hmul := Rat.mul_nonneg (show 0 ≤ ((2 ^ j : Nat) : Rat) - ((2 ^ k : Nat) : Rat) by grind) (show 0 ≤ m by grind)
      grind

theorem le_of_firstGe_lt (x m : Rat) :
    ∀ M, firstGe x m M < M → x ≤ ((2 ^ firstGe x m M : Nat) : Rat) * m
  | 0, h => by simp [firstGe] at h
  | j + 1, h => by
    simp only [firstGe] at h ⊢
    split at h
    · rename_i hle
      simp only [hle, ↓reduceIte]
      by_cases hlt : firstGe x m j < j
      · exact le_of_firstGe_lt x m j hlt
      · have heq : firstGe x m j = j := by have := firstGe_le x m j; omega
        rw [heq]; exact hle
    · omega

/-- Key small-part geometric sum bound:
    `∑_{k < M} [x ≤ 2^k * m] * x^2 / (2^k * m) ≤ 2 * x`. -/
theorem sum_small_layer_le (M : Nat) (m x : Rat) (hm : 0 < m) (hx : 0 ≤ x) :
    fsum M (fun k =>
      if x ≤ ((2 ^ k.val : Nat) : Rat) * m then (x * x) / (((2 ^ k.val : Nat) : Rat) * m) else 0) ≤
    2 * x := by
  let k0 := firstGe x m M
  have hk0_le : k0 ≤ M := firstGe_le x m M
  by_cases hlt : k0 < M
  · have hxk0 : x ≤ ((2 ^ k0 : Nat) : Rat) * m := le_of_firstGe_lt x m M hlt
    have hpt : ∀ k : Fin M,
        (if x ≤ ((2 ^ k.val : Nat) : Rat) * m then (x * x) / (((2 ^ k.val : Nat) : Rat) * m) else 0) ≤
        ((x * x) / m) * (if k0 ≤ k.val then (1 : Rat) / ((2 ^ k.val : Nat) : Rat) else 0) := by
      intro k
      by_cases hk : k0 ≤ k.val
      · simp only [hk, ↓reduceIte]
        have hpos_k := pow2_pos_rat k.val
        have hne_k := pow2_ne_zero_rat k.val
        have hne_m : m ≠ 0 := by grind
        have heq : (x * x) / (((2 ^ k.val : Nat) : Rat) * m) =
            ((x * x) / m) * ((1 : Rat) / ((2 ^ k.val : Nat) : Rat)) := by
          generalize ((2 ^ k.val : Nat) : Rat) = D at hne_k ⊢
          grind
        by_cases hxk : x ≤ ((2 ^ k.val : Nat) : Rat) * m
        · simp only [hxk, ↓reduceIte, heq]; exact Rat.le_refl
        · simp only [hxk, ↓reduceIte]
          rw [← heq]
          exact rat_div_nonneg (sq_nonneg x) (Rat.mul_pos hpos_k hm)
      · have hgt : ((2 ^ k.val : Nat) : Rat) * m < x := lt_firstGe_imp_gt x m hm M k.val (by omega)
        have hnot : ¬ (x ≤ ((2 ^ k.val : Nat) : Rat) * m) := by grind
        simp only [hk, hnot, ↓reduceIte]; grind
    have h1 := fsum_le M _ _ hpt
    rw [fsum_mul_left] at h1
    have htail_eq := fsum_inv_pow2_tail_eq k0 M hk0_le
    have htail_le : fsum M (fun k => if k0 ≤ k.val then (1 : Rat) / ((2 ^ k.val : Nat) : Rat) else 0) ≤
        (2 : Rat) / ((2 ^ k0 : Nat) : Rat) := by
      have hpos : 0 ≤ (2 : Rat) / ((2 ^ M : Nat) : Rat) := rat_div_nonneg (by decide) (pow2_pos_rat M)
      grind
    have hxxm_nn : 0 ≤ (x * x) / m := rat_div_nonneg (sq_nonneg x) hm
    have h2 := Rat.mul_nonneg hxxm_nn
      (show 0 ≤ (2 : Rat) / ((2 ^ k0 : Nat) : Rat) -
        fsum M (fun k => if k0 ≤ k.val then (1 : Rat) / ((2 ^ k.val : Nat) : Rat) else 0) by grind)
    have hden_pos : 0 < ((2 ^ k0 : Nat) : Rat) * m := Rat.mul_pos (pow2_pos_rat k0) hm
    have hne_k0 := pow2_ne_zero_rat k0
    have hne_m : m ≠ 0 := by grind
    have h3 : ((x * x) / m) * ((2 : Rat) / ((2 ^ k0 : Nat) : Rat)) ≤ 2 * x := by
      have hdiv := rat_div_nonneg
        (Rat.mul_nonneg (show 0 ≤ 2 * x by grind) (show 0 ≤ ((2 ^ k0 : Nat) : Rat) * m - x by grind))
        hden_pos
      generalize ((2 ^ k0 : Nat) : Rat) = D at hne_k0 hden_pos hdiv ⊢
      have heq : (2 * x * (D * m - x)) / (D * m) = 2 * x - (x * x / m) * (2 / D) := by grind
      grind
    grind
  · have hzero : fsum M (fun k =>
        if x ≤ ((2 ^ k.val : Nat) : Rat) * m then (x * x) / (((2 ^ k.val : Nat) : Rat) * m) else 0) = 0 := by
      rw [fsum_congr M _ (fun _ => 0)]
      · exact fsum_zero M
      · intro k
        have hgt : ((2 ^ k.val : Nat) : Rat) * m < x :=
          lt_firstGe_imp_gt x m hm M k.val (by have := k.isLt; omega)
        have hnot : ¬ (x ≤ ((2 ^ k.val : Nat) : Rat) * m) := by grind
        simp only [hnot, ↓reduceIte]
    rw [hzero]; grind

/-- Zero-preservation of `normOp`. -/
theorem normOp_zero (K : Nat) (c : Fin K → Rat) (t : Fin (2 ^ K)) :
    normOp K c (fun _ => 0) t = 0 := by
  unfold normOp cyclicOp
  have h1 : fsum K (fun j => c j * (blockAvg K j.val (by omega) (fun _ => 0) t -
      shiftPast K j.val (blockAvg K j.val (by omega) (fun _ => 0)) t)) = 0 := by
    rw [fsum_congr K _ (fun _ => 0)]
    · exact fsum_zero K
    · intro j; unfold shiftPast; rw [blockAvg_const, blockAvg_const]; grind
  rw [h1]; grind

/-- Pointwise bound on `|V g|` for `0 ≤ g ≤ 1`: `|V g(t)| ≤ 2^K`. -/
theorem rabs_normOp_le_pow2 (K : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (g : Fin (2 ^ K) → Rat) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) (t : Fin (2 ^ K)) :
    rabs (normOp K c g t) ≤ ((2 ^ K : Nat) : Rat) := by
  unfold normOp cyclicOp
  have h40 : rabs (fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
      shiftPast K j.val (blockAvg K j.val (by omega) g) t)) / 40) =
      rabs (fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
      shiftPast K j.val (blockAvg K j.val (by omega) g) t))) / 40 := by
    unfold rabs
    by_cases h : fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
        shiftPast K j.val (blockAvg K j.val (by omega) g) t)) < 0
    · have hd : fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
          shiftPast K j.val (blockAvg K j.val (by omega) g) t)) / 40 < 0 := by grind
      simp only [h, hd, ↓reduceIte]; grind
    · have hd : ¬ (fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
          shiftPast K j.val (blockAvg K j.val (by omega) g) t)) / 40 < 0) := by grind
      simp only [h, hd, ↓reduceIte]
  rw [h40]
  have htri : rabs (fsum K (fun j => c j * (blockAvg K j.val (by omega) g t -
      shiftPast K j.val (blockAvg K j.val (by omega) g) t))) ≤ (K : Rat) := by
    have h1 := rabs_fsum_le K (fun j => c j * (blockAvg K j.val (by omega) g t -
        shiftPast K j.val (blockAvg K j.val (by omega) g) t))
    have h2 : fsum K (fun j => rabs (c j * (blockAvg K j.val (by omega) g t -
        shiftPast K j.val (blockAvg K j.val (by omega) g) t))) ≤ fsum K (fun _ => (1 : Rat)) := by
      apply fsum_le; intro j
      rw [rabs_mul]
      have ha0 := blockAvg_nonneg K j.val (by omega) g hg0 t
      have ha1 : blockAvg K j.val (by omega) g t ≤ 1 := by
        rw [← blockAvg_const K j.val (by omega) 1 t]
        exact blockAvg_le K j.val (by omega) g (fun _ => 1) hg1 t
      have hb0 : 0 ≤ shiftPast K j.val (blockAvg K j.val (by omega) g) t :=
        blockAvg_nonneg K j.val (by omega) g hg0 _
      have hb1 : shiftPast K j.val (blockAvg K j.val (by omega) g) t ≤ 1 := by
        unfold shiftPast
        rw [← blockAvg_const K j.val (by omega) 1 _]
        exact blockAvg_le K j.val (by omega) g (fun _ => 1) hg1 _
      have hdiff : rabs (blockAvg K j.val (by omega) g t -
          shiftPast K j.val (blockAvg K j.val (by omega) g) t) ≤ 1 := by
        unfold rabs; split <;> grind
      have hcj := hc j
      have hc0 := rabs_nonneg (c j)
      have hd0 := rabs_nonneg (blockAvg K j.val (by omega) g t -
          shiftPast K j.val (blockAvg K j.val (by omega) g) t)
      have hm := Rat.mul_nonneg (show 0 ≤ 1 - rabs (c j) by grind) hd0
      grind
    rw [fsum_const] at h2; grind
  have hK_le : (K : Rat) ≤ ((2 ^ K : Nat) : Rat) := natCast_le_rat (nat_le_pow2 K)
  have hK0 : (0 : Rat) ≤ (K : Rat) := natCast_le_rat (Nat.zero_le K)
  grind

/-- **Scalar `L^1` bound for `V` (pure-`Rat` dyadic layer-cake)**:
    for `0 ≤ g ≤ 1` with `∑ g > 0`,
    `∑_t |V g(t)| ≤ (6 + 8 * dlog2Rat(∑ g / 2^K)) * ∑_t g(t)`. -/
theorem normOp_l1_bound (K : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (g : Fin (2 ^ K) → Rat) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1)
    (hpos : 0 < fsum (2 ^ K) g) :
    fsum (2 ^ K) (fun t => rabs (normOp K c g t)) ≤
    (6 + 8 * (dlog2Rat (fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat)) : Rat)) * fsum (2 ^ K) g := by
  let m := fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat)
  let d := dlog2Rat m
  let M := d + K
  let y0 := 2 * m
  have h2K_pos := pow2_pos_rat K
  have h2K_ne := pow2_ne_zero_rat K
  have hm_pos : 0 < m := by
    dsimp only [m]
    by_cases h : fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat) ≤ 0
    · have hp := Rat.mul_nonneg (show 0 ≤ -(fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat)) by grind)
        (show 0 ≤ ((2 ^ K : Nat) : Rat) by grind)
      have heq : (-(fsum (2 ^ K) g / ((2 ^ K : Nat) : Rat))) * ((2 ^ K : Nat) : Rat) = -fsum (2 ^ K) g := by grind
      grind
    · grind
  have hm_sum : ((2 ^ K : Nat) : Rat) * m = fsum (2 ^ K) g :=
    mul_div_cancel_rat h2K_ne (fsum (2 ^ K) g)
  have hy0_pos : 0 < y0 := by dsimp only [y0]; grind
  have hd_mul : (1 : Rat) ≤ ((2 ^ d : Nat) : Rat) * m := one_le_pow2_dlog2Rat_mul hm_pos
  -- Step 1: Pointwise layer-cake bound at height `y0 = 2 * m` up to `M = d + K`
  have hlayer_pt : ∀ t : Fin (2 ^ K),
      rabs (normOp K c g t) ≤
      y0 + fsum M (fun k => ((2 ^ k.val : Nat) : Rat) * y0 *
        (if ((2 ^ k.val : Nat) : Rat) * y0 < rabs (normOp K c g t) then (1 : Rat) else 0)) := by
    intro t
    apply rat_le_dyadic_layercake M y0 (rabs (normOp K c g t)) hy0_pos (rabs_nonneg _)
    have hV_le := rabs_normOp_le_pow2 K c hc g hg0 hg1 t
    have hpowM : ((2 ^ M : Nat) : Rat) = ((2 ^ d : Nat) : Rat) * ((2 ^ K : Nat) : Rat) := by
      dsimp only [M]; rw [Nat.pow_add, Rat.natCast_mul]
    have h1 : ((2 ^ K : Nat) : Rat) ≤ ((2 ^ M : Nat) : Rat) * m := by
      rw [hpowM]
      have hmul := Rat.mul_nonneg (show 0 ≤ ((2 ^ K : Nat) : Rat) by grind)
        (show 0 ≤ ((2 ^ d : Nat) : Rat) * m - 1 by grind)
      grind
    have h2 : 0 ≤ ((2 ^ M : Nat) : Rat) * m := Rat.mul_nonneg (by have := pow2_pos_rat M; grind) (by grind)
    dsimp only [y0]; grind
  have hlayer_sum : fsum (2 ^ K) (fun t => rabs (normOp K c g t)) ≤
      2 * fsum (2 ^ K) g +
      fsum M (fun k =>
        let yk := ((2 ^ k.val : Nat) : Rat) * m
        (2 * yk) * fsum (2 ^ K) (fun t => if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0)) := by
    have h1 := fsum_le (2 ^ K) _ _ hlayer_pt
    rw [fsum_add, fsum_const, fsum_swap (2 ^ K) M] at h1
    have hhead : ((2 ^ K : Nat) : Rat) * y0 = 2 * fsum (2 ^ K) g := by
      dsimp only [y0]; rw [← hm_sum]; grind
    have htail : fsum M (fun k => fsum (2 ^ K) (fun t => ((2 ^ k.val : Nat) : Rat) * y0 *
        (if ((2 ^ k.val : Nat) : Rat) * y0 < rabs (normOp K c g t) then (1 : Rat) else 0))) =
        fsum M (fun k =>
          let yk := ((2 ^ k.val : Nat) : Rat) * m
          (2 * yk) * fsum (2 ^ K) (fun t => if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0)) := by
      apply fsum_congr; intro k
      rw [fsum_mul_left]
      have heq : ((2 ^ k.val : Nat) : Rat) * y0 = 2 * (((2 ^ k.val : Nat) : Rat) * m) := by
        dsimp only [y0]; grind
      simp only [heq]
    rw [hhead, htail] at h1
    exact h1
  -- Step 2: Split each layer `k` into small part `g_s ≤ yk` and large part `g_b > yk`
  have hlayer_split : ∀ k : Fin M,
      let yk := ((2 ^ k.val : Nat) : Rat) * m
      (2 * yk) * fsum (2 ^ K) (fun t => if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
      2 * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0) +
      (if k.val < d then 8 * fsum (2 ^ K) g else 0) := by
    intro k
    dsimp only []
    let yk := ((2 ^ k.val : Nat) : Rat) * m
    have hyk_pos : 0 < yk := Rat.mul_pos (pow2_pos_rat k.val) hm_pos
    have hyk_ne : yk ≠ 0 := by grind
    let gs : Fin (2 ^ K) → Rat := fun t => if g t ≤ yk then g t else 0
    let gb : Fin (2 ^ K) → Rat := fun t => if g t ≤ yk then 0 else g t
    have hgs0 : ∀ t, 0 ≤ gs t := fun t => by dsimp only [gs]; split; exact hg0 t; exact Rat.le_refl
    have hgb0 : ∀ t, 0 ≤ gb t := fun t => by dsimp only [gb]; split; exact Rat.le_refl; exact hg0 t
    have hdecomp : g = fun t => gs t + gb t := by
      funext t; dsimp only [gs, gb]; split <;> grind
    have hpt_split : ∀ t : Fin (2 ^ K),
        (if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
        (if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) +
        (if yk < rabs (normOp K c gb t) then (1 : Rat) else 0) := by
      intro t
      have hlin : normOp K c g t = normOp K c gs t + normOp K c gb t := by
        rw [hdecomp]; exact normOp_add K c gs gb t
      have htri : rabs (normOp K c g t) ≤ rabs (normOp K c gs t) + rabs (normOp K c gb t) := by
        rw [hlin]; exact rabs_add _ _
      split <;> split <;> split <;> grind
    have hsum_split :
        fsum (2 ^ K) (fun t => if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0) ≤
        fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) +
        fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gb t) then (1 : Rat) else 0) := by
      have h1 := fsum_le (2 ^ K) _ _ hpt_split
      rw [fsum_add] at h1; exact h1
    -- Small part via Chebyshev + L^2 contraction
    have hsmall : (2 * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) ≤
        2 * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0) := by
      have hcheb : (yk * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) ≤
          norm2Sq K (normOp K c gs) := by
        rw [← fsum_mul_left]; unfold norm2Sq ip2
        apply fsum_le; intro t
        by_cases hlt : yk < rabs (normOp K c gs t)
        · simp only [hlt, ↓reduceIte]
          let v := normOp K c gs t
          have hvsq : rabs v * rabs v = v * v := by unfold rabs; split <;> grind
          have hp := Rat.mul_nonneg (show 0 ≤ rabs v - yk by grind) (show 0 ≤ rabs v + yk by have := rabs_nonneg v; grind)
          grind
        · simp only [hlt, ↓reduceIte]; have := sq_nonneg (normOp K c gs t); grind
      have hl2 := norm2Sq_normOp_le K c hc gs
      have hgs_sq : norm2Sq K gs = yk * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0) := by
        rw [← fsum_mul_left]; unfold norm2Sq ip2
        apply fsum_congr; intro t
        dsimp only [gs]
        by_cases hle : g t ≤ yk
        · simp only [hle, ↓reduceIte]
          exact (mul_div_cancel_rat hyk_ne (g t * g t)).symm
        · simp only [hle, ↓reduceIte]; grind
      have hmul_le : yk * ((2 * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0)) ≤
          yk * (2 * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0)) := by
        rw [hgs_sq] at hl2; grind
      by_cases hgt : 2 * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0) <
          (2 * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0)
      · have hp := Rat.mul_pos hyk_pos
          (show 0 < (2 * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) -
            2 * fsum (2 ^ K) (fun t => if g t ≤ yk then (g t * g t) / yk else 0) by grind)
        grind
      · grind
    -- Large part via Calderón–Zygmund weak-L^1 tail bound
    have hbig : (2 * yk) * fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gb t) then (1 : Rat) else 0) ≤
        if k.val < d then 8 * fsum (2 ^ K) g else 0 := by
      have hcz := cz_tail_bound K c hc gb hgb0 yk hyk_pos
      by_cases hkd : k.val < d
      · simp only [hkd, ↓reduceIte]
        have hgb_le : fsum (2 ^ K) gb ≤ fsum (2 ^ K) g := by
          apply fsum_le; intro t; dsimp only [gb]; split; exact hg0 t; exact Rat.le_refl
        grind
      · simp only [hkd, ↓reduceIte]
        have hdk : d ≤ k.val := by omega
        have hpow_le : ((2 ^ d : Nat) : Rat) ≤ ((2 ^ k.val : Nat) : Rat) :=
          natCast_le_rat (Nat.pow_le_pow_right (by decide) hdk)
        have h1_le_yk : 1 ≤ yk := by
          dsimp only [yk]
          have hm := Rat.mul_nonneg (show 0 ≤ ((2 ^ k.val : Nat) : Rat) - ((2 ^ d : Nat) : Rat) by grind) (show 0 ≤ m by grind)
          grind
        have hgb_zero : fsum (2 ^ K) gb = 0 := by
          rw [fsum_congr (2 ^ K) gb (fun _ => 0)]
          · exact fsum_zero _
          · intro t; dsimp only [gb]
            have hle : g t ≤ yk := by have := hg1 t; grind
            simp only [hle, ↓reduceIte]
        rw [hgb_zero] at hcz; grind
    have hm_split := Rat.mul_nonneg (show 0 ≤ 2 * yk by grind)
      (show 0 ≤ (fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gs t) then (1 : Rat) else 0) +
        fsum (2 ^ K) (fun t => if yk < rabs (normOp K c gb t) then (1 : Rat) else 0)) -
        fsum (2 ^ K) (fun t => if 2 * yk < rabs (normOp K c g t) then (1 : Rat) else 0) by grind)
    grind
  -- Step 3: Sum over `k < M`
  have hsum_layers := fsum_le M _ _ hlayer_split
  rw [fsum_add] at hsum_layers
  have hsmall_total : fsum M (fun k =>
      2 * fsum (2 ^ K) (fun t => if g t ≤ ((2 ^ k.val : Nat) : Rat) * m then
        (g t * g t) / (((2 ^ k.val : Nat) : Rat) * m) else 0)) ≤
      4 * fsum (2 ^ K) g := by
    rw [fsum_mul_left, fsum_swap M (2 ^ K)]
    have h1 : fsum (2 ^ K) (fun t => fsum M (fun k =>
        if g t ≤ ((2 ^ k.val : Nat) : Rat) * m then
          (g t * g t) / (((2 ^ k.val : Nat) : Rat) * m) else 0)) ≤
        fsum (2 ^ K) (fun t => 2 * g t) := by
      apply fsum_le; intro t
      exact sum_small_layer_le M m (g t) hm_pos (hg0 t)
    rw [fsum_mul_left] at h1; grind
  have hbig_total : fsum M (fun k => if k.val < d then 8 * fsum (2 ^ K) g else 0) =
      8 * (d : Rat) * fsum (2 ^ K) g := by
    dsimp only [M]
    rw [fsum_add_split d K]
    have hleft : fsum d (fun i : Fin d => if i.val < d then 8 * fsum (2 ^ K) g else 0) =
        (d : Rat) * (8 * fsum (2 ^ K) g) := by
      rw [fsum_congr d _ (fun _ => 8 * fsum (2 ^ K) g) (fun i => by simp [i.isLt]), fsum_const]
    have hright : fsum K (fun r : Fin K => if d + r.val < d then 8 * fsum (2 ^ K) g else 0) = 0 := by
      rw [fsum_congr K _ (fun _ => 0) (fun r => by
        have hnot : ¬ (d + r.val < d) := by omega
        simp only [hnot, ↓reduceIte]), fsum_zero]
    rw [hleft, hright]; grind
  grind

/-- Helper: a nonnegative sum that equals `0` vanishes at every index. -/
theorem fsum_eq_zero_of_nonneg (N : Nat) (f : Fin N → Rat) (hf : ∀ i, 0 ≤ f i)
    (hsum : fsum N f = 0) : ∀ i, f i = 0 := by
  induction N with
  | zero => intro i; exact Fin.elim0 i
  | succ N ih =>
    simp only [fsum] at hsum
    have hpre_nn : 0 ≤ fsum N (fun i => f i.castSucc) := fsum_nonneg _ _ (fun i => hf i.castSucc)
    have hlast_nn : 0 ≤ f (Fin.last N) := hf (Fin.last N)
    have hpre0 : fsum N (fun i => f i.castSucc) = 0 := by grind
    have hlast0 : f (Fin.last N) = 0 := by grind
    intro i
    cases i using Fin.lastCases with
    | last => exact hlast0
    | cast j => exact ih (fun k => f k.castSucc) (fun k => hf k.castSucc) hpre0 j

/-- Helper: each entry of a nonnegative function is `≤` its total sum. -/
theorem le_fsum_of_nonneg (N : Nat) (f : Fin N → Rat) (hf : ∀ i, 0 ≤ f i) (i : Fin N) :
    f i ≤ fsum N f := by
  rw [← fsum_single N i (f i)]
  apply fsum_le; intro j
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact Rat.le_refl
  · simp only [h, ↓reduceIte]; exact hf j

/-- Causal multiscale discrepancy operator `(∑_{j<K} c_j (P_j u - Phat_j u))_t(a)`. -/
def causalOpVec (K n : Nat) (c : Fin K → Rat) (x0 : Fin n → Rat)
    (u : Fin (2 ^ K) → Fin n → Rat) (t : Fin (2 ^ K)) (a : Fin n) : Rat :=
  fsum K (fun j => c j *
    (blockAvgVec K j.val n (by omega) u t a - predPastVec K j.val n (by omega) x0 u t a))

/-- **Lemma 4 (Pure-`Rat` dyadic multiscale information bound, `|c_j| ≤ 1`)**:
    For any `x0 ∈ Δ_n`, any trajectory `u : Fin (2^K) → Δ_n`, and any `|c_j| ≤ 1`,
    `∑_t ‖∑_{j<K} c_j (P_j u - Phat_j u)_t‖_1 ≤ 2^K * (562 + 320 * dlog2Nat n)`. -/
theorem dyadic_info_bound (K n : Nat) (c : Fin K → Rat) (hc : ∀ j, rabs (c j) ≤ 1)
    (x0 : Fin n → Rat) (hx0 : isDist n x0)
    (u : Fin (2 ^ K) → Fin n → Rat) (hu : ∀ t, isDist n (u t)) :
    fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n c x0 u t a))) ≤
    ((2 ^ K : Nat) : Rat) * (562 + 320 * (dlog2Nat n : Rat)) := by
  -- Step 1: Split `causalOpVec` into cyclic part `cyclicOp` + initial-block boundary correction
  have hpt : ∀ (t : Fin (2 ^ K)) (a : Fin n),
      rabs (causalOpVec K n c x0 u t a) ≤
      40 * rabs (normOp K c (fun s => u s a) t) +
      fsum K (fun j =>
        if t.val < 2 ^ j.val then
          shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
        else 0) := by
    intro t a
    have hdecomp : causalOpVec K n c x0 u t a =
        cyclicOp K c (fun s => u s a) t +
        fsum K (fun j =>
          if t.val < 2 ^ j.val then
            c j * (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a)
          else 0) := by
      unfold causalOpVec cyclicOp
      rw [← fsum_add]
      apply fsum_congr; intro j
      unfold blockAvgVec predPastVec predPast
      by_cases hlt : t.val < 2 ^ j.val
      · simp only [hlt, ↓reduceIte]; grind
      · simp only [hlt, ↓reduceIte]; grind
    rw [hdecomp]
    have h1 := rabs_add (cyclicOp K c (fun s => u s a) t)
      (fsum K (fun j =>
        if t.val < 2 ^ j.val then
          c j * (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a)
        else 0))
    have hcyc : rabs (cyclicOp K c (fun s => u s a) t) = 40 * rabs (normOp K c (fun s => u s a) t) := by
      unfold normOp rabs
      by_cases h : cyclicOp K c (fun s => u s a) t < 0
      · have hd : cyclicOp K c (fun s => u s a) t / 40 < 0 := by grind
        simp only [h, hd, ↓reduceIte]; grind
      · have hd : ¬ (cyclicOp K c (fun s => u s a) t / 40 < 0) := by grind
        simp only [h, hd, ↓reduceIte]; grind
    have hbdry : rabs (fsum K (fun j =>
          if t.val < 2 ^ j.val then
            c j * (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a)
          else 0)) ≤
        fsum K (fun j =>
          if t.val < 2 ^ j.val then
            shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
          else 0) := by
      have htri := rabs_fsum_le K (fun j =>
          if t.val < 2 ^ j.val then
            c j * (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a)
          else 0)
      have hle : fsum K (fun j => rabs (if t.val < 2 ^ j.val then
            c j * (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a)
          else 0)) ≤
          fsum K (fun j => if t.val < 2 ^ j.val then
            shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
          else 0) := by
        apply fsum_le; intro j
        by_cases hlt : t.val < 2 ^ j.val
        · simp only [hlt, ↓reduceIte]
          rw [rabs_mul]
          have hsh_nn : 0 ≤ shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t :=
            blockAvg_nonneg K j.val (by omega) (fun s => u s a) (fun s => (hu s).1 a) _
          have hx_nn : 0 ≤ x0 a := hx0.1 a
          have hdiff : rabs (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a) ≤
              shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a := by
            unfold rabs; split <;> grind
          have hcj := hc j
          have hm := Rat.mul_nonneg (show 0 ≤ 1 - rabs (c j) by grind)
            (rabs_nonneg (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a))
          have hstep : rabs (c j) * rabs (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a) ≤
              rabs (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a) := by
            generalize rabs (c j) = A at hm ⊢
            generalize rabs (shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t - x0 a) = B at hm ⊢
            grind
          exact Rat.le_trans hstep hdiff
        · simp only [hlt, ↓reduceIte, rabs]; decide
      grind
    grind
  have hsplit : fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n c x0 u t a))) ≤
      40 * fsum n (fun a => fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t))) +
      fsum K (fun j => fsum (2 ^ K) (fun t =>
        if t.val < 2 ^ j.val then
          fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
        else 0)) := by
    have h1 : fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n c x0 u t a))) ≤
        fsum (2 ^ K) (fun t => fsum n (fun a =>
          40 * rabs (normOp K c (fun s => u s a) t) +
          fsum K (fun j =>
            if t.val < 2 ^ j.val then
              shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
            else 0))) := by
      apply fsum_le; intro t; apply fsum_le; intro a; exact hpt t a
    have hrew : fsum (2 ^ K) (fun t => fsum n (fun a =>
          40 * rabs (normOp K c (fun s => u s a) t) +
          fsum K (fun j =>
            if t.val < 2 ^ j.val then
              shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
            else 0))) =
        40 * fsum n (fun a => fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t))) +
        fsum K (fun j => fsum (2 ^ K) (fun t =>
          if t.val < 2 ^ j.val then
            fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
          else 0)) := by
      have hstep : ∀ t : Fin (2 ^ K),
          fsum n (fun a =>
            40 * rabs (normOp K c (fun s => u s a) t) +
            fsum K (fun j =>
              if t.val < 2 ^ j.val then
                shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a
              else 0)) =
          40 * fsum n (fun a => rabs (normOp K c (fun s => u s a) t)) +
          fsum K (fun j =>
            if t.val < 2 ^ j.val then
              fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
            else 0) := by
        intro t
        rw [fsum_add, fsum_mul_left, fsum_swap n K]
        congr 1
        apply fsum_congr; intro j
        by_cases hlt : t.val < 2 ^ j.val
        · simp only [hlt, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]; exact fsum_zero n
      rw [fsum_congr (2 ^ K) _ _ hstep, fsum_add, fsum_mul_left, fsum_swap (2 ^ K) n, fsum_swap (2 ^ K) K]
    rw [← hrew]; exact h1
  -- Step 2: Bound the boundary term by `2 * 2^K`
  have hbdry_total : fsum K (fun j => fsum (2 ^ K) (fun t =>
      if t.val < 2 ^ j.val then
        fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
      else 0)) ≤ 2 * ((2 ^ K : Nat) : Rat) := by
    have hj_eq : ∀ j : Fin K,
        fsum (2 ^ K) (fun t =>
          if t.val < 2 ^ j.val then
            fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
          else 0) = 2 * ((2 ^ j.val : Nat) : Rat) := by
      intro j
      have hinner : ∀ t : Fin (2 ^ K),
          (if t.val < 2 ^ j.val then
            fsum n (fun a => shiftPast K j.val (blockAvg K j.val (by omega) (fun s => u s a)) t + x0 a)
          else 0) = (if t.val < 2 ^ j.val then (2 : Rat) else 0) := by
        intro t
        by_cases hlt : t.val < 2 ^ j.val
        · simp only [hlt, ↓reduceIte]
          rw [fsum_add, hx0.2]
          have hdist := (blockAvgVec_isDist K j.val n (by omega) u hu (shiftPastIdx K j.val t)).2
          unfold shiftPast
          unfold blockAvgVec at hdist
          rw [hdist]; grind
        · simp only [hlt, ↓reduceIte]
      rw [fsum_congr (2 ^ K) _ _ hinner]
      have hpow_le : 2 ^ j.val ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      have hsplit_K : 2 ^ K = 2 ^ j.val + (2 ^ K - 2 ^ j.val) := by omega
      rw [fsum_cast hsplit_K _ (fun t : Fin (2 ^ j.val + (2 ^ K - 2 ^ j.val)) =>
        if t.val < 2 ^ j.val then (2 : Rat) else 0) (fun _ _ _ => rfl)]
      rw [fsum_add_split (2 ^ j.val) (2 ^ K - 2 ^ j.val)]
      have hL : fsum (2 ^ j.val) (fun i : Fin (2 ^ j.val) => if i.val < 2 ^ j.val then (2 : Rat) else 0) =
          ((2 ^ j.val : Nat) : Rat) * 2 := by
        rw [fsum_congr _ _ (fun _ => 2) (fun i => by simp [i.isLt]), fsum_const]
      have hR : fsum (2 ^ K - 2 ^ j.val) (fun r => if 2 ^ j.val + r.val < 2 ^ j.val then (2 : Rat) else 0) = 0 := by
        rw [fsum_congr _ _ (fun _ => 0) (fun r => by
          have hnot : ¬ (2 ^ j.val + r.val < 2 ^ j.val) := by omega
          simp only [hnot, ↓reduceIte]), fsum_zero]
      rw [hL, hR]; grind
    rw [fsum_congr K _ _ hj_eq, fsum_mul_left]
    have hgeom := fsum_pow2_geom K
    grind
  -- Step 3: Bound the cyclic term via `normOp_l1_bound` + `dyadic_entropy_le`
  let p : Fin n → Rat := fun a => fsum (2 ^ K) (fun t => u t a) / ((2 ^ K : Nat) : Rat)
  have hp_dist : isDist n p := by
    constructor
    · intro a; exact rat_div_nonneg (fsum_nonneg _ _ (fun t => (hu t).1 a)) (pow2_pos_rat K)
    · have h1 : fsum n p = fsum n (fun a => fsum (2 ^ K) (fun t => u t a)) / ((2 ^ K : Nat) : Rat) := by
        dsimp only [p]
        have hm : ∀ a, fsum (2 ^ K) (fun t => u t a) / ((2 ^ K : Nat) : Rat) =
            fsum (2 ^ K) (fun t => u t a) * (1 / ((2 ^ K : Nat) : Rat)) := fun _ => by grind
        rw [fsum_congr n _ _ hm, fsum_mul_right]; grind
      rw [h1, fsum_swap n (2 ^ K)]
      rw [fsum_congr (2 ^ K) _ (fun _ => (1 : Rat)) (fun t => (hu t).2), fsum_const]
      have hne := pow2_ne_zero_rat K
      grind
  have hcyc_coord : ∀ a : Fin n,
      40 * fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t)) ≤
      ((2 ^ K : Nat) : Rat) * (240 * p a + 320 * (p a * (dlog2Rat (p a) : Rat))) := by
    intro a
    have hnn : 0 ≤ fsum (2 ^ K) (fun t => u t a) := fsum_nonneg _ _ (fun t => (hu t).1 a)
    by_cases hpos : 0 < fsum (2 ^ K) (fun t => u t a)
    · have hg1 : ∀ t, u t a ≤ 1 := fun t => by
        have hle := le_fsum_of_nonneg n (u t) (hu t).1 a
        rw [(hu t).2] at hle; exact hle
      have hl1 := normOp_l1_bound K c hc (fun s => u s a) (fun s => (hu s).1 a) hg1 hpos
      have hsum_eq : fsum (2 ^ K) (fun t => u t a) = ((2 ^ K : Nat) : Rat) * p a :=
        (mul_div_cancel_rat (pow2_ne_zero_rat K) _).symm
      change 40 * fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t)) ≤ _
      have hl1' : fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t)) ≤
          (6 + 8 * (dlog2Rat (p a) : Rat)) * (((2 ^ K : Nat) : Rat) * p a) := by
        rw [← hsum_eq]; exact hl1
      grind
    · have hzero_sum : fsum (2 ^ K) (fun t => u t a) = 0 := by grind
      have hzero_u : (fun s => u s a) = fun _ => (0 : Rat) :=
        funext (fsum_eq_zero_of_nonneg (2 ^ K) (fun s => u s a) (fun s => (hu s).1 a) hzero_sum)
      have hpa0 : p a = 0 := by dsimp only [p]; rw [hzero_sum]; grind
      have hV0 : fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t)) = 0 := by
        rw [hzero_u]
        rw [fsum_congr (2 ^ K) _ (fun _ => 0) (fun t => by rw [normOp_zero]; unfold rabs; decide), fsum_zero]
      rw [hV0, hpa0]; grind
  have hcyc_total :
      40 * fsum n (fun a => fsum (2 ^ K) (fun t => rabs (normOp K c (fun s => u s a) t))) ≤
      ((2 ^ K : Nat) : Rat) * (560 + 320 * (dlog2Nat n : Rat)) := by
    have h1 := fsum_le n _ _ hcyc_coord
    rw [fsum_mul_left, fsum_mul_left, fsum_add, fsum_mul_left, fsum_mul_left, hp_dist.2] at h1
    have hent := dyadic_entropy_le n p hp_dist
    have h2 := Rat.mul_nonneg (show 0 ≤ ((2 ^ K : Nat) : Rat) by have := pow2_pos_rat K; grind)
      (show 0 ≤ 320 * ((dlog2Nat n : Rat) + 1 - fsum n (fun a => p a * (dlog2Rat (p a) : Rat))) by grind)
    grind
  grind

/-- **Scaled Lemma 4**: for any `w : Fin K → Rat` with `|w_j| ≤ M` (`M ≥ 0`),
    `∑_t ‖∑_{j<K} w_j (P_j u - Phat_j u)_t‖_1 ≤ M * 2^K * (562 + 320 * dlog2Nat n)`. -/
theorem dyadic_info_bound_scaled (K n : Nat) (w : Fin K → Rat) (M : Rat)
    (hM : 0 ≤ M) (hw : ∀ j, rabs (w j) ≤ M)
    (x0 : Fin n → Rat) (hx0 : isDist n x0)
    (u : Fin (2 ^ K) → Fin n → Rat) (hu : ∀ t, isDist n (u t)) :
    fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n w x0 u t a))) ≤
    M * (((2 ^ K : Nat) : Rat) * (562 + 320 * (dlog2Nat n : Rat))) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hw0 : ∀ j, w j = 0 := fun j => by
      have h1 := hw j; unfold rabs at h1; split at h1 <;> grind
    have hzero : fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n w x0 u t a))) = 0 := by
      rw [fsum_congr (2 ^ K) _ (fun _ => 0)]
      · exact fsum_zero _
      · intro t
        rw [fsum_congr n _ (fun _ => 0)]
        · exact fsum_zero _
        · intro a
          unfold causalOpVec
          have hz : fsum K (fun j => w j * (blockAvgVec K j.val n (by omega) u t a -
              predPastVec K j.val n (by omega) x0 u t a)) = 0 := by
            rw [fsum_congr K _ (fun _ => 0) (fun j => by rw [hw0 j]; grind), fsum_zero]
          rw [hz]; unfold rabs; decide
    rw [hzero]; grind
  · have hMpos : 0 < M := by grind
    let c : Fin K → Rat := fun j => w j / M
    have hc : ∀ j, rabs (c j) ≤ 1 := by
      intro j
      dsimp only [c]
      have hrc : rabs (w j / M) = rabs (w j) / M := by
        unfold rabs
        by_cases h : w j < 0
        · have hd : w j / M < 0 := by
            have hp := Rat.mul_pos (show 0 < -w j by grind) (show 0 < 1 / M by
              by_cases h1 : 1 / M ≤ 0
              · have hm := Rat.mul_nonneg (show 0 ≤ -(1 / M) by grind) (show 0 ≤ M by grind)
                have heq : (-(1 / M)) * M = -1 := by grind
                grind
              · grind)
            have heq : (-w j) * (1 / M) = -(w j / M) := by grind
            grind
          simp only [h, hd, ↓reduceIte]; grind
        · have hd : ¬ (w j / M < 0) := by
            have hnn := rat_div_nonneg (show 0 ≤ w j by grind) hMpos
            grind
          simp only [h, hd, ↓reduceIte]
      rw [hrc]
      have hd := rat_div_nonneg (show 0 ≤ M - rabs (w j) by have := hw j; grind) hMpos
      have heq : (M - rabs (w j)) / M = 1 - rabs (w j) / M := by grind
      grind
    have hscale : fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n w x0 u t a))) =
        M * fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n c x0 u t a))) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro t
      rw [← fsum_mul_left]
      apply fsum_congr; intro a
      have hpt : causalOpVec K n w x0 u t a = M * causalOpVec K n c x0 u t a := by
        unfold causalOpVec
        rw [← fsum_mul_left]
        apply fsum_congr; intro j
        dsimp only [c]
        have hm := mul_div_cancel_rat hM0 (w j)
        grind
      rw [hpt, rabs_mul, rabs_of_nonneg hM]
    rw [hscale]
    have hbound := dyadic_info_bound K n c hc x0 hx0 u hu
    have hmul := Rat.mul_nonneg hM
      (show 0 ≤ ((2 ^ K : Nat) : Rat) * (562 + 320 * (dlog2Nat n : Rat)) -
        fsum (2 ^ K) (fun t => fsum n (fun a => rabs (causalOpVec K n c x0 u t a))) by grind)
    grind

end MultiscaleEquilibrium
