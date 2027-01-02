/-
MultiscaleEquilibrium/RankTwoAlgebra.lean — Pure-`Rat` rank-2 cancellation algebra
(Eq. (9) with explicit perturbation residuals), monotone rational square roots
(`sqrtRat`, `sqrtRatUp`), secant-concavity tangent interpolation (Lemma 5 without
calculus), and unimodal/telescoping positive-variation bounds for `Apos` and `Bpos`.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic
import MultiscaleEquilibrium.CoarserScale

namespace MultiscaleEquilibrium

/-! ### Part 1: Monotone pure-`Rat` square roots `sqrtRat` and `sqrtRatUp` -/

private theorem r2_natCast_nonneg_rat (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => grind
  | succ k ih =>
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    rw [this]; grind

private theorem r2_natCast_le_rat {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  have hk : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have h1 : ((m + k : Nat) : Rat) = (m : Rat) + (k : Rat) := by simp
  have h2 := r2_natCast_nonneg_rat k
  rw [h1]; grind

private theorem r2_intCast_le_rat {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hk : ∃ k : Nat, b = a + (k : Int) := ⟨(b - a).toNat, by omega⟩
  rcases hk with ⟨k, rfl⟩
  have h1 : ((a + (k : Int) : Int) : Rat) = (a : Rat) + (k : Rat) := by
    rw [Rat.intCast_add, Rat.intCast_natCast]
  have h2 := r2_natCast_nonneg_rat k
  rw [h1]; grind

theorem nat_sqrt_mono {m n : Nat} (h : m ≤ n) : Nat.sqrt m ≤ Nat.sqrt n := by
  if hle : Nat.sqrt m ≤ Nat.sqrt n then exact hle
  else
    have h1 : Nat.sqrt n + 1 ≤ Nat.sqrt m := by omega
    have h2 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ Nat.sqrt m * Nat.sqrt m :=
      Nat.mul_le_mul h1 h1
    have h3 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h4 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
    omega

theorem rat_floor_nonneg {x : Rat} (hx : 0 ≤ x) : 0 ≤ x.floor := by
  have h := Rat.lt_floor_add_one x
  have h1 : (0 : Rat) < ((x.floor + 1 : Int) : Rat) := by grind
  if hle : 0 ≤ x.floor then exact hle
  else
    have h2 : x.floor + 1 ≤ 0 := by omega
    have hr : ((x.floor + 1 : Int) : Rat) ≤ ((0 : Int) : Rat) := r2_intCast_le_rat h2
    grind

theorem rat_floor_mono {x y : Rat} (h : x ≤ y) : x.floor ≤ y.floor := by
  have h1 : ((x.floor : Int) : Rat) ≤ x := Rat.floor_le x
  have h2 : y < ((y.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one y
  if hle : x.floor ≤ y.floor then exact hle
  else
    have hge : y.floor + 1 ≤ x.floor := by omega
    have hr : ((y.floor + 1 : Int) : Rat) ≤ ((x.floor : Int) : Rat) := r2_intCast_le_rat hge
    grind

/-- Floor rational square root `⌊√(x D²)⌋ / D`. -/
def sqrtRat (x : Rat) (D : Nat) : Rat :=
  ((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) / (D : Rat)

/-- Ceiling rational square root `(⌊√(x D²)⌋ + 1) / D`. -/
def sqrtRatUp (x : Rat) (D : Nat) : Rat :=
  (((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat + 1 : Nat) : Rat)) / (D : Rat)

theorem sqrtRat_nonneg (x : Rat) (D : Nat) : 0 ≤ sqrtRat x D := by
  unfold sqrtRat
  by_cases hD : D = 0
  · subst hD; grind
  · exact rat_div_nonneg (r2_natCast_nonneg_rat _) (natCast_pos_rat (by omega))

theorem sqrtRatUp_nonneg (x : Rat) (D : Nat) : 0 ≤ sqrtRatUp x D := by
  unfold sqrtRatUp
  by_cases hD : D = 0
  · subst hD; grind
  · exact rat_div_nonneg (r2_natCast_nonneg_rat _) (natCast_pos_rat (by omega))

theorem sqrtRat_mono {x y : Rat} {D : Nat} (hxy : x ≤ y) (hD : 0 < D) :
    sqrtRat x D ≤ sqrtRat y D := by
  unfold sqrtRat
  have hDD : (0 : Rat) ≤ ((D * D : Nat) : Rat) := r2_natCast_nonneg_rat (D * D)
  have hmul : x * ((D * D : Nat) : Rat) ≤ y * ((D * D : Nat) : Rat) := by
    have := Rat.mul_nonneg (show 0 ≤ y - x by grind) hDD; grind
  have hfl : (x * ((D * D : Nat) : Rat)).floor ≤ (y * ((D * D : Nat) : Rat)).floor :=
    rat_floor_mono hmul
  have htn : (x * ((D * D : Nat) : Rat)).floor.toNat ≤ (y * ((D * D : Nat) : Rat)).floor.toNat := by
    omega
  have hsq : Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat ≤
             Nat.sqrt (y * ((D * D : Nat) : Rat)).floor.toNat := nat_sqrt_mono htn
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hnum : (0 : Rat) ≤ ((Nat.sqrt (y * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) -
      ((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) := by
    have := r2_natCast_le_rat hsq; grind
  have hd := rat_div_nonneg hnum hDpos
  generalize ((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) = A at hd ⊢
  generalize ((Nat.sqrt (y * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) = B at hd ⊢
  have heq : (B - A) / (D : Rat) = B / (D : Rat) - A / (D : Rat) := by grind
  grind

theorem sqrtRatUp_mono {x y : Rat} {D : Nat} (hxy : x ≤ y) (hD : 0 < D) :
    sqrtRatUp x D ≤ sqrtRatUp y D := by
  have hm := sqrtRat_mono hxy hD
  unfold sqrtRat at hm
  unfold sqrtRatUp
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have heq : ∀ k : Nat, (((k + 1 : Nat) : Rat)) / (D : Rat) = (k : Rat) / (D : Rat) + 1 / (D : Rat) := by
    intro k
    have h1 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp
    rw [h1]; grind
  rw [heq, heq]; grind

theorem sqrtRat_sq_le {x : Rat} {D : Nat} (hx : 0 ≤ x) (hD : 0 < D) :
    sqrtRat x D * sqrtRat x D ≤ x := by
  unfold sqrtRat
  let n := (x * ((D * D : Nat) : Rat)).floor.toNat
  let r := Nat.sqrt n
  have hDD : (0 : Rat) ≤ ((D * D : Nat) : Rat) := r2_natCast_nonneg_rat (D * D)
  have hfl0 : 0 ≤ (x * ((D * D : Nat) : Rat)).floor :=
    rat_floor_nonneg (Rat.mul_nonneg hx hDD)
  have hn_eq : ((n : Nat) : Rat) = ((x * ((D * D : Nat) : Rat)).floor : Rat) := by
    dsimp only [n]
    have h1 : ((x * ((D * D : Nat) : Rat)).floor.toNat : Int) = (x * ((D * D : Nat) : Rat)).floor := by
      omega
    rw [← Rat.intCast_natCast, h1]
  have hnat : r * r ≤ n := Nat.sqrt_le n
  have hrat : ((r : Nat) : Rat) * ((r : Nat) : Rat) ≤ x * ((D * D : Nat) : Rat) := by
    have h1 : ((r * r : Nat) : Rat) ≤ ((n : Nat) : Rat) := r2_natCast_le_rat hnat
    have h1' : ((r * r : Nat) : Rat) = ((r : Nat) : Rat) * ((r : Nat) : Rat) := by simp
    have h2 : ((x * ((D * D : Nat) : Rat)).floor : Rat) ≤ x * ((D * D : Nat) : Rat) :=
      Rat.floor_le _
    grind
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDD_pos : (0 : Rat) < ((D : Rat) * (D : Rat)) := Rat.mul_pos hDpos hDpos
  have hDne : (D : Rat) ≠ 0 := by grind
  have hDD_eq : ((D * D : Nat) : Rat) = (D : Rat) * (D : Rat) := by simp
  have hd := rat_div_nonneg (show 0 ≤ x * ((D : Rat) * (D : Rat)) - ((r : Nat) : Rat) * ((r : Nat) : Rat) by
    rw [← hDD_eq]; grind) hDD_pos
  generalize ((r : Nat) : Rat) = R at hd ⊢
  generalize (D : Rat) = Dr at hDne hDD_pos hd ⊢
  have heq : (x * (Dr * Dr) - R * R) / (Dr * Dr) = x - (R / Dr) * (R / Dr) := by grind
  grind

theorem sqrtRat_sq_err {x : Rat} {D : Nat} (hx : 0 ≤ x) (hD : 0 < D) :
    x - sqrtRat x D * sqrtRat x D ≤ (2 * sqrtRat x D + 1 / (D : Rat)) / (D : Rat) := by
  unfold sqrtRat
  let n := (x * ((D * D : Nat) : Rat)).floor.toNat
  let r := Nat.sqrt n
  have hDD : (0 : Rat) ≤ ((D * D : Nat) : Rat) := r2_natCast_nonneg_rat (D * D)
  have hfl0 : 0 ≤ (x * ((D * D : Nat) : Rat)).floor :=
    rat_floor_nonneg (Rat.mul_nonneg hx hDD)
  have hlt_fl : x * ((D * D : Nat) : Rat) < (((n + 1 : Nat) : Rat)) := by
    have h1 := Rat.lt_floor_add_one (x * ((D * D : Nat) : Rat))
    have h2 : ((n + 1 : Nat) : Int) = (x * ((D * D : Nat) : Rat)).floor + 1 := by
      dsimp only [n]; omega
    have h3 : (((n + 1 : Nat) : Rat)) = (((x * ((D * D : Nat) : Rat)).floor + 1 : Int) : Rat) := by
      rw [← Rat.intCast_natCast, h2]
    grind
  have hnat : n + 1 ≤ (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
  have hrat : x * ((D * D : Nat) : Rat) ≤ ((r : Nat) : Rat) * ((r : Nat) : Rat) +
      2 * ((r : Nat) : Rat) + 1 := by
    have h1 : (((n + 1 : Nat) : Rat)) ≤ (((r + 1) * (r + 1) : Nat) : Rat) := r2_natCast_le_rat hnat
    have h2 : (((r + 1) * (r + 1) : Nat) : Rat) =
        ((r : Nat) : Rat) * ((r : Nat) : Rat) + 2 * ((r : Nat) : Rat) + 1 := by
      simp [Rat.natCast_mul, Rat.natCast_add]; grind
    grind
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDD_pos : (0 : Rat) < ((D : Rat) * (D : Rat)) := Rat.mul_pos hDpos hDpos
  have hDne : (D : Rat) ≠ 0 := by grind
  have hDD_eq : ((D * D : Nat) : Rat) = (D : Rat) * (D : Rat) := by simp
  have hd := rat_div_nonneg (show 0 ≤ (((r : Nat) : Rat) * ((r : Nat) : Rat) +
      2 * ((r : Nat) : Rat) + 1) - x * ((D : Rat) * (D : Rat)) by rw [← hDD_eq]; grind) hDD_pos
  generalize ((r : Nat) : Rat) = R at hd ⊢
  generalize (D : Rat) = Dr at hDne hDD_pos hd ⊢
  have heq : (R * R + 2 * R + 1 - x * (Dr * Dr)) / (Dr * Dr) =
      (2 * (R / Dr) + 1 / Dr) / Dr - (x - (R / Dr) * (R / Dr)) := by grind
  grind

theorem sqrtRat_le_bound {x M : Rat} {D : Nat} (hx : 0 ≤ x) (hM : 0 ≤ M) (hxM : x ≤ M * M)
    (hD : 0 < D) : sqrtRat x D ≤ M := by
  have hsq := sqrtRat_sq_le hx hD
  have hr0 := sqrtRat_nonneg x D
  if hle : sqrtRat x D ≤ M then exact hle
  else
    have hgt : M < sqrtRat x D := by grind
    have hp := Rat.mul_pos (show 0 < sqrtRat x D - M by grind) (show 0 < sqrtRat x D + M by grind)
    grind

theorem sqrtRatUp_eq_add (x : Rat) {D : Nat} (hD : 0 < D) :
    sqrtRatUp x D = sqrtRat x D + 1 / (D : Rat) := by
  unfold sqrtRatUp sqrtRat
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have h1 : (((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat + 1 : Nat) : Rat)) =
      ((Nat.sqrt (x * ((D * D : Nat) : Rat)).floor.toNat : Nat) : Rat) + 1 := by simp
  rw [h1]; grind

theorem sqrtRatUp_sq_ge {x : Rat} {D : Nat} (hx : 0 ≤ x) (hD : 0 < D) :
    x ≤ sqrtRatUp x D * sqrtRatUp x D := by
  rw [sqrtRatUp_eq_add x hD]
  have herr := sqrtRat_sq_err hx hD
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have heq : (sqrtRat x D + 1 / (D : Rat)) * (sqrtRat x D + 1 / (D : Rat)) =
      sqrtRat x D * sqrtRat x D + (2 * sqrtRat x D + 1 / (D : Rat)) / (D : Rat) := by grind
  grind

theorem sqrtRatUp_sq_err {x : Rat} {D : Nat} (hx : 0 ≤ x) (hD : 0 < D) :
    sqrtRatUp x D * sqrtRatUp x D - x ≤ (2 * sqrtRat x D + 1 / (D : Rat)) / (D : Rat) := by
  rw [sqrtRatUp_eq_add x hD]
  have hsq := sqrtRat_sq_le hx hD
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have heq : (sqrtRat x D + 1 / (D : Rat)) * (sqrtRat x D + 1 / (D : Rat)) =
      sqrtRat x D * sqrtRat x D + (2 * sqrtRat x D + 1 / (D : Rat)) / (D : Rat) := by grind
  grind

/-! ### Part 2: Pure-`Rat` Rank-2 Cancellation Algebra (Eq. (9) + Perturbation) -/

/-- Auxiliary max on `Rat`. -/
def rmax (a b : Rat) : Rat := if a ≤ b then b else a

theorem rmax_sub_eq_posPart (h d : Rat) : 1 - rmax h d = (1 - h) - posPart (d - h) := by
  unfold rmax posPart
  split <;> split <;> grind

theorem rmax_le_one {h d : Rat} (hh : h ≤ 1) (hd : d ≤ 1) : rmax h d ≤ 1 := by
  unfold rmax; split <;> grind

theorem rmax_mono_left {h₁ h₂ d : Rat} (hh : h₁ ≤ h₂) : rmax h₁ d ≤ rmax h₂ d := by
  unfold rmax; split <;> split <;> grind

/-- Split `fsum (s + 1)` into index `0` plus `fsum s` over `Fin.succ`. -/
theorem fsum_succ_zero (s : Nat) (f : Fin (s + 1) → Rat) :
    fsum (s + 1) f = f 0 + fsum s (fun j => f j.succ) := by
  induction s with
  | zero =>
    simp only [fsum]
    have h0 : Fin.last 0 = (0 : Fin 1) := by apply Fin.ext; rfl
    rw [h0]; grind
  | succ s ih =>
    rw [fsum, ih (fun i => f i.castSucc)]
    have hcast0 : (0 : Fin (s + 1)).castSucc = (0 : Fin (s + 2)) := by
      apply Fin.ext; rfl
    rw [hcast0, fsum]
    have hlast : (Fin.last s).succ = Fin.last (s + 1) := by apply Fin.ext; simp [Fin.last]
    have hcs : ∀ j : Fin s, j.castSucc.succ = j.succ.castSucc := fun j => by apply Fin.ext; rfl
    rw [hlast, fsum_congr s (fun j => f j.succ.castSucc) (fun j => f j.castSucc.succ)
      (fun j => by rw [hcs j])]
    grind

/-- Stream weights `λ_0 = b`, `λ_{j+1} = b k_j² q_j` for the rank-2 family. -/
def rank2Lam {s : Nat} (b : Rat) (k q : Fin s → Rat) (i : Fin (s + 1)) : Rat :=
  Fin.cases b (fun j => b * k j * k j * q j) i

theorem rank2Lam_zero {s : Nat} (b : Rat) (k q : Fin s → Rat) :
    rank2Lam b k q 0 = b := rfl

theorem rank2Lam_succ {s : Nat} (b : Rat) (k q : Fin s → Rat) (j : Fin s) :
    rank2Lam b k q j.succ = b * k j * k j * q j := rfl

theorem rank2Lam_isDist {s : Nat} (b : Rat) (k q : Fin s → Rat)
    (hb : 0 ≤ b) (hq : ∀ j, 0 ≤ q j)
    (hsum : b * (1 + fsum s (fun j => k j * k j * q j)) = 1) :
    isDist (s + 1) (rank2Lam b k q) := by
  constructor
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact hb
    · intro j
      rw [rank2Lam_succ]
      have hk2 : 0 ≤ k j * k j := by
        by_cases h : 0 ≤ k j
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (show 0 ≤ -k j by grind) (show 0 ≤ -k j by grind); grind
      have h1 := Rat.mul_nonneg hb hk2
      have h2 := Rat.mul_nonneg h1 (hq j)
      grind
  · rw [fsum_succ_zero, rank2Lam_zero]
    have hs : fsum s (fun j => rank2Lam b k q j.succ) =
        b * fsum s (fun j => k j * k j * q j) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro j; rw [rank2Lam_succ]; grind
    rw [hs]; grind

/-- Pure-`Rat` rank-2 cumulative weight matrix `W = D^{-1/2} S D^{1/2}` parameterized
    by `z_i = x_i / √q_i` so every `√q_i` cancels identically. -/
def rank2W {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat)
    (i c : Fin (s + 1)) : Rat :=
  Fin.cases
    (Fin.cases w (fun j => k j * q j * z j) c)
    (fun i' => Fin.cases ((1 - rmax h (d i')) * z i' / k i')
                         (fun j => (k j * q j / (k i' * u)) * z i' * z j) c)
    i

theorem rank2W_00 {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat) :
    rank2W k q d u h w z 0 0 = w := rfl

theorem rank2W_0j {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat) (j : Fin s) :
    rank2W k q d u h w z 0 j.succ = k j * q j * z j := rfl

theorem rank2W_i0 {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat) (i : Fin s) :
    rank2W k q d u h w z i.succ 0 = (1 - rmax h (d i)) * z i / k i := rfl

theorem rank2W_ij {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat) (i j : Fin s) :
    rank2W k q d u h w z i.succ j.succ = (k j * q j / (k i * u)) * z i * z j := rfl

theorem rank2W_zero {s : Nat} (k q d : Fin s → Rat) (u h : Rat) (i c : Fin (s + 1)) :
    rank2W k q d u h 0 (fun _ => 0) i c = 0 := by
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ c
  · rfl
  · intro j; rw [rank2W_0j]; grind
  · intro i'; rw [rank2W_i0]; grind
  · intro i' j; rw [rank2W_ij]; grind

theorem rank2W_nonneg {s : Nat} (k q d : Fin s → Rat) (u h w : Rat) (z : Fin s → Rat)
    (hk : ∀ i, 0 < k i) (hq : ∀ j, 0 ≤ q j) (hu : 0 < u)
    (hh1 : h ≤ 1) (hd1 : ∀ i, d i ≤ 1) (hw : 0 ≤ w) (hz : ∀ i, 0 ≤ z i)
    (i c : Fin (s + 1)) : 0 ≤ rank2W k q d u h w z i c := by
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ c
    · exact hw
    · intro j; rw [rank2W_0j]
      exact Rat.mul_nonneg (Rat.mul_nonneg (by have := hk j; grind) (hq j)) (hz j)
  · intro i'
    refine Fin.cases ?_ ?_ c
    · rw [rank2W_i0]
      have h1 : 0 ≤ 1 - rmax h (d i') := by have := rmax_le_one hh1 (hd1 i'); grind
      exact rat_div_nonneg (Rat.mul_nonneg h1 (hz i')) (hk i')
    · intro j; rw [rank2W_ij]
      have h1 : 0 ≤ k j * q j / (k i' * u) :=
        rat_div_nonneg (Rat.mul_nonneg (by have := hk j; grind) (hq j)) (Rat.mul_pos (hk i') hu)
      exact Rat.mul_nonneg (Rat.mul_nonneg h1 (hz i')) (hz j)

/-- **One-shot entrywise monotonicity of `rank2W`**:
    whenever `u` weakly decreases (`0 < u₂ ≤ u₁`), `h` weakly decreases (`h₂ ≤ h₁ ≤ 1`),
    `w` weakly increases (`w₁ ≤ w₂`), and every `z_i` weakly increases (`0 ≤ z₁ i ≤ z₂ i`),
    `rank2W` increases entrywise! -/
theorem rank2W_mono {s : Nat} (k q d : Fin s → Rat)
    (u₁ h₁ w₁ : Rat) (z₁ : Fin s → Rat) (u₂ h₂ w₂ : Rat) (z₂ : Fin s → Rat)
    (hk : ∀ i, 0 < k i) (hq : ∀ j, 0 ≤ q j)
    (hu₂ : 0 < u₂) (hu_le : u₂ ≤ u₁)
    (hh₁ : h₁ ≤ 1) (hh_le : h₂ ≤ h₁) (hd₁ : ∀ i, d i ≤ 1)
    (hw_le : w₁ ≤ w₂) (hz₁ : ∀ i, 0 ≤ z₁ i) (hz_le : ∀ i, z₁ i ≤ z₂ i)
    (i c : Fin (s + 1)) :
    rank2W k q d u₁ h₁ w₁ z₁ i c ≤ rank2W k q d u₂ h₂ w₂ z₂ i c := by
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ c
    · exact hw_le
    · intro j; rw [rank2W_0j, rank2W_0j]
      have hkq : 0 ≤ k j * q j := Rat.mul_nonneg (by have := hk j; grind) (hq j)
      have := Rat.mul_nonneg hkq (show 0 ≤ z₂ j - z₁ j by have := hz_le j; grind)
      grind
  · intro i'
    refine Fin.cases ?_ ?_ c
    · rw [rank2W_i0, rank2W_i0]
      have hrm : rmax h₂ (d i') ≤ rmax h₁ (d i') := rmax_mono_left hh_le
      have h1_nonneg : 0 ≤ 1 - rmax h₁ (d i') := by have := rmax_le_one hh₁ (hd₁ i'); grind
      have hnum : (1 - rmax h₁ (d i')) * z₁ i' ≤ (1 - rmax h₂ (d i')) * z₂ i' := by
        have a := Rat.mul_nonneg (show 0 ≤ (1 - rmax h₂ (d i')) - (1 - rmax h₁ (d i')) by grind) (hz₁ i')
        have b := Rat.mul_nonneg (show 0 ≤ 1 - rmax h₂ (d i') by grind) (show 0 ≤ z₂ i' - z₁ i' by have := hz_le i'; grind)
        grind
      have hd := rat_div_nonneg (show 0 ≤ (1 - rmax h₂ (d i')) * z₂ i' - (1 - rmax h₁ (d i')) * z₁ i' by grind) (hk i')
      have hkne : k i' ≠ 0 := by have := hk i'; grind
      generalize (1 - rmax h₁ (d i')) * z₁ i' = A at hd ⊢
      generalize (1 - rmax h₂ (d i')) * z₂ i' = B at hd ⊢
      have heq : (B - A) / k i' = B / k i' - A / k i' := by grind
      grind
    · intro j; rw [rank2W_ij, rank2W_ij]
      have hu₁ : 0 < u₁ := by grind
      have hkq : 0 ≤ k j * q j := Rat.mul_nonneg (by have := hk j; grind) (hq j)
      have hzprod : z₁ i' * z₁ j ≤ z₂ i' * z₂ j := by
        have a := Rat.mul_nonneg (show 0 ≤ z₂ i' - z₁ i' by have := hz_le i'; grind) (hz₁ j)
        have b := Rat.mul_nonneg (show 0 ≤ z₂ i' by have := hz₁ i'; have := hz_le i'; grind)
          (show 0 ≤ z₂ j - z₁ j by have := hz_le j; grind)
        grind
      have h1pos : 0 < k i' * u₁ := Rat.mul_pos (hk i') hu₁
      have h2pos : 0 < k i' * u₂ := Rat.mul_pos (hk i') hu₂
      have h1ne : k i' * u₁ ≠ 0 := by grind
      have h2ne : k i' * u₂ ≠ 0 := by grind
      have hinv : (1 : Rat) / (k i' * u₁) ≤ 1 / (k i' * u₂) := by
        have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ k i' by have := hk i'; grind)
          (show 0 ≤ u₁ - u₂ by grind)) (Rat.mul_pos h1pos h2pos)
        have heq : k i' * (u₁ - u₂) / ((k i' * u₁) * (k i' * u₂)) =
            1 / (k i' * u₂) - 1 / (k i' * u₁) := by grind
        grind
      have hcoef1 : 0 ≤ k j * q j / (k i' * u₁) := rat_div_nonneg hkq h1pos
      have hcoef_le : k j * q j / (k i' * u₁) ≤ k j * q j / (k i' * u₂) := by
        have hm := Rat.mul_nonneg hkq (show 0 ≤ 1 / (k i' * u₂) - 1 / (k i' * u₁) by grind)
        grind
      have ha := Rat.mul_nonneg (show 0 ≤ k j * q j / (k i' * u₂) - k j * q j / (k i' * u₁) by grind)
        (Rat.mul_nonneg (hz₁ i') (hz₁ j))
      have hb := Rat.mul_nonneg (show 0 ≤ k j * q j / (k i' * u₂) by grind)
        (show 0 ≤ z₂ i' * z₂ j - z₁ i' * z₁ j by grind)
      grind

/-- Exact row-stochasticity at the terminal state `h = 0, u = 1/2, w = a, z = 1`. -/
theorem rank2W_row_stochastic_end {s : Nat} (k q d : Fin s → Rat) (a : Rat)
    (hk_ne : ∀ i, k i ≠ 0) (hd0 : ∀ i, 0 ≤ d i)
    (hk_eq : ∀ i, k i = 3 - 2 * a - d i)
    (hsum : fsum s (fun j => k j * q j) = 1 - a)
    (i : Fin (s + 1)) :
    fsum (s + 1) (fun c => rank2W k q d (1 / 2) 0 a (fun _ => 1) i c) = 1 := by
  rw [fsum_succ_zero]
  refine Fin.cases ?_ ?_ i
  · rw [rank2W_00]
    have h1 : fsum s (fun j => rank2W k q d (1 / 2) 0 a (fun _ => 1) 0 j.succ) = 1 - a := by
      rw [← hsum]; apply fsum_congr; intro j; rw [rank2W_0j]; grind
    rw [h1]; grind
  · intro i'
    rw [rank2W_i0]
    have hrm : rmax 0 (d i') = d i' := by unfold rmax; have := hd0 i'; split <;> grind
    rw [hrm]
    have h1 : fsum s (fun j => rank2W k q d (1 / 2) 0 a (fun _ => 1) i'.succ j.succ) =
        2 * (1 - a) / k i' := by
      have hcon : fsum s (fun j => rank2W k q d (1 / 2) 0 a (fun _ => 1) i'.succ j.succ) =
          (2 / k i') * fsum s (fun j => k j * q j) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j
        rw [rank2W_ij]; have := hk_ne i'; grind
      rw [hcon, hsum]; have := hk_ne i'; grind
    rw [h1, hk_eq i']
    have hne : 3 - 2 * a - d i' ≠ 0 := by have := hk_ne i'; have := hk_eq i'; grind
    grind

/-- **Central Pure-`Rat` Rank-2 Cancellation Identity (Perturbed Eq. (9))**:
    For ANY `u ≠ 0`, `k_i ≠ 0`, `h, w`, and `z : Fin s → Rat`, let
      `Sz := ∑_r q_r z_r²`,  `δ := u(1 - u) - Sz`,
      `w_err := (1 - h) u + (∑_r (d_r - h)_+ q_r z_r²) / u - w`.
    Then all four blocks of `Hmat (rank2Lam b k q) (rank2W k q d u h w z)` satisfy exact
    polynomial identities with zero square roots! -/
theorem Hmat_rank2W_00 {s : Nat} (b : Rat) (k q d : Fin s → Rat)
    (u h w : Rat) (z : Fin s → Rat) (hk_ne : ∀ i, k i ≠ 0) :
    Hmat (rank2Lam b k q) (rank2W k q d u h w z) 0 0 =
    b * (w * (1 - w) - fsum s (fun r => (1 - rmax h (d r)) * (1 - rmax h (d r)) * q r * z r * z r)) := by
  unfold Hmat
  rw [fsum_succ_zero, rank2Lam_zero, rank2W_00]
  have hs : fsum s (fun r => rank2Lam b k q r.succ *
        rank2W k q d u h w z r.succ 0 *
        rank2W k q d u h w z r.succ 0) =
      b * fsum s (fun r => (1 - rmax h (d r)) * (1 - rmax h (d r)) * q r * z r * z r) := by
    rw [← fsum_mul_left]; apply fsum_congr; intro r
    rw [rank2Lam_succ, rank2W_i0]
    have := hk_ne r; grind
  rw [hs]; grind

theorem Hmat_rank2W_0j {s : Nat} (b : Rat) (k q d : Fin s → Rat)
    (u h w : Rat) (z : Fin s → Rat) (hu : u ≠ 0) (hk_ne : ∀ i, k i ≠ 0) (j : Fin s) :
    let δ := u * (1 - u) - fsum s (fun r => q r * z r * z r)
    let w_err := (1 - h) * u + fsum s (fun r => posPart (d r - h) * q r * z r * z r) / u - w
    Hmat (rank2Lam b k q) (rank2W k q d u h w z) 0 j.succ =
    b * k j * q j * z j * (h + w_err + (1 - h) * δ / u) := by
  dsimp only []
  unfold Hmat
  rw [fsum_succ_zero, rank2Lam_zero, rank2W_00, rank2W_0j]
  have hs : fsum s (fun r => rank2Lam b k q r.succ *
        rank2W k q d u h w z r.succ 0 *
        rank2W k q d u h w z r.succ j.succ) =
      b * k j * q j * z j *
        (fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) / u) := by
    have hmul : b * k j * q j * z j *
        (fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) / u) =
        (b * k j * q j * z j / u) * fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) := by
      grind
    rw [hmul, ← fsum_mul_left]; apply fsum_congr; intro r
    rw [rank2Lam_succ, rank2W_i0, rank2W_ij]
    have := hk_ne r; grind
  rw [hs]
  have hSy : fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) =
      (1 - h) * fsum s (fun r => q r * z r * z r) -
      fsum s (fun r => posPart (d r - h) * q r * z r * z r) := by
    rw [← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro r
    rw [rmax_sub_eq_posPart]; grind
  rw [hSy]
  generalize fsum s (fun r => q r * z r * z r) = Sz
  generalize fsum s (fun r => posPart (d r - h) * q r * z r * z r) = Sp
  grind

theorem Hmat_rank2W_i0 {s : Nat} (b : Rat) (k q d : Fin s → Rat)
    (u h w : Rat) (z : Fin s → Rat) (hu : u ≠ 0) (hk_ne : ∀ i, k i ≠ 0) (i : Fin s) :
    let δ := u * (1 - u) - fsum s (fun r => q r * z r * z r)
    let w_err := (1 - h) * u + fsum s (fun r => posPart (d r - h) * q r * z r * z r) / u - w
    Hmat (rank2Lam b k q) (rank2W k q d u h w z) i.succ 0 =
    b * k i * q i * z i * (-posPart (d i - h) + w_err + (1 - h) * δ / u) := by
  dsimp only []
  unfold Hmat
  rw [fsum_succ_zero, rank2Lam_zero, rank2Lam_succ, rank2W_00, rank2W_0j, rank2W_i0]
  have hs : fsum s (fun r => rank2Lam b k q r.succ *
        rank2W k q d u h w z r.succ i.succ *
        rank2W k q d u h w z r.succ 0) =
      b * k i * q i * z i *
        (fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) / u) := by
    have hmul : b * k i * q i * z i *
        (fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) / u) =
        (b * k i * q i * z i / u) * fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) := by
      grind
    rw [hmul, ← fsum_mul_left]; apply fsum_congr; intro r
    rw [rank2Lam_succ, rank2W_i0, rank2W_ij]
    have := hk_ne r; grind
  rw [hs]
  have hSy : fsum s (fun r => (1 - rmax h (d r)) * q r * z r * z r) =
      (1 - h) * fsum s (fun r => q r * z r * z r) -
      fsum s (fun r => posPart (d r - h) * q r * z r * z r) := by
    rw [← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro r
    rw [rmax_sub_eq_posPart]; grind
  rw [hSy, rmax_sub_eq_posPart h (d i)]
  have hki := hk_ne i
  generalize fsum s (fun r => q r * z r * z r) = Sz
  generalize fsum s (fun r => posPart (d r - h) * q r * z r * z r) = Sp
  grind

theorem Hmat_rank2W_ij {s : Nat} (b : Rat) (k q d : Fin s → Rat)
    (u h w : Rat) (z : Fin s → Rat) (hu : u ≠ 0) (hk_ne : ∀ i, k i ≠ 0) (i j : Fin s) :
    let δ := u * (1 - u) - fsum s (fun r => q r * z r * z r)
    Hmat (rank2Lam b k q) (rank2W k q d u h w z) i.succ j.succ =
    b * k i * k j * q i * q j * z i * z j * (δ / (u * u)) := by
  dsimp only []
  unfold Hmat
  rw [fsum_succ_zero, rank2Lam_zero, rank2Lam_succ, rank2W_0j, rank2W_0j, rank2W_ij]
  have hs : fsum s (fun r => rank2Lam b k q r.succ *
        rank2W k q d u h w z r.succ i.succ *
        rank2W k q d u h w z r.succ j.succ) =
      (b * k i * k j * q i * q j * z i * z j / (u * u)) *
        fsum s (fun r => q r * z r * z r) := by
    rw [← fsum_mul_left]; apply fsum_congr; intro r
    rw [rank2Lam_succ, rank2W_ij, rank2W_ij]
    have := hk_ne r; grind
  rw [hs]
  have hki := hk_ne i
  generalize fsum s (fun r => q r * z r * z r) = Sz
  grind

/-! ### Part 3: Pure-`Rat` Secant-Concavity Tangent Ordering (Lemma 5 without calculus) -/

/-- Tangent intercept `J(h, u, h') = h³ (2u - 1) / (2 h')`. -/
def tangentJ (h u h' : Rat) : Rat :=
  h * h * h * (2 * u - 1) / (2 * h')

/-- Tangent slope `P(h, u, h') = u(1 - u) - J / h² = u(1 - u) - h(2u - 1)/(2 h')`. -/
def tangentP (h u h' : Rat) : Rat :=
  u * (1 - u) - h * (2 * u - 1) / (2 * h')

/-- Secant intercept `J_sec = h₁² h₂² (u₁ + u₂ - 1) (u₂ - u₁) / (h₂² - h₁²)`. -/
def secantJ (h₁ u₁ h₂ u₂ : Rat) : Rat :=
  h₁ * h₁ * (h₂ * h₂) * (u₁ + u₂ - 1) * (u₂ - u₁) / (h₂ * h₂ - h₁ * h₁)

/-- Secant slope `P_sec = (h₂² u₂(1-u₂) - h₁² u₁(1-u₁)) / (h₂² - h₁²)`. -/
def secantP (h₁ u₁ h₂ u₂ : Rat) : Rat :=
  (h₂ * h₂ * u₂ * (1 - u₂) - h₁ * h₁ * u₁ * (1 - u₁)) / (h₂ * h₂ - h₁ * h₁)

/-- **Pure-`Rat` Secant-Concavity Tangent Ordering**:
    From JUST `1/2 ≤ u₁ < u₂`, `0 < h₁ < h₂`, and `0 < h'₂ ≤ (h₂ - h₁)/(u₂ - u₁) ≤ h'₁`,
    we immediately obtain:
      `J(1) ≤ J_sec ≤ J(2)`  and  `P(2) ≤ P_sec ≤ P(1)`. -/
theorem secant_tangent_ordering {h₁ u₁ h'₁ h₂ u₂ h'₂ : Rat}
    (hu₁ : (1 : Rat) / 2 ≤ u₁) (hu_lt : u₁ < u₂)
    (hh₁ : 0 < h₁) (hh_lt : h₁ < h₂)
    (hh'₁ : 0 < h'₁) (hh'₂ : 0 < h'₂)
    (hconc_lo : h'₂ * (u₂ - u₁) ≤ h₂ - h₁)
    (hconc_hi : h₂ - h₁ ≤ h'₁ * (u₂ - u₁)) :
    tangentJ h₁ u₁ h'₁ ≤ secantJ h₁ u₁ h₂ u₂ ∧
    secantJ h₁ u₁ h₂ u₂ ≤ tangentJ h₂ u₂ h'₂ ∧
    tangentP h₂ u₂ h'₂ ≤ secantP h₁ u₁ h₂ u₂ ∧
    secantP h₁ u₁ h₂ u₂ ≤ tangentP h₁ u₁ h'₁ := by
  have hh2_pos : 0 < h₂ := by grind
  have hdiff_pos : 0 < h₂ * h₂ - h₁ * h₁ := by
    have := Rat.mul_pos (show 0 < h₂ - h₁ by grind) (show 0 < h₂ + h₁ by grind); grind
  have hdiff_ne : h₂ * h₂ - h₁ * h₁ ≠ 0 := by grind
  have hdu_pos : 0 < u₂ - u₁ := by grind
  have hJ1 : tangentJ h₁ u₁ h'₁ ≤ secantJ h₁ u₁ h₂ u₂ := by
    unfold tangentJ secantJ
    -- Multiply three trivial nonnegative inequalities:
    -- `h₁ (h₁ + h₂) ≤ 2 h₂²`, `0 ≤ 2 u₁ - 1 ≤ u₁ + u₂ - 1`, `0 ≤ h₂ - h₁ ≤ h'₁ (u₂ - u₁)`
    have m1 : h₁ * (h₁ + h₂) ≤ 2 * (h₂ * h₂) := by
      have a := Rat.mul_nonneg (show 0 ≤ h₂ - h₁ by grind) (show 0 ≤ 2 * h₂ + h₁ by grind); grind
    have m2 : 2 * u₁ - 1 ≤ u₁ + u₂ - 1 := by grind
    have hA : h₁ * (h₁ + h₂) * (2 * u₁ - 1) ≤ 2 * (h₂ * h₂) * (u₁ + u₂ - 1) := by
      have a := Rat.mul_nonneg (show 0 ≤ 2 * (h₂ * h₂) - h₁ * (h₁ + h₂) by grind) (show 0 ≤ 2 * u₁ - 1 by grind)
      have b := Rat.mul_nonneg (show 0 ≤ 2 * (h₂ * h₂) by have := Rat.mul_nonneg (by grind : 0 ≤ h₂) (by grind : 0 ≤ h₂); grind)
        (show 0 ≤ (u₁ + u₂ - 1) - (2 * u₁ - 1) by grind)
      grind
    have hB : h₁ * (h₁ + h₂) * (2 * u₁ - 1) * (h₂ - h₁) ≤
        2 * (h₂ * h₂) * (u₁ + u₂ - 1) * (h'₁ * (u₂ - u₁)) := by
      have a := Rat.mul_nonneg (show 0 ≤ 2 * (h₂ * h₂) * (u₁ + u₂ - 1) - h₁ * (h₁ + h₂) * (2 * u₁ - 1) by grind)
        (show 0 ≤ h₂ - h₁ by grind)
      have b := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2 * (h₂ * h₂) by have := Rat.mul_nonneg (by grind : 0 ≤ h₂) (by grind : 0 ≤ h₂); grind)
        (show 0 ≤ u₁ + u₂ - 1 by grind)) (show 0 ≤ h'₁ * (u₂ - u₁) - (h₂ - h₁) by grind)
      grind
    have hC := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₁ by grind) (show 0 ≤ h₁ by grind))
      (show 0 ≤ 2 * (h₂ * h₂) * (u₁ + u₂ - 1) * (h'₁ * (u₂ - u₁)) -
                h₁ * (h₁ + h₂) * (2 * u₁ - 1) * (h₂ - h₁) by grind)
    have hden : 0 < (2 * h'₁) * (h₂ * h₂ - h₁ * h₁) := Rat.mul_pos (by grind) hdiff_pos
    have hd := rat_div_nonneg hC hden
    have hh'1_ne : h'₁ ≠ 0 := by grind
    have heq : (h₁ * h₁ * (2 * (h₂ * h₂) * (u₁ + u₂ - 1) * (h'₁ * (u₂ - u₁)) -
                h₁ * (h₁ + h₂) * (2 * u₁ - 1) * (h₂ - h₁))) / ((2 * h'₁) * (h₂ * h₂ - h₁ * h₁)) =
        h₁ * h₁ * (h₂ * h₂) * (u₁ + u₂ - 1) * (u₂ - u₁) / (h₂ * h₂ - h₁ * h₁) -
        h₁ * h₁ * h₁ * (2 * u₁ - 1) / (2 * h'₁) := by grind
    grind
  have hJ2 : secantJ h₁ u₁ h₂ u₂ ≤ tangentJ h₂ u₂ h'₂ := by
    unfold tangentJ secantJ
    have m1 : 2 * (h₁ * h₁) ≤ h₂ * (h₁ + h₂) := by
      have a := Rat.mul_nonneg (show 0 ≤ h₂ - h₁ by grind) (show 0 ≤ h₂ + 2 * h₁ by grind); grind
    have hA : 2 * (h₁ * h₁) * (u₁ + u₂ - 1) ≤ h₂ * (h₁ + h₂) * (2 * u₂ - 1) := by
      have a := Rat.mul_nonneg (show 0 ≤ h₂ * (h₁ + h₂) - 2 * (h₁ * h₁) by grind) (show 0 ≤ u₁ + u₂ - 1 by grind)
      have b := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₁ + h₂ by grind))
        (show 0 ≤ (2 * u₂ - 1) - (u₁ + u₂ - 1) by grind)
      grind
    have hB : 2 * (h₁ * h₁) * (u₁ + u₂ - 1) * (h'₂ * (u₂ - u₁)) ≤
        h₂ * (h₁ + h₂) * (2 * u₂ - 1) * (h₂ - h₁) := by
      have a := Rat.mul_nonneg (show 0 ≤ h₂ * (h₁ + h₂) * (2 * u₂ - 1) - 2 * (h₁ * h₁) * (u₁ + u₂ - 1) by grind)
        (Rat.mul_nonneg (show 0 ≤ h'₂ by grind) (show 0 ≤ u₂ - u₁ by grind))
      have b := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₁ + h₂ by grind))
        (show 0 ≤ 2 * u₂ - 1 by grind)) (show 0 ≤ (h₂ - h₁) - h'₂ * (u₂ - u₁) by grind)
      grind
    have hC := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₂ by grind))
      (show 0 ≤ h₂ * (h₁ + h₂) * (2 * u₂ - 1) * (h₂ - h₁) -
                2 * (h₁ * h₁) * (u₁ + u₂ - 1) * (h'₂ * (u₂ - u₁)) by grind)
    have hden : 0 < (2 * h'₂) * (h₂ * h₂ - h₁ * h₁) := Rat.mul_pos (by grind) hdiff_pos
    have hd := rat_div_nonneg hC hden
    have hh'2_ne : h'₂ ≠ 0 := by grind
    have heq : (h₂ * h₂ * (h₂ * (h₁ + h₂) * (2 * u₂ - 1) * (h₂ - h₁) -
                2 * (h₁ * h₁) * (u₁ + u₂ - 1) * (h'₂ * (u₂ - u₁)))) / ((2 * h'₂) * (h₂ * h₂ - h₁ * h₁)) =
        h₂ * h₂ * h₂ * (2 * u₂ - 1) / (2 * h'₂) -
        h₁ * h₁ * (h₂ * h₂) * (u₁ + u₂ - 1) * (u₂ - u₁) / (h₂ * h₂ - h₁ * h₁) := by grind
    grind
  -- `P_sec = u₂(1 - u₂) - J_sec / h₂² = u₁(1 - u₁) - J_sec / h₁²`
  have hP2_id : secantP h₁ u₁ h₂ u₂ = u₂ * (1 - u₂) - secantJ h₁ u₁ h₂ u₂ / (h₂ * h₂) := by
    unfold secantP secantJ
    have h2ne : h₂ ≠ 0 := by grind
    grind
  have hP1_id : secantP h₁ u₁ h₂ u₂ = u₁ * (1 - u₁) - secantJ h₁ u₁ h₂ u₂ / (h₁ * h₁) := by
    unfold secantP secantJ
    have h1ne : h₁ ≠ 0 := by grind
    grind
  have hP2 : tangentP h₂ u₂ h'₂ ≤ secantP h₁ u₁ h₂ u₂ := by
    rw [hP2_id]
    have htp : tangentP h₂ u₂ h'₂ = u₂ * (1 - u₂) - tangentJ h₂ u₂ h'₂ / (h₂ * h₂) := by
      unfold tangentP tangentJ
      have h2ne : h₂ ≠ 0 := by grind
      have hh'2ne : h'₂ ≠ 0 := by grind
      grind
    rw [htp]
    have hh2_sq_pos : 0 < h₂ * h₂ := Rat.mul_pos hh2_pos hh2_pos
    have hd := rat_div_nonneg (show 0 ≤ tangentJ h₂ u₂ h'₂ - secantJ h₁ u₁ h₂ u₂ by grind) hh2_sq_pos
    have h2ne : h₂ * h₂ ≠ 0 := by grind
    generalize tangentJ h₂ u₂ h'₂ = T2 at hd ⊢
    generalize secantJ h₁ u₁ h₂ u₂ = S at hd ⊢
    have heq : (T2 - S) / (h₂ * h₂) = T2 / (h₂ * h₂) - S / (h₂ * h₂) := by grind
    grind
  have hP1 : secantP h₁ u₁ h₂ u₂ ≤ tangentP h₁ u₁ h'₁ := by
    rw [hP1_id]
    have htp : tangentP h₁ u₁ h'₁ = u₁ * (1 - u₁) - tangentJ h₁ u₁ h'₁ / (h₁ * h₁) := by
      unfold tangentP tangentJ
      have h1ne : h₁ ≠ 0 := by grind
      have hh'1ne : h'₁ ≠ 0 := by grind
      grind
    rw [htp]
    have hh1_sq_pos : 0 < h₁ * h₁ := Rat.mul_pos hh₁ hh₁
    have hd := rat_div_nonneg (show 0 ≤ secantJ h₁ u₁ h₂ u₂ - tangentJ h₁ u₁ h'₁ by grind) hh1_sq_pos
    have h1ne : h₁ * h₁ ≠ 0 := by grind
    generalize tangentJ h₁ u₁ h'₁ = T1 at hd ⊢
    generalize secantJ h₁ u₁ h₂ u₂ = S at hd ⊢
    have heq : (S - T1) / (h₁ * h₁) = S / (h₁ * h₁) - T1 / (h₁ * h₁) := by grind
    grind
  exact ⟨hJ1, hJ2, hP2, hP1⟩

/-- **Corollary (Lemma 5 monotonicity without calculus)**:
    If `J_prev ≤ secantJ h₁ u₁ h₂ u₂` and `P_next ≤ secantP h₁ u₁ h₂ u₂` (with `0 < h₁ < h₂`),
    then `Φ(h, u) := u(1 - u) - P_next - J_prev / h²` satisfies:
      1. `Φ(h₂, u₂) ≤ Φ(h₁, u₁)` (`x_i²` increases as `h` decreases), and
      2. `h₁² Φ(h₁, u₁) ≤ h₂² Φ(h₂, u₂)` (`h² x_i²` decreases as `h` decreases). -/
theorem tangent_interp_step {h₁ u₁ h₂ u₂ J_prev P_next : Rat}
    (hh₁ : 0 < h₁) (hh_lt : h₁ < h₂)
    (hJ : J_prev ≤ secantJ h₁ u₁ h₂ u₂)
    (hP : P_next ≤ secantP h₁ u₁ h₂ u₂) :
    u₂ * (1 - u₂) - P_next - J_prev / (h₂ * h₂) ≤ u₁ * (1 - u₁) - P_next - J_prev / (h₁ * h₁) ∧
    h₁ * h₁ * (u₁ * (1 - u₁) - P_next - J_prev / (h₁ * h₁)) ≤
    h₂ * h₂ * (u₂ * (1 - u₂) - P_next - J_prev / (h₂ * h₂)) := by
  have hh₂ : 0 < h₂ := by grind
  have hh1_sq : 0 < h₁ * h₁ := Rat.mul_pos hh₁ hh₁
  have hh2_sq : 0 < h₂ * h₂ := Rat.mul_pos hh₂ hh₂
  have h1ne : h₁ * h₁ ≠ 0 := by grind
  have h2ne : h₂ * h₂ ≠ 0 := by grind
  have hdiff_pos : 0 < h₂ * h₂ - h₁ * h₁ := by
    have := Rat.mul_pos (show 0 < h₂ - h₁ by grind) (show 0 < h₂ + h₁ by grind); grind
  have hdiff_ne : h₂ * h₂ - h₁ * h₁ ≠ 0 := by grind
  constructor
  · have hcoef_pos : 0 ≤ (h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂)) :=
      rat_div_nonneg (show 0 ≤ h₂ * h₂ - h₁ * h₁ by grind) (Rat.mul_pos hh1_sq hh2_sq)
    have hmul := Rat.mul_nonneg (show 0 ≤ secantJ h₁ u₁ h₂ u₂ - J_prev by grind) hcoef_pos
    have hsub : (h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂)) = 1 / (h₁ * h₁) - 1 / (h₂ * h₂) := by
      grind
    have hprod : secantJ h₁ u₁ h₂ u₂ * ((h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂))) =
        u₁ * (1 - u₁) - u₂ * (1 - u₂) := by
      unfold secantJ; grind
    have hexp : (secantJ h₁ u₁ h₂ u₂ - J_prev) * ((h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂))) =
        secantJ h₁ u₁ h₂ u₂ * ((h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂))) -
        J_prev * ((h₂ * h₂ - h₁ * h₁) / ((h₁ * h₁) * (h₂ * h₂))) := by grind
    rw [hexp, hprod, hsub] at hmul
    have hJdiv : J_prev * (1 / (h₁ * h₁) - 1 / (h₂ * h₂)) = J_prev / (h₁ * h₁) - J_prev / (h₂ * h₂) := by
      grind
    grind
  · have hmul := Rat.mul_nonneg (show 0 ≤ secantP h₁ u₁ h₂ u₂ - P_next by grind)
      (show 0 ≤ h₂ * h₂ - h₁ * h₁ by grind)
    have hprod : secantP h₁ u₁ h₂ u₂ * (h₂ * h₂ - h₁ * h₁) =
        h₂ * h₂ * u₂ * (1 - u₂) - h₁ * h₁ * u₁ * (1 - u₁) := by
      unfold secantP; grind
    have hexp : (secantP h₁ u₁ h₂ u₂ - P_next) * (h₂ * h₂ - h₁ * h₁) =
        secantP h₁ u₁ h₂ u₂ * (h₂ * h₂ - h₁ * h₁) - P_next * (h₂ * h₂ - h₁ * h₁) := by grind
    rw [hexp, hprod] at hmul
    have hcancel1 : h₁ * h₁ * (J_prev / (h₁ * h₁)) = J_prev := by grind
    have hcancel2 : h₂ * h₂ * (J_prev / (h₂ * h₂)) = J_prev := by grind
    grind

/-! ### Part 4: Discrete Schedule Prefix & Variation Telescoping Bounds -/

/-- Build step increments `B k = W (k+1) - W k` from a discrete path `W : Fin (K + 1) → ...`. -/
def pathIncrements {K m : Nat} (W : Fin (K + 1) → Fin m → Fin m → Rat) :
    Fin K → Fin m → Fin m → Rat :=
  fun j i c => W j.succ i c - W j.castSucc i c

theorem Wprefix_pathIncrements {K m : Nat} (W : Fin (K + 1) → Fin m → Fin m → Rat)
    (hW0 : ∀ i c, W ⟨0, by omega⟩ i c = 0)
    (k : Nat) (hk : k ≤ K) (i c : Fin m) :
    Wprefix (pathIncrements W) k hk i c = W ⟨k, by omega⟩ i c := by
  induction k with
  | zero =>
    unfold Wprefix; simp only [fsum]; exact (hW0 i c).symm
  | succ k ih =>
    unfold Wprefix; rw [fsum]
    have hprev : fsum k (fun j : Fin k => pathIncrements W ⟨j.castSucc.val, by omega⟩ i c) =
        Wprefix (pathIncrements W) k (by omega) i c := by
      unfold Wprefix; apply fsum_congr; intro j; rfl
    rw [hprev, ih (by omega)]
    unfold pathIncrements
    have hlt : k < K := by omega
    have hlast : (⟨(Fin.last k).val, by omega⟩ : Fin K) = ⟨k, hlt⟩ := by
      apply Fin.ext; simp [Fin.last]
    have hs : (⟨k, hlt⟩ : Fin K).succ = ⟨k + 1, by omega⟩ := by apply Fin.ext; rfl
    have hc : (⟨k, hlt⟩ : Fin K).castSucc = ⟨k, by omega⟩ := by apply Fin.ext; rfl
    rw [hlast, hs, hc]; grind

theorem Hdiff_pathIncrements {K m : Nat} (lam : Fin m → Rat)
    (W : Fin (K + 1) → Fin m → Fin m → Rat)
    (hW0 : ∀ i c, W ⟨0, by omega⟩ i c = 0) (j : Fin K) (b c : Fin m) :
    Hdiff lam (pathIncrements W) j b c =
    Hmat lam (W j.succ) b c - Hmat lam (W j.castSucc) b c := by
  unfold Hdiff
  have h1 : Wprefix (pathIncrements W) (j.val + 1) (by omega) = W j.succ := by
    funext i r
    have := Wprefix_pathIncrements W hW0 (j.val + 1) (by omega) i r
    have hs : (⟨j.val + 1, by omega⟩ : Fin (K + 1)) = j.succ := by apply Fin.ext; rfl
    rw [this, hs]
  have h2 : Wprefix (pathIncrements W) j.val (by omega) = W j.castSucc := by
    funext i r
    have := Wprefix_pathIncrements W hW0 j.val (by omega) i r
    have hc : (⟨j.val, by omega⟩ : Fin (K + 1)) = j.castSucc := by apply Fin.ext; rfl
    rw [this, hc]
  rw [h1, h2]

theorem posPart_triangle (x y : Rat) : posPart (x + y) ≤ posPart x + rabs y := by
  unfold posPart rabs
  split <;> split <;> split <;> grind

theorem posPart_approx_diff (a₁ a₂ b₁ b₂ e₁ e₂ : Rat)
    (h₁ : rabs (a₁ - b₁) ≤ e₁) (h₂ : rabs (a₂ - b₂) ≤ e₂) :
    posPart (a₂ - a₁) ≤ posPart (b₂ - b₁) + e₁ + e₂ := by
  have heq : a₂ - a₁ = (b₂ - b₁) + ((a₂ - b₂) + (b₁ - a₁)) := by grind
  rw [heq]
  have h1 := posPart_triangle (b₂ - b₁) ((a₂ - b₂) + (b₁ - a₁))
  have h2 := rabs_add (a₂ - b₂) (b₁ - a₁)
  have h3 : rabs (b₁ - a₁) = rabs (a₁ - b₁) := by unfold rabs; split <;> split <;> grind
  grind

/-- Positive variation of a nondecreasing sequence telescopes to `f K - f 0`. -/
theorem fsum_posPart_nondecreasing {K : Nat} (f : Fin (K + 1) → Rat)
    (hmono : ∀ j : Fin K, f j.castSucc ≤ f j.succ) :
    fsum K (fun j => posPart (f j.succ - f j.castSucc)) =
    f ⟨K, by omega⟩ - f ⟨0, by omega⟩ := by
  induction K with
  | zero => simp only [fsum]; grind
  | succ K ih =>
    rw [fsum]
    have hrec := ih (fun i => f i.castSucc) (fun j => by
      have := hmono j.castSucc
      have h1 : j.castSucc.castSucc = j.castSucc.castSucc := rfl
      have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
      rw [← h2]; exact this)
    have hcon : fsum K (fun j : Fin K => posPart (f j.castSucc.succ - f j.castSucc.castSucc)) =
        fsum K (fun j : Fin K => posPart (f j.succ.castSucc - f j.castSucc.castSucc)) := by
      apply fsum_congr; intro j
      have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
      rw [h2]
    rw [hcon, hrec]
    have hlast := hmono (Fin.last K)
    have hpp : posPart (f (Fin.last K).succ - f (Fin.last K).castSucc) =
        f (Fin.last K).succ - f (Fin.last K).castSucc := by
      unfold posPart; split <;> grind
    rw [hpp]
    have he1 : (⟨K, by omega⟩ : Fin (K + 1)).castSucc = (Fin.last K).castSucc := by
      apply Fin.ext; simp [Fin.last]
    have he2 : (Fin.last K).succ = ⟨K + 1, by omega⟩ := by
      apply Fin.ext; simp [Fin.last]
    have he0 : (⟨0, by omega⟩ : Fin (K + 1)).castSucc = ⟨0, by omega⟩ := by
      apply Fin.ext; rfl
    rw [he1, he2, he0]; grind

/-- Positive variation of a nonincreasing sequence is zero. -/
theorem fsum_posPart_nonincreasing {K : Nat} (f : Fin (K + 1) → Rat)
    (hanti : ∀ j : Fin K, f j.succ ≤ f j.castSucc) :
    fsum K (fun j => posPart (f j.succ - f j.castSucc)) = 0 := by
  have hz : ∀ j : Fin K, posPart (f j.succ - f j.castSucc) = 0 := by
    intro j; have := hanti j; unfold posPart; split <;> grind
  rw [fsum_congr K _ (fun _ => 0) hz, fsum_zero]

/-- Positive variation of a unimodal sequence (nondecreasing up to `p`, nonincreasing after `p`)
    equals `f p - f 0`! -/
theorem fsum_posPart_unimodal {K : Nat} (f : Fin (K + 1) → Rat) (p : Nat) (hp : p ≤ K)
    (hinc : ∀ j : Fin K, j.val < p → f j.castSucc ≤ f j.succ)
    (hdec : ∀ j : Fin K, p ≤ j.val → f j.succ ≤ f j.castSucc) :
    fsum K (fun j => posPart (f j.succ - f j.castSucc)) =
    f ⟨p, by omega⟩ - f ⟨0, by omega⟩ := by
  induction K with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; simp only [fsum]; grind
  | succ K ih =>
    by_cases hpeq : p = K + 1
    · subst hpeq
      exact fsum_posPart_nondecreasing f (fun j => hinc j (by omega))
    · have hpK : p ≤ K := by omega
      rw [fsum]
      have hlast : posPart (f (Fin.last K).succ - f (Fin.last K).castSucc) = 0 := by
        have := hdec (Fin.last K) (by simp [Fin.last]; omega)
        unfold posPart; split <;> grind
      rw [hlast]
      have hrec := ih (fun i => f i.castSucc) hpK
        (fun j hj => by
          have := hinc j.castSucc (by simp; omega)
          have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
          rw [← h2]; exact this)
        (fun j hj => by
          have := hdec j.castSucc (by simp; omega)
          have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
          rw [← h2]; exact this)
      have hcon : fsum K (fun j : Fin K => posPart (f j.castSucc.succ - f j.castSucc.castSucc)) =
          fsum K (fun j : Fin K => posPart (f j.succ.castSucc - f j.castSucc.castSucc)) := by
        apply fsum_congr; intro j
        have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
        rw [h2]
      rw [hcon, hrec]
      have hep : (⟨p, by omega⟩ : Fin (K + 1)).castSucc = ⟨p, by omega⟩ := by apply Fin.ext; rfl
      have he0 : (⟨0, by omega⟩ : Fin (K + 1)).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
      rw [hep, he0]; grind

end MultiscaleEquilibrium
