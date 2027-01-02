/-
MultiscaleEquilibrium/RankTwoCert.lean — Symbolic-`N` pure-`Rat` 19-segment discrete
certificate path and unconditional headline theorem:
  For EVERY finite symmetric two-player game `G : SymGame n` (`n > 0`), there is an
  explicit deterministic strategy `x ∈ Δ_n` with `regret G hn x ≤ 16656 / 100000 < 1 / 6`.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic
import MultiscaleEquilibrium.CoarserScale
import MultiscaleEquilibrium.Algorithm
import MultiscaleEquilibrium.RankTwoAlgebra
import MultiscaleEquilibrium.CertData

namespace MultiscaleEquilibrium

/-! ### Part 1: Pure-`Rat` helpers (`rmin`, exact `sqrtRat`, sum splitting, unimodal quadratic) -/

/-- Minimum on `Rat`. -/
def rmin (a b : Rat) : Rat := if a ≤ b then a else b

theorem rmin_le_left (a b : Rat) : rmin a b ≤ a := by
  unfold rmin; split <;> grind

theorem rmin_le_right (a b : Rat) : rmin a b ≤ b := by
  unfold rmin; split <;> grind

theorem rmin_mono_right {a b₁ b₂ : Rat} (h : b₁ ≤ b₂) : rmin a b₁ ≤ rmin a b₂ := by
  unfold rmin; split <;> split <;> grind

theorem rmin_eq_right {a b : Rat} (h : b ≤ a) : rmin a b = b := by
  unfold rmin; split <;> grind

theorem rmin_eq_left {a b : Rat} (h : a ≤ b) : rmin a b = a := by
  unfold rmin; split <;> grind

theorem nat_sqrt_mul_self (m : Nat) : Nat.sqrt (m * m) = m := by
  have hle : Nat.sqrt (m * m) * Nat.sqrt (m * m) ≤ m * m := Nat.sqrt_le (m * m)
  have hlt : m * m < (Nat.sqrt (m * m) + 1) * (Nat.sqrt (m * m) + 1) := Nat.lt_succ_sqrt (m * m)
  have h1 : Nat.sqrt (m * m) ≤ m := by
    if h : Nat.sqrt (m * m) ≤ m then exact h
    else
      have : (m + 1) * (m + 1) ≤ Nat.sqrt (m * m) * Nat.sqrt (m * m) :=
        Nat.mul_le_mul (by omega) (by omega)
      grind
  have h2 : m ≤ Nat.sqrt (m * m) := by
    if h : m ≤ Nat.sqrt (m * m) then exact h
    else
      have : (Nat.sqrt (m * m) + 1) * (Nat.sqrt (m * m) + 1) ≤ m * m :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  omega

/-- Exact rational square root when `b ∣ D`: `sqrtRat ((a/b)²) (b * k) = a / b`. -/
theorem sqrtRat_rat_sq (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    sqrtRat (((a : Rat) / (b : Rat)) * ((a : Rat) / (b : Rat))) (b * k) = (a : Rat) / (b : Rat) := by
  unfold sqrtRat
  have hb_pos : (0 : Rat) < (b : Rat) := natCast_pos_rat hb
  have hk_pos : (0 : Rat) < (k : Rat) := natCast_pos_rat hk
  have hb_ne : (b : Rat) ≠ 0 := by grind
  have hk_ne : (k : Rat) ≠ 0 := by grind
  have hprod : ((a : Rat) / (b : Rat)) * ((a : Rat) / (b : Rat)) * (((b * k) * (b * k) : Nat) : Rat) =
      (((a * k) * (a * k) : Nat) : Rat) := by
    simp only [Rat.natCast_mul]; grind
  rw [hprod]
  have hfl : ((((a * k) * (a * k) : Nat) : Rat)).floor = (((a * k) * (a * k) : Nat) : Int) := by
    have hcast : ((((a * k) * (a * k) : Nat) : Rat)) = ((((a * k) * (a * k) : Nat) : Int) : Rat) := by
      rw [Rat.intCast_natCast]
    rw [hcast, Rat.floor_intCast]
  rw [hfl]
  have htn : ((((a * k) * (a * k) : Nat) : Int)).toNat = (a * k) * (a * k) := by omega
  rw [htn, nat_sqrt_mul_self]
  simp only [Rat.natCast_mul]; grind

theorem sqrtRat_one {D : Nat} (hD : 0 < D) : sqrtRat 1 D = 1 := by
  have h := sqrtRat_rat_sq 1 1 D (by omega) hD
  have h1 : ((1 : Nat) : Rat) / ((1 : Nat) : Rat) = 1 := by grind
  have h2 : 1 * D = D := by omega
  rw [h1, h2] at h
  have h3 : (1 : Rat) * 1 = 1 := by grind
  rw [h3] at h
  exact h

/-- `sqrtRat_sq_err` simplified when `x ≤ 1`: `x - (sqrtRat x D)² ≤ 3 / D`. -/
theorem sqrtRat_sq_err_le_three {x : Rat} {D : Nat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD : 0 < D) :
    x - sqrtRat x D * sqrtRat x D ≤ 3 / (D : Rat) := by
  have herr := sqrtRat_sq_err hx0 hD
  have hle1 : sqrtRat x D ≤ 1 := sqrtRat_le_bound hx0 (by grind) (by grind) hD
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDge1 : (1 : Rat) ≤ (D : Rat) := by
    have : 1 ≤ D := by omega
    have h1 : ((1 : Nat) : Rat) ≤ (D : Rat) := by
      have hk : ∃ t, D = 1 + t := ⟨D - 1, by omega⟩
      rcases hk with ⟨t, rfl⟩
      have hnn : (0 : Rat) ≤ (t : Rat) := by
        induction t with
        | zero => grind
        | succ m ih =>
          have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp
          rw [this]; grind
      have : ((1 + t : Nat) : Rat) = 1 + (t : Rat) := by simp
      rw [this]; grind
    grind
  have hinv_le : (1 : Rat) / (D : Rat) ≤ 1 := by
    have hd := rat_div_nonneg (show 0 ≤ (D : Rat) - 1 by grind) hDpos
    have hDne : (D : Rat) ≠ 0 := by grind
    have heq : ((D : Rat) - 1) / (D : Rat) = 1 - 1 / (D : Rat) := by grind
    grind
  have hnum : 2 * sqrtRat x D + 1 / (D : Rat) ≤ 3 := by grind
  have hd := rat_div_nonneg (show 0 ≤ 3 - (2 * sqrtRat x D + 1 / (D : Rat)) by grind) hDpos
  have hDne : (D : Rat) ≠ 0 := by grind
  generalize (2 * sqrtRat x D + 1 / (D : Rat)) = A at herr hd ⊢
  have heq : (3 - A) / (D : Rat) = 3 / (D : Rat) - A / (D : Rat) := by grind
  grind

/-- If `0 ≤ a`, `0 ≤ b`, and `a² ≤ b²`, then `a ≤ b`. -/
theorem rat_le_of_sq_le {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  if h : a ≤ b then exact h
  else
    have hlt : b < a := by grind
    have hp := Rat.mul_pos (show 0 < a - b by grind) (show 0 < a + b by grind)
    grind

/-- Positive variation of `x ↦ x(1 - x)` along ANY nonincreasing sequence `x : Fin (N + 1) → Rat`. -/
private theorem fsum_posPart_quad_noninc_aux (N : Nat) (x : Fin (N + 1) → Rat)
    (hdec : ∀ j : Fin N, x j.succ ≤ x j.castSucc) :
    fsum N (fun j => posPart (x j.succ * (1 - x j.succ) - x j.castSucc * (1 - x j.castSucc))) ≤
      if x ⟨0, by omega⟩ ≤ 1 / 2 then 0
      else if (1 : Rat) / 2 ≤ x ⟨N, by omega⟩ then
        x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) - x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩)
      else
        (1 : Rat) / 4 - x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩) := by
  induction N with
  | zero =>
    simp only [fsum]
    split
    · grind
    · split <;> grind
  | succ N ih =>
    rw [fsum]
    have hdec' : ∀ j : Fin N, x j.succ.castSucc ≤ x j.castSucc.castSucc := by
      intro j
      have := hdec j.castSucc
      have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
      rw [← h2]; exact this
    have hrec := ih (fun i => x i.castSucc) hdec'
    have hcon : fsum N (fun j : Fin N =>
          posPart (x j.castSucc.succ * (1 - x j.castSucc.succ) -
                   x j.castSucc.castSucc * (1 - x j.castSucc.castSucc))) =
        fsum N (fun j : Fin N =>
          posPart (x j.succ.castSucc * (1 - x j.succ.castSucc) -
                   x j.castSucc.castSucc * (1 - x j.castSucc.castSucc))) := by
      apply fsum_congr; intro j
      have h2 : j.castSucc.succ = j.succ.castSucc := by apply Fin.ext; rfl
      rw [h2]
    rw [hcon]
    have hlast_dec : x ⟨N + 1, by omega⟩ ≤ x ⟨N, by omega⟩ := by
      have := hdec (Fin.last N)
      have h1 : (Fin.last N).succ = ⟨N + 1, by omega⟩ := by apply Fin.ext; simp [Fin.last]
      have h2 : (Fin.last N).castSucc = ⟨N, by omega⟩ := by apply Fin.ext; simp [Fin.last]
      rw [h1, h2] at this; exact this
    have hmono0N : x ⟨N, by omega⟩ ≤ x ⟨0, by omega⟩ := by
      have hgen : ∀ k (hk : k ≤ N), x ⟨k, by omega⟩ ≤ x ⟨0, by omega⟩ := by
        intro k
        induction k with
        | zero => intro _; grind
        | succ k ihk =>
          intro hk
          have h1 := hdec ⟨k, by omega⟩
          have h2 : (⟨k, by omega⟩ : Fin (N + 1)).succ = ⟨k + 1, by omega⟩ := by apply Fin.ext; rfl
          have h3 : (⟨k, by omega⟩ : Fin (N + 1)).castSucc = ⟨k, by omega⟩ := by apply Fin.ext; rfl
          rw [h2, h3] at h1
          have h4 := ihk (by omega)
          grind
      exact hgen N (by omega)
    have hlast_eq : (Fin.last N).succ = ⟨N + 1, by omega⟩ ∧
        (Fin.last N).castSucc = ⟨N, by omega⟩ := by
      constructor <;> apply Fin.ext <;> simp [Fin.last]
    have h0_eq : (⟨0, by omega⟩ : Fin (N + 1)).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
    have hN_eq : (⟨N, by omega⟩ : Fin (N + 1)).castSucc = ⟨N, by omega⟩ := by apply Fin.ext; rfl
    rw [hlast_eq.1, hlast_eq.2]
    rw [h0_eq, hN_eq] at hrec
    have hquad_le_quarter : ∀ y : Rat, y * (1 - y) ≤ 1 / 4 := by
      intro y
      have hsq : 0 ≤ (y - 1 / 2) * (y - 1 / 2) := by
        by_cases h : 0 ≤ y - 1 / 2
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (show 0 ≤ -(y - 1 / 2) by grind) (show 0 ≤ -(y - 1 / 2) by grind); grind
      grind
    have hquad_diff : ∀ a b : Rat, a * (1 - a) - b * (1 - b) = (b - a) * (a + b - 1) := by
      intro a b; grind
    split
    · -- `x 0 ≤ 1/2`
      rename_i hx0
      have hxN : x ⟨N, by omega⟩ ≤ 1 / 2 := by grind
      have hdiff : x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
          x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) ≤ 0 := by
        rw [hquad_diff]
        have := Rat.mul_nonneg (show 0 ≤ x ⟨N, by omega⟩ - x ⟨N + 1, by omega⟩ by grind)
          (show 0 ≤ 1 - (x ⟨N + 1, by omega⟩ + x ⟨N, by omega⟩) by grind)
        grind
      have hpp : posPart (x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
          x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩)) = 0 := by
        unfold posPart; split <;> grind
      simp only [hx0, ite_true] at hrec
      rw [hpp]; grind
    · -- `1/2 < x 0`
      rename_i hx0
      simp only [hx0, ite_false] at hrec
      split
      · -- `1/2 ≤ x (N + 1)`
        rename_i hxN1
        have hxN : (1 : Rat) / 2 ≤ x ⟨N, by omega⟩ := by grind
        simp only [hxN, ite_true] at hrec
        have hdiff : 0 ≤ x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
            x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) := by
          rw [hquad_diff]
          exact Rat.mul_nonneg (by grind) (by grind)
        have hpp : posPart (x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
            x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩)) =
            x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
            x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) := by
          unfold posPart; split <;> grind
        rw [hpp]; grind
      · -- `x (N + 1) < 1/2`
        rename_i hxN1
        by_cases hxN : (1 : Rat) / 2 ≤ x ⟨N, by omega⟩
        · simp only [hxN, ite_true] at hrec
          have hq1 := hquad_le_quarter (x ⟨N + 1, by omega⟩)
          have hq2 := hquad_le_quarter (x ⟨N, by omega⟩)
          have hpp : posPart (x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
              x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩)) ≤
              (1 : Rat) / 4 - x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) := by
            unfold posPart; split <;> grind
          grind
        · simp only [hxN, ite_false] at hrec
          have hdiff : x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
              x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) ≤ 0 := by
            rw [hquad_diff]
            have := Rat.mul_nonneg (show 0 ≤ x ⟨N, by omega⟩ - x ⟨N + 1, by omega⟩ by grind)
              (show 0 ≤ 1 - (x ⟨N + 1, by omega⟩ + x ⟨N, by omega⟩) by grind)
            grind
          have hpp : posPart (x ⟨N + 1, by omega⟩ * (1 - x ⟨N + 1, by omega⟩) -
              x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩)) = 0 := by
            unfold posPart; split <;> grind
          rw [hpp]; grind

theorem fsum_posPart_quad_noninc (N : Nat) (x : Fin (N + 1) → Rat)
    (hdec : ∀ j : Fin N, x j.succ ≤ x j.castSucc) :
    fsum N (fun j => posPart (x j.succ * (1 - x j.succ) - x j.castSucc * (1 - x j.castSucc))) ≤
      (1 : Rat) / 4 - x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩) := by
  have h := fsum_posPart_quad_noninc_aux N x hdec
  have hq0 : x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩) ≤ 1 / 4 := by
    have hsq : 0 ≤ (x ⟨0, by omega⟩ - 1 / 2) * (x ⟨0, by omega⟩ - 1 / 2) := by
      by_cases h1 : 0 ≤ x ⟨0, by omega⟩ - 1 / 2
      · exact Rat.mul_nonneg h1 h1
      · have := Rat.mul_nonneg (show 0 ≤ -(x ⟨0, by omega⟩ - 1 / 2) by grind)
                               (show 0 ≤ -(x ⟨0, by omega⟩ - 1 / 2) by grind); grind
    grind
  have hqN : x ⟨N, by omega⟩ * (1 - x ⟨N, by omega⟩) ≤ 1 / 4 := by
    have hsq : 0 ≤ (x ⟨N, by omega⟩ - 1 / 2) * (x ⟨N, by omega⟩ - 1 / 2) := by
      by_cases h1 : 0 ≤ x ⟨N, by omega⟩ - 1 / 2
      · exact Rat.mul_nonneg h1 h1
      · have := Rat.mul_nonneg (show 0 ≤ -(x ⟨N, by omega⟩ - 1 / 2) by grind)
                               (show 0 ≤ -(x ⟨N, by omega⟩ - 1 / 2) by grind); grind
    grind
  split at h
  · grind
  · split at h <;> grind

/-! ### Part 2: Symbolic-`N` 19-Segment Pure-`Rat` Discrete Path Construction -/

/-- Symbolic rational square-root precision `D(N) = 10^{12} N²` (always divisible by `200`). -/
def certDscale (N : Nat) : Nat := 1000000000000 * N * N

theorem certDscale_pos {N : Nat} (hN : 0 < N) : 0 < certDscale N := by
  unfold certDscale
  have h1 : 0 < 1000000000000 * N := Nat.mul_pos (by omega) hN
  exact Nat.mul_pos h1 hN

theorem certDscale_div200 (N : Nat) : certDscale N = 200 * (5000000000 * N * N) := by
  unfold certDscale; grind

/-- State parameters `(u, h, w, z)` of the rank-2 path at one discrete step. -/
structure CertState where
  u : Rat
  h : Rat
  w : Rat
  z : Fin 16 → Rat

/-- Initial `z_i` at the end of Phase 0 (`h = 1`): `sqrtRat (s_i / q_i) D`. -/
def zInit (D : Nat) (i : Fin 16) : Rat :=
  sqrtRat (certS i / certQ i) D

/-- Phase 0 (`seg = 0`, `r = 0..N`): `h = 1, w = 0`, `z_i` ramps linearly `0 → zInit`,
    `u` drops from `1` to `u(1)` tracking `u(1-u) = (r/N)² J_16`. -/
def phase0State (N r : Nat) : CertState :=
  let D := certDscale N
  let θ : Rat := (r : Rat) / (N : Rat)
  let R := sqrtRat (1 - 4 * θ * θ * knotJ ⟨16, by omega⟩) D
  { u := (1 + R) / 2
    h := 1
    w := 0
    z := fun i => θ * zInit D i }

/-- Phase 1 (`seg = 1`, `r = 0..N`): `h` drops linearly `1 → T`,
    `z_i = sqrtRat (s_i / (q_i h²)) D`, `u = (1 + R)/2` tracking `J_16 / h²`,
    `w = min(a, (1 - h) u + 3 r / D)`. -/
def phase1State (N r : Nat) : CertState :=
  let D := certDscale N
  let θ : Rat := (r : Rat) / (N : Rat)
  let h : Rat := 1 - (1 - certT) * θ
  let R := sqrtRat (1 - 4 * knotJ ⟨16, by omega⟩ / (h * h)) D
  let u : Rat := (1 + R) / 2
  { u := u
    h := h
    w := rmin certA ((1 - h) * u + (r : Rat) * (3 / (D : Rat)))
    z := fun i => sqrtRat (certS i / (certQ i * h * h)) D }

/-- Shared `z` formula for Phases 2 & 3 (`seg = 2..18`) with active stream `act : Fin 16`. -/
def curveZ (D : Nat) (act : Fin 16) (u h : Rat) (i : Fin 16) : Rat :=
  if act.val < i.val then
    1
  else if i.val < act.val then
    sqrtRat (certS i / (certQ i * h * h)) D
  else if act.val = 0 then
    sqrtRat ((u * (1 - u) - knotP ⟨1, by omega⟩) / certQ ⟨0, by omega⟩) D
  else
    sqrtRat ((u * (1 - u) - knotP act.succ - knotJ act.castSucc / (h * h)) / certQ act) D

/-- Upper-curve segment (`seg = 2..7`): `h` drops linearly `hHi → hLo`, `u = curveU h`, `w = a`. -/
def upperSegState (N : Nat) (act : Fin 16) (hHi hLo : Rat) (r : Nat) : CertState :=
  let D := certDscale N
  let θ : Rat := (r : Rat) / (N : Rat)
  let h : Rat := hHi - (hHi - hLo) * θ
  let u : Rat := curveU h
  { u := u
    h := h
    w := certA
    z := curveZ D act u h }

/-- Lower-curve segment (`seg = 8..18`): `u` drops linearly `uHi → uLo`, `h = curveH u`, `w = a`. -/
def lowerSegState (N : Nat) (act : Fin 16) (uHi uLo : Rat) (r : Nat) : CertState :=
  let D := certDscale N
  let θ : Rat := (r : Rat) / (N : Rat)
  let u : Rat := uHi - (uHi - uLo) * θ
  let h : Rat := curveH u
  { u := u
    h := h
    w := certA
    z := curveZ D act u h }

/-- The 19-segment dispatcher (`seg = 0..18`, `r = 0..N`). -/
def segState (N seg r : Nat) : CertState :=
  match seg with
  | 0  => phase0State N r
  | 1  => phase1State N r
  | 2  => upperSegState N ⟨15, by omega⟩ (knotH ⟨16, by omega⟩) (knotH ⟨15, by omega⟩) r
  | 3  => upperSegState N ⟨14, by omega⟩ (knotH ⟨15, by omega⟩) (knotH ⟨14, by omega⟩) r
  | 4  => upperSegState N ⟨13, by omega⟩ (knotH ⟨14, by omega⟩) (knotH ⟨13, by omega⟩) r
  | 5  => upperSegState N ⟨12, by omega⟩ (knotH ⟨13, by omega⟩) (knotH ⟨12, by omega⟩) r
  | 6  => upperSegState N ⟨11, by omega⟩ (knotH ⟨12, by omega⟩) (knotH ⟨11, by omega⟩) r
  | 7  => upperSegState N ⟨10, by omega⟩ (knotH ⟨11, by omega⟩) certD r
  | 8  => lowerSegState N ⟨10, by omega⟩ certUd (knotU ⟨10, by omega⟩) r
  | 9  => lowerSegState N ⟨9,  by omega⟩ (knotU ⟨10, by omega⟩) (knotU ⟨9,  by omega⟩) r
  | 10 => lowerSegState N ⟨8,  by omega⟩ (knotU ⟨9,  by omega⟩) (knotU ⟨8,  by omega⟩) r
  | 11 => lowerSegState N ⟨7,  by omega⟩ (knotU ⟨8,  by omega⟩) (knotU ⟨7,  by omega⟩) r
  | 12 => lowerSegState N ⟨6,  by omega⟩ (knotU ⟨7,  by omega⟩) (knotU ⟨6,  by omega⟩) r
  | 13 => lowerSegState N ⟨5,  by omega⟩ (knotU ⟨6,  by omega⟩) (knotU ⟨5,  by omega⟩) r
  | 14 => lowerSegState N ⟨4,  by omega⟩ (knotU ⟨5,  by omega⟩) (knotU ⟨4,  by omega⟩) r
  | 15 => lowerSegState N ⟨3,  by omega⟩ (knotU ⟨4,  by omega⟩) (knotU ⟨3,  by omega⟩) r
  | 16 => lowerSegState N ⟨2,  by omega⟩ (knotU ⟨3,  by omega⟩) (knotU ⟨2,  by omega⟩) r
  | 17 => lowerSegState N ⟨1,  by omega⟩ (knotU ⟨2,  by omega⟩) (knotU ⟨1,  by omega⟩) r
  | _  => lowerSegState N ⟨0,  by omega⟩ (knotU ⟨1,  by omega⟩) (knotU ⟨0,  by omega⟩) r

/-- Global state at step `k : Fin (19 * N + 1)`. -/
def certState (N : Nat) (k : Fin (19 * N + 1)) : CertState :=
  if k.val = 19 * N then
    segState N 18 N
  else
    segState N (k.val / N) (k.val % N)

/-- Cumulative weight matrix `W(k)` along the 19-segment discrete path. -/
def certPath (N : Nat) (k : Fin (19 * N + 1)) : Fin 17 → Fin 17 → Rat :=
  let st := certState N k
  rank2W certK certQ certDclip st.u st.h st.w st.z

/-- Step schedule `B(j) = W(j + 1) - W(j)` for `j : Fin (19 * N)`. -/
def certSched (N : Nat) : Fin (19 * N) → Fin 17 → Fin 17 → Rat :=
  pathIncrements (certPath N)

/-! ### Part 3: Exact Endpoints & Bit-for-Bit Segment Junction Continuity -/

private theorem curveU_knotH_upper (i : Fin 17) (hi : 11 ≤ i.val) :
    curveU (knotH i) = knotU i := by
  unfold knotU knotH
  have hnot : ¬ (i.val ≤ 10) := by omega
  simp only [hnot, ite_false]

private theorem curveH_knotU_lower (i : Fin 17) (hi : i.val ≤ 10) :
    curveH (knotU i) = knotH i := by
  unfold knotU knotH
  simp only [hi, ite_true]

/-- At the upper knot `(knotU act.succ, knotH act.succ)`, `curveZ D act` equals the
    inactive formula `sqrtRat (s_i / (q_i h²)) D` for `i ≤ act` and `1` for `i > act`. -/
private theorem curveZ_at_upper_knot (D : Nat) (act : Fin 16) :
    ∀ i : Fin 16,
      curveZ D act (knotU act.succ) (knotH act.succ) i =
      if act.val < i.val then 1
      else sqrtRat (certS i / (certQ i * knotH act.succ * knotH act.succ)) D := by
  intro i
  unfold curveZ
  by_cases hgt : act.val < i.val
  · simp only [hgt, ite_true]
  · simp only [hgt, ite_false]
    by_cases hlt : i.val < act.val
    · simp only [hlt, ite_true]
    · simp only [hlt, ite_false]
      have heq : i = act := by apply Fin.ext; omega
      rw [heq]
      have hpt := cert_knots_ordered.2.2.2.2.2.1 act.succ
      have hhpos : (1 : Rat) / 50 ≤ knotH act.succ := cert_knots_ordered.2.2.2.2.2.2 act
      have hhne : knotH act.succ ≠ 0 := by grind
      have hhsq_ne : knotH act.succ * knotH act.succ ≠ 0 := by
        have := Rat.mul_pos (show 0 < knotH act.succ by grind) (show 0 < knotH act.succ by grind); grind
      have hqne : certQ act ≠ 0 := by have := (cert_streams_basic.1 act).1; grind
      by_cases h0 : act.val = 0
      · simp only [h0, ite_true]
        have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
        rw [hact0] at hpt hhsq_ne hqne ⊢
        have hJ0 : knotJ ⟨0, by omega⟩ = 0 := cert_knots_endpoints.2.2.2.2.2.2.2.2.1
        have hS0 : certS ⟨0, by omega⟩ = knotJ ⟨1, by omega⟩ := by
          unfold certS
          have h1 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
          have h2 : (⟨0, by omega⟩ : Fin 16).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
          rw [h1, h2, hJ0]; grind
        have h1 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
        rw [h1] at hpt hhsq_ne ⊢
        rw [hS0]
        congr 1
        grind
      · simp only [h0, ite_false]
        have hS : certS act = knotJ act.succ - knotJ act.castSucc := rfl
        rw [hS]
        congr 1
        grind

/-- At the lower knot `(knotU act.castSucc, knotH act.castSucc)`, `curveZ D act` equals `1`
    for `i ≥ act` and `sqrtRat (s_i / (q_i h²)) D` for `i < act`. -/
private theorem curveZ_at_lower_knot {D : Nat} (hD : 0 < D) (act : Fin 16) :
    ∀ i : Fin 16,
      curveZ D act (knotU act.castSucc) (knotH act.castSucc) i =
      if act.val ≤ i.val then 1
      else sqrtRat (certS i / (certQ i * knotH act.castSucc * knotH act.castSucc)) D := by
  intro i
  unfold curveZ
  by_cases hgt : act.val < i.val
  · have hle : act.val ≤ i.val := by omega
    simp only [hgt, hle, ite_true]
  · simp only [hgt, ite_false]
    by_cases hlt : i.val < act.val
    · have hnot : ¬ (act.val ≤ i.val) := by omega
      simp only [hlt, hnot, ite_true, ite_false]
    · simp only [hlt, ite_false]
      have hle : act.val ≤ i.val := by omega
      simp only [hle, ite_true]
      have hqne : certQ act ≠ 0 := by have := (cert_streams_basic.1 act).1; grind
      have hQ : certQ act = knotP act.castSucc - knotP act.succ := rfl
      by_cases h0 : act.val = 0
      · simp only [h0, ite_true]
        have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
        rw [hact0] at hQ hqne ⊢
        have hu0 : knotU ⟨0, by omega⟩ = 1 / 2 := cert_knots_endpoints.2.1
        have hp0 : knotP ⟨0, by omega⟩ = 1 / 4 := cert_knots_endpoints.2.2.2.2.2.1
        have h1 : (⟨0, by omega⟩ : Fin 16).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
        have h2 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
        rw [h1] at ⊢
        rw [h2] at hQ
        rw [hu0]
        have hone : ((1 : Rat) / 2 * (1 - 1 / 2) - knotP ⟨1, by omega⟩) / certQ ⟨0, by omega⟩ = 1 := by
          grind
        rw [hone, sqrtRat_one hD]
      · simp only [h0, ite_false]
        have hpt := cert_knots_ordered.2.2.2.2.2.1 act.castSucc
        have hpred : ∃ j : Fin 16, act.castSucc = j.succ :=
          ⟨⟨act.val - 1, by omega⟩, by apply Fin.ext; simp; omega⟩
        rcases hpred with ⟨j, hj⟩
        have hhpos : (1 : Rat) / 50 ≤ knotH act.castSucc := by
          rw [hj]; exact cert_knots_ordered.2.2.2.2.2.2 j
        have hhsq_ne : knotH act.castSucc * knotH act.castSucc ≠ 0 := by
          have := Rat.mul_pos (show 0 < knotH act.castSucc by grind) (show 0 < knotH act.castSucc by grind); grind
        have hone : (knotU act.castSucc * (1 - knotU act.castSucc) - knotP act.succ -
            knotJ act.castSucc / (knotH act.castSucc * knotH act.castSucc)) / certQ act = 1 := by
          grind
        rw [hone, sqrtRat_one hD]

/-- **Bit-for-bit continuity across all 18 segment junctions `seg → seg + 1`**. -/
theorem segState_junction (N : Nat) (hN : 0 < N) (seg : Nat) (hseg : seg < 18) :
    segState N seg N = segState N (seg + 1) 0 := by
  have hD : 0 < certDscale N := certDscale_pos hN
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hθ1 : (N : Rat) / (N : Rat) = 1 := by grind
  have hθ0 : ((0 : Nat) : Rat) / (N : Rat) = 0 := by grind
  have hupper_next : ∀ (act : Fin 16) (h2 h1 h0 : Rat),
      11 ≤ act.val →
      h1 = knotH act.castSucc →
      upperSegState N act h2 h1 N =
      upperSegState N ⟨act.val - 1, by omega⟩ h1 h0 0 := by
    intro act h2 h1 h0 h11 hh1
    unfold upperSegState
    simp only [hθ1, hθ0]
    have hh_eq : h2 - (h2 - h1) * 1 = h1 := by grind
    have hh_eq0 : h1 - (h1 - h0) * 0 = h1 := by grind
    rw [hh_eq, hh_eq0, hh1, curveU_knotH_upper act.castSucc (by simp; omega)]
    congr 1
    funext i
    have hact_eq : (⟨act.val - 1, by omega⟩ : Fin 16).succ = act.castSucc := by
      apply Fin.ext; simp; omega
    rw [curveZ_at_lower_knot hD act i]
    rw [← hact_eq, curveZ_at_upper_knot (certDscale N) ⟨act.val - 1, by omega⟩ i]
    have hcond : (act.val ≤ i.val) ↔ (act.val - 1 < i.val) := by omega
    by_cases h : act.val ≤ i.val
    · have h' : act.val - 1 < i.val := hcond.mp h
      simp only [h, h', ite_true]
    · have h' : ¬ (act.val - 1 < i.val) := by omega
      simp only [h, h', ite_false, hact_eq]
  have hlower_next : ∀ (act : Fin 16) (u2 u1 u0 : Rat),
      1 ≤ act.val → act.val ≤ 10 →
      u1 = knotU act.castSucc →
      lowerSegState N act u2 u1 N =
      lowerSegState N ⟨act.val - 1, by omega⟩ u1 u0 0 := by
    intro act u2 u1 u0 h1 h10 hu1
    unfold lowerSegState
    simp only [hθ1, hθ0]
    have hu_eq : u2 - (u2 - u1) * 1 = u1 := by grind
    have hu_eq0 : u1 - (u1 - u0) * 0 = u1 := by grind
    rw [hu_eq, hu_eq0, hu1, curveH_knotU_lower act.castSucc (by simp; omega)]
    congr 1
    funext i
    have hact_eq : (⟨act.val - 1, by omega⟩ : Fin 16).succ = act.castSucc := by
      apply Fin.ext; simp; omega
    rw [curveZ_at_lower_knot hD act i]
    rw [← hact_eq, curveZ_at_upper_knot (certDscale N) ⟨act.val - 1, by omega⟩ i]
    have hcond : (act.val ≤ i.val) ↔ (act.val - 1 < i.val) := by omega
    by_cases h : act.val ≤ i.val
    · have h' : act.val - 1 < i.val := hcond.mp h
      simp only [h, h', ite_true]
    · have h' : ¬ (act.val - 1 < i.val) := by omega
      simp only [h, h', ite_false, hact_eq]
  match seg, hseg with
  | 0, _ =>
    unfold segState phase0State phase1State zInit
    simp only [hθ1, hθ0]
    have ha : (0 : Rat) ≤ certA := by have := cert_params_basic; grind
    have h1 : (1 : Rat) - (1 - certT) * 0 = 1 := by grind
    have h2 : (1 : Rat) - 4 * 1 * 1 * knotJ ⟨16, by omega⟩ =
              1 - 4 * knotJ ⟨16, by omega⟩ / (1 * 1) := by grind
    have h3 : (1 - (1 : Rat)) * ((1 + sqrtRat (1 - 4 * knotJ ⟨16, by omega⟩ / (1 * 1)) (certDscale N)) / 2) +
              ((0 : Nat) : Rat) * (3 / (certDscale N : Rat)) = 0 := by grind
    rw [h1, h2, h3, rmin_eq_right ha]
    congr 1; funext i
    have h4 : certQ i * 1 * 1 = certQ i := by grind
    rw [h4]; grind
  | 1, _ =>
    unfold segState phase1State upperSegState
    simp only [hθ1, hθ0]
    have hh1 : 1 - (1 - certT) * 1 = certT := by grind
    have hh2 : knotH ⟨16, by omega⟩ - (knotH ⟨16, by omega⟩ - knotH ⟨15, by omega⟩) * 0 = certT := by
      rw [cert_knots_endpoints.2.2.2.1]; grind
    have hJ16 : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
      have h1 := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.1
      have h2 := cert_knots_endpoints.2.2.2.2.1
      have hT : certT = 69 / 200 := rfl
      rw [h1, h2, hT]; grind
    have hR : sqrtRat ((1 - certT) * (1 - certT)) (certDscale N) = 1 - certT := by
      have hT : 1 - certT = ((131 : Nat) : Rat) / ((200 : Nat) : Rat) := by unfold certT; grind
      rw [hT, certDscale_div200 N]
      exact sqrtRat_rat_sq 131 200 (5000000000 * N * N) (by omega)
        (Nat.mul_pos (Nat.mul_pos (by omega) hN) hN)
    have hu_eq : (1 + (1 - certT)) / 2 = curveU certT := by
      unfold curveU certA certT; grind
    have hw_ge : certA ≤ (1 - certT) * ((1 + (1 - certT)) / 2) + (N : Rat) * (3 / (certDscale N : Rat)) := by
      have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat hD
      have hterm : 0 ≤ (N : Rat) * (3 / (certDscale N : Rat)) :=
        Rat.mul_nonneg (by grind) (rat_div_nonneg (by grind) hDpos)
      have ha_eq : (1 - certT) * ((1 + (1 - certT)) / 2) = certA := by unfold certA; grind
      grind
    rw [hh1, hh2, hJ16, hR, rmin_eq_left hw_ge, hu_eq]
    congr 1; funext i
    have h16 : (⟨15, by omega⟩ : Fin 16).succ = ⟨16, by omega⟩ := by apply Fin.ext; rfl
    have hH16 : knotH ⟨16, by omega⟩ = certT := cert_knots_endpoints.2.2.2.1
    have hU16 : curveU certT = knotU ⟨16, by omega⟩ := by
      rw [← hH16, curveU_knotH_upper ⟨16, by omega⟩ (by simp)]
    rw [hU16, ← hH16, ← h16, curveZ_at_upper_knot (certDscale N) ⟨15, by omega⟩ i]
    have hnot : ¬ (15 < i.val) := by omega
    simp only [hnot, ite_false, h16, hH16]
  | 2, _ => exact hupper_next ⟨15, by omega⟩ _ _ _ (by simp) rfl
  | 3, _ => exact hupper_next ⟨14, by omega⟩ _ _ _ (by simp) rfl
  | 4, _ => exact hupper_next ⟨13, by omega⟩ _ _ _ (by simp) rfl
  | 5, _ => exact hupper_next ⟨12, by omega⟩ _ _ _ (by simp) rfl
  | 6, _ => exact hupper_next ⟨11, by omega⟩ _ _ _ (by simp) rfl
  | 7, _ =>
    unfold segState upperSegState lowerSegState
    simp only [hθ1, hθ0]
    have h1 : knotH ⟨11, by omega⟩ - (knotH ⟨11, by omega⟩ - certD) * 1 = certD := by grind
    have h2 : certUd - (certUd - knotU ⟨10, by omega⟩) * 0 = certUd := by grind
    rw [h1, h2, cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  | 8, _  => exact hlower_next ⟨10, by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 9, _  => exact hlower_next ⟨9,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 10, _ => exact hlower_next ⟨8,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 11, _ => exact hlower_next ⟨7,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 12, _ => exact hlower_next ⟨6,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 13, _ => exact hlower_next ⟨5,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 14, _ => exact hlower_next ⟨4,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 15, _ => exact hlower_next ⟨3,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 16, _ => exact hlower_next ⟨2,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | 17, _ => exact hlower_next ⟨1,  by omega⟩ _ _ _ (by simp) (by simp) rfl
  | _ + 18, h => omega

/-- **Master step reduction**: every global step `j → j + 1` is a local step `r → r + 1`
    inside a single segment `seg = j.val / N < 19` (`r = j.val % N < N`). -/
theorem certState_step (N : Nat) (hN : 0 < N) (j : Fin (19 * N)) :
    certState N j.castSucc = segState N (j.val / N) (j.val % N) ∧
    certState N j.succ = segState N (j.val / N) (j.val % N + 1) := by
  have hjlt : j.val < 19 * N := j.isLt
  have hseg : j.val / N < 19 := Nat.div_lt_of_lt_mul (by omega)
  have hr : j.val % N < N := Nat.mod_lt j.val hN
  constructor
  · unfold certState
    simp only [Fin.val_castSucc]
    have hne : ¬ (j.val = 19 * N) := by omega
    simp only [hne, ite_false]
  · unfold certState
    simp only [Fin.val_succ]
    by_cases hlast : j.val + 1 = 19 * N
    · simp only [hlast, ite_true]
      have hdiv : j.val / N = 18 := by
        have h3 := Nat.div_add_mod j.val N
        have hlt19 : j.val / N < 19 := Nat.div_lt_of_lt_mul (by omega)
        have hge18 : 18 ≤ j.val / N := by
          by_cases h : j.val / N < 18
          · have hmul : N * (j.val / N) ≤ N * 17 := Nat.mul_le_mul_left N (by omega)
            omega
          · omega
        omega
      have hmod : j.val % N + 1 = N := by
        have h3 := Nat.div_add_mod j.val N
        rw [hdiv] at h3; omega
      rw [hdiv, hmod]
    · simp only [hlast, ite_false]
      by_cases hwrap : j.val % N + 1 = N
      · have hdiv1 : (j.val + 1) / N = j.val / N + 1 := by
          have h3 := Nat.div_add_mod j.val N
          have heq : j.val + 1 = (j.val / N + 1) * N := by
            have := Nat.mul_comm N (j.val / N)
            have := Nat.add_mul (j.val / N) 1 N
            omega
          rw [heq, Nat.mul_div_cancel _ hN]
        have hmod1 : (j.val + 1) % N = 0 := by
          have h3 := Nat.div_add_mod j.val N
          have heq : j.val + 1 = (j.val / N + 1) * N := by
            have := Nat.mul_comm N (j.val / N)
            have := Nat.add_mul (j.val / N) 1 N
            omega
          rw [heq, Nat.mul_mod_left]
        have hseg18 : j.val / N < 18 := by
          have h3 := Nat.div_add_mod j.val N
          by_cases h18 : j.val / N = 18
          · rw [h18] at h3; omega
          · omega
        rw [hdiv1, hmod1, hwrap, ← segState_junction N hN (j.val / N) hseg18]
      · have hltN : j.val % N + 1 < N := by omega
        have h3 := Nat.div_add_mod j.val N
        have heq : j.val + 1 = (j.val % N + 1) + N * (j.val / N) := by omega
        have hdiv1 : (j.val + 1) / N = j.val / N := by
          rw [heq, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hltN]; omega
        have hmod1 : (j.val + 1) % N = j.val % N + 1 := by
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltN]
        rw [hdiv1, hmod1]

/-- Initial cumulative weight matrix `W(0) = 0`. -/
theorem certPath_zero (N : Nat) (hN : 0 < N) (i c : Fin 17) :
    certPath N ⟨0, by omega⟩ i c = 0 := by
  unfold certPath certState
  have hne : ¬ ((0 : Nat) = 19 * N) := by omega
  simp only [hne, ite_false, Nat.zero_div, Nat.zero_mod, segState, phase0State]
  have hz : (fun r : Fin 16 => ((0 : Nat) : Rat) / (N : Rat) * zInit (certDscale N) r) =
      (fun _ => (0 : Rat)) := by
    funext r; grind
  rw [hz]
  exact rank2W_zero certK certQ certDclip _ 1 i c

/-- Terminal cumulative weight matrix `W(19 * N)` is the exact terminal `rank2W`
    `(u = 1/2, h = 0, w = a, z = 1)`. -/
theorem certPath_end (N : Nat) (hN : 0 < N) :
    certPath N ⟨19 * N, by omega⟩ =
    rank2W certK certQ certDclip (1 / 2) 0 certA (fun _ => 1) := by
  have hD : 0 < certDscale N := certDscale_pos hN
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  unfold certPath certState
  simp only [ite_true, segState, lowerSegState]
  have hθ1 : (N : Rat) / (N : Rat) = 1 := by grind
  rw [hθ1]
  have hu : knotU ⟨1, by omega⟩ - (knotU ⟨1, by omega⟩ - knotU ⟨0, by omega⟩) * 1 =
      knotU ⟨0, by omega⟩ := by grind
  rw [hu, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
  have hz : curveZ (certDscale N) ⟨0, by omega⟩ (knotU ⟨0, by omega⟩) (knotH ⟨0, by omega⟩) =
      (fun _ => 1) := by
    funext i
    have h0 : (⟨0, by omega⟩ : Fin 16).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
    rw [← h0, curveZ_at_lower_knot hD ⟨0, by omega⟩ i]
    have hle : (0 : Nat) ≤ i.val := by omega
    simp only [hle, ite_true]
  rw [hz, cert_knots_endpoints.1, cert_knots_endpoints.2.1]

/-- Exact row-stochasticity of the total schedule `∑_j certSched N j`. -/
theorem certSched_row_stochastic (N : Nat) (hN : 0 < N) (i : Fin 17) :
    fsum (19 * N) (fun j => fsum 17 (fun c => certSched N j i c)) = 1 := by
  rw [fsum_swap]
  have hcol : ∀ c : Fin 17, fsum (19 * N) (fun j => certSched N j i c) =
      certPath N ⟨19 * N, by omega⟩ i c := by
    intro c
    have h := Wprefix_pathIncrements (certPath N) (certPath_zero N hN) (19 * N) (by omega) i c
    unfold Wprefix at h
    unfold certSched
    have hcon : fsum (19 * N) (fun j => pathIncrements (certPath N) j i c) =
        fsum (19 * N) (fun j => pathIncrements (certPath N) ⟨j.val, by omega⟩ i c) := by
      apply fsum_congr; intro j; rfl
    rw [hcon, h]
  rw [fsum_congr 17 _ (fun c => certPath N ⟨19 * N, by omega⟩ i c) hcol]
  rw [certPath_end N hN]
  exact rank2W_row_stochastic_end certK certQ certDclip certA
    (fun r => by have := (cert_streams_basic.2.2.1 r).1; grind)
    (fun r => (cert_streams_basic.2.2.2.2.1 r).1)
    cert_streams_basic.2.2.2.1
    cert_streams_basic.2.2.2.2.2.2.2.2.2.1
    i

/-! ### Part 4: Curve monotonicity, `activePhi`, and `curveZ` invariants -/

private theorem knotH_mono : ∀ {i j : Fin 17}, i.val ≤ j.val → knotH i ≤ knotH j := by
  intro i j hij
  have step : ∀ k : Nat, (hk : k < 16) → knotH ⟨k, by omega⟩ ≤ knotH ⟨k + 1, by omega⟩ := by
    intro k hk
    have := cert_knots_ordered.1 ⟨k, hk⟩
    have hc : (⟨k, hk⟩ : Fin 16).castSucc = ⟨k, by omega⟩ := rfl
    have hs : (⟨k, hk⟩ : Fin 16).succ = ⟨k + 1, by omega⟩ := rfl
    rw [hc, hs] at this; grind
  suffices h : ∀ d : Nat, ∀ k : Nat, (hk : k + d < 17) →
      knotH ⟨k, by omega⟩ ≤ knotH ⟨k + d, hk⟩ by
    have h1 := h (j.val - i.val) i.val (by omega)
    have h2 : (⟨i.val, by omega⟩ : Fin 17) = i := by apply Fin.ext; rfl
    have h3 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 17) = j := by apply Fin.ext; dsimp only []; omega
    rw [h2, h3] at h1; exact h1
  intro d
  induction d with
  | zero => intro k hk; grind
  | succ d ih =>
    intro k hk
    have h1 := ih k (by omega)
    have h2 := step (k + d) (by omega)
    have heq : (⟨k + d + 1, by omega⟩ : Fin 17) = ⟨k + (d + 1), hk⟩ := by apply Fin.ext; dsimp only []; omega
    rw [heq] at h2; grind

private theorem knotU_mono : ∀ {i j : Fin 17}, i.val ≤ j.val → knotU i ≤ knotU j := by
  intro i j hij
  have step : ∀ k : Nat, (hk : k < 16) → knotU ⟨k, by omega⟩ ≤ knotU ⟨k + 1, by omega⟩ := by
    intro k hk
    have := cert_knots_ordered.2.1 ⟨k, hk⟩
    have hc : (⟨k, hk⟩ : Fin 16).castSucc = ⟨k, by omega⟩ := rfl
    have hs : (⟨k, hk⟩ : Fin 16).succ = ⟨k + 1, by omega⟩ := rfl
    rw [hc, hs] at this; grind
  suffices h : ∀ d : Nat, ∀ k : Nat, (hk : k + d < 17) →
      knotU ⟨k, by omega⟩ ≤ knotU ⟨k + d, hk⟩ by
    have h1 := h (j.val - i.val) i.val (by omega)
    have h2 : (⟨i.val, by omega⟩ : Fin 17) = i := by apply Fin.ext; rfl
    have h3 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 17) = j := by apply Fin.ext; dsimp only []; omega
    rw [h2, h3] at h1; exact h1
  intro d
  induction d with
  | zero => intro k hk; grind
  | succ d ih =>
    intro k hk
    have h1 := ih k (by omega)
    have h2 := step (k + d) (by omega)
    have heq : (⟨k + d + 1, by omega⟩ : Fin 17) = ⟨k + (d + 1), hk⟩ := by apply Fin.ext; dsimp only []; omega
    rw [heq] at h2; grind

private theorem knotH_one_ge : (1 : Rat) / 50 ≤ knotH ⟨1, by omega⟩ := by
  have ha := cert_params_basic.1
  have hM := cert_params_basic.2.1
  have hd := cert_params_basic.2.2.1
  unfold knotH curveH
  simp only [ha, hM, hd]
  grind

private theorem certT_ge_third : (1 : Rat) / 3 ≤ certT := by unfold certT; grind

private theorem certD_gt_fifth : (1 : Rat) / 5 < certD := by
  have := cert_params_basic.2.2.1; grind

private theorem curveH'_le_ten {u : Rat} (hu0 : (1 : Rat) / 2 ≤ u) (hu1 : u ≤ 1) :
    curveH' u ≤ 10 := by
  unfold curveH'
  have ha := cert_params_basic.1
  have hM := cert_params_basic.2.1
  have hd := cert_params_basic.2.2.1
  rw [ha, hM, hd]
  have hu2_lo : (1 : Rat) / 4 ≤ u * u := by
    have := Rat.mul_nonneg (show 0 ≤ u - 1 / 2 by grind) (show 0 ≤ u + 1 / 2 by grind); grind
  have hu2_hi : u * u ≤ 1 := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - u by grind) (show 0 ≤ 1 + u by grind); grind
  have hden_lo : (1 : Rat) / 3 ≤ u * u + 183807279 / 2195200000 := by grind
  have hden_sq_lo : (1 : Rat) / 9 ≤ (u * u + 183807279 / 2195200000) *
      (u * u + 183807279 / 2195200000) := by
    have := Rat.mul_nonneg (show 0 ≤ (u * u + 183807279 / 2195200000) - 1 / 3 by grind)
      (show 0 ≤ (u * u + 183807279 / 2195200000) + 1 / 3 by grind); grind
  have hden_sq_pos : 0 < (u * u + 183807279 / 2195200000) *
      (u * u + 183807279 / 2195200000) := by grind
  have hnum_hi : 43361 / 80000 * u * u +
      2 * (1 - 46112920 / 183807279) * (183807279 / 2195200000) * u -
      43361 / 80000 * (183807279 / 2195200000) ≤ 1 := by grind
  have hdiff : 0 ≤ 10 * ((u * u + 183807279 / 2195200000) * (u * u + 183807279 / 2195200000)) -
      (43361 / 80000 * u * u +
        2 * (1 - 46112920 / 183807279) * (183807279 / 2195200000) * u -
        43361 / 80000 * (183807279 / 2195200000)) := by grind
  have hd_nn := rat_div_nonneg hdiff hden_sq_pos
  have hne : (u * u + 183807279 / 2195200000) * (u * u + 183807279 / 2195200000) ≠ 0 := by grind
  generalize (43361 / 80000 * u * u +
    2 * (1 - 46112920 / 183807279) * (183807279 / 2195200000) * u -
    43361 / 80000 * (183807279 / 2195200000)) = Num at hd_nn ⊢
  generalize ((u * u + 183807279 / 2195200000) * (u * u + 183807279 / 2195200000)) = Den at hd_nn hne ⊢
  have heq : (10 * Den - Num) / Den = 10 - Num / Den := by grind
  grind

private theorem curveH'Upper_pos {h : Rat} (hh1 : h < 1) : 0 < curveH'Upper h := by
  unfold curveH'Upper
  have ha := cert_params_basic.2.2.2.2.2.2.2.1
  have hsq : 0 < (1 - h) * (1 - h) := Rat.mul_pos (by grind) (by grind)
  have hinv : 0 < (1 : Rat) / certA := by
    have h1 := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) (show 0 < certA by grind)
    have h2 : (1 : Rat) / certA ≠ 0 := by grind
    grind
  have := Rat.mul_pos hsq hinv
  grind

private theorem fsum_certQ_gt (act : Fin 16) :
    fsum 16 (fun i => if act.val < i.val then certQ i else 0) = knotP act.succ := by
  have hp16 : knotP ⟨16, by omega⟩ = 0 := cert_knots_endpoints.2.2.2.2.2.2.2.1
  rcases act with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp only [fsum, certQ, Fin.val_castSucc, Fin.val_last]
    grind
  | _ + 16, h => omega

private theorem fsum_certS_lt (act : Fin 16) :
    fsum 16 (fun i => if i.val < act.val then certS i else 0) = knotJ act.castSucc := by
  have hj0 : knotJ ⟨0, by omega⟩ = 0 := cert_knots_endpoints.2.2.2.2.2.2.2.2.1
  rcases act with ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp only [fsum, certS, Fin.val_castSucc, Fin.val_last]
    grind
  | _ + 16, h => omega

private theorem fsum_certQ_clip_tail :
    fsum 16 (fun i => if 13 ≤ i.val then certQ i else 0) = certM := by
  have hm := cert_streams_basic.2.2.2.2.2.2.2.2.2.2.1
  simp only [fsum, Fin.val_castSucc, Fin.val_last]
  grind

private theorem sqrtRat_ge_half_of_ge_half {D : Nat} (hD : 0 < D) (h2 : 2 ∣ D)
    {x : Rat} (hx : (1 : Rat) / 2 ≤ x) :
    (1 : Rat) / 2 ≤ sqrtRat x D := by
  rcases h2 with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  have hhalf := sqrtRat_rat_sq 1 2 k (by omega) hk
  have h12 : ((1 : Nat) : Rat) / ((2 : Nat) : Rat) = (1 : Rat) / 2 := by grind
  rw [h12] at hhalf
  have hmono : sqrtRat (((1 : Rat) / 2) * ((1 : Rat) / 2)) (2 * k) ≤ sqrtRat x (2 * k) :=
    sqrtRat_mono (by grind) hD
  grind

/-- Active stream residual `Φ_act(u, h) = u(1-u) - P_{act+1} - J_act / h²` (with `0` for `act = 0`). -/
private def activePhi (act : Fin 16) (u h : Rat) : Rat :=
  if act.val = 0 then
    u * (1 - u) - knotP ⟨1, by omega⟩
  else
    u * (1 - u) - knotP act.succ - knotJ act.castSucc / (h * h)

/-- `curveZ` agrees with `activePhi` at the active index `i = act`. -/
private theorem curveZ_eq_activePhi (D : Nat) (act : Fin 16) (u h : Rat) :
    curveZ D act u h act = sqrtRat (activePhi act u h / certQ act) D := by
  unfold curveZ activePhi
  have hnotlt : ¬ (act.val < act.val) := by omega
  have hnotgt : ¬ (act.val > act.val) := by omega
  simp only [hnotlt, ite_false]
  split
  · rename_i h0
    have hact : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
    rw [hact]
  · rfl

/-- Exact `δ` bracket `0 ≤ u(1-u) - ∑ q_i (curveZ i)² ≤ 3 / (4 D)` for any valid `(act, u, h)`. -/
private theorem curveZ_delta_and_bounds {D : Nat} (hD : 0 < D) (h2 : 2 ∣ D)
    (act : Fin 16) (u h : Rat)
    (hh_pos : act.val ≠ 0 → 0 < h)
    (hh_ge : ∀ i : Fin 16, i.val < act.val → knotH i.succ ≤ h)
    (hphi_lo : (1 : Rat) / 2 * certQ act ≤ activePhi act u h)
    (hphi_hi : activePhi act u h ≤ certQ act) :
    (∀ i : Fin 16, 0 ≤ curveZ D act u h i ∧ curveZ D act u h i ≤ 1) ∧
    (1 : Rat) / 2 ≤ curveZ D act u h act ∧
    0 ≤ u * (1 - u) - fsum 16 (fun i => certQ i * curveZ D act u h i * curveZ D act u h i) ∧
    u * (1 - u) - fsum 16 (fun i => certQ i * curveZ D act u h i * curveZ D act u h i) ≤
      (3 : Rat) / (4 * (D : Rat)) := by
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hterm : ∀ i : Fin 16,
      let target :=
        if act.val < i.val then certQ i
        else if i.val < act.val then certS i / (h * h)
        else activePhi act u h
      0 ≤ curveZ D act u h i ∧ curveZ D act u h i ≤ 1 ∧
      target - certQ i * (3 / (D : Rat)) ≤ certQ i * curveZ D act u h i * curveZ D act u h i ∧
      certQ i * curveZ D act u h i * curveZ D act u h i ≤ target := by
    intro i
    dsimp only []
    have hqi_pos : 0 < certQ i := (cert_streams_basic.1 i).1
    have hqi_ne : certQ i ≠ 0 := by grind
    by_cases hgt : act.val < i.val
    · have hz : curveZ D act u h i = 1 := by unfold curveZ; simp [hgt]
      simp only [hgt, ite_true, hz]
      have h3 : 0 ≤ certQ i * (3 / (D : Rat)) :=
        Rat.mul_nonneg (by grind) (rat_div_nonneg (by grind) hDpos)
      grind
    · by_cases hlt : i.val < act.val
      · have hact_ne : act.val ≠ 0 := by omega
        have hh : 0 < h := hh_pos hact_ne
        have hhi : knotH i.succ ≤ h := hh_ge i hlt
        have hki_pos : 0 < knotH i.succ := by
          have h0 := cert_knots_endpoints.1
          have h1 := cert_knots_ordered.1 ⟨0, by omega⟩
          have hmono := knotH_mono (i := ⟨1, by omega⟩) (j := i.succ) (by simp [Fin.succ])
          have h1' : knotH ⟨0, by omega⟩ < knotH ⟨1, by omega⟩ := h1
          grind
        have hsq_le : knotH i.succ * knotH i.succ ≤ h * h := by
          have a := Rat.mul_nonneg (show 0 ≤ h - knotH i.succ by grind) (show 0 ≤ h + knotH i.succ by grind)
          grind
        have hsi_pos : 0 < certS i := cert_streams_basic.2.1 i
        have hrat_le1 : certS i / (certQ i * h * h) ≤ 1 := by
          have hbase := (cert_streams_basic.2.2.2.2.2.1 i).2
          have hden1 : 0 < certQ i * knotH i.succ * knotH i.succ :=
            Rat.mul_pos (Rat.mul_pos hqi_pos hki_pos) hki_pos
          have hden2 : 0 < certQ i * h * h := Rat.mul_pos (Rat.mul_pos hqi_pos hh) hh
          have hdiff := Rat.mul_nonneg (show 0 ≤ certS i by grind)
            (Rat.mul_nonneg (show 0 ≤ certQ i by grind) (show 0 ≤ h * h - knotH i.succ * knotH i.succ by grind))
          have hd := rat_div_nonneg hdiff (Rat.mul_pos hden1 hden2)
          have hn1 : certQ i * knotH i.succ * knotH i.succ ≠ 0 := by grind
          have hn2 : certQ i * h * h ≠ 0 := by grind
          have heq : certS i * (certQ i * (h * h - knotH i.succ * knotH i.succ)) /
              ((certQ i * knotH i.succ * knotH i.succ) * (certQ i * h * h)) =
              certS i / (certQ i * knotH i.succ * knotH i.succ) - certS i / (certQ i * h * h) := by grind
          grind
        have hrat_nn : 0 ≤ certS i / (certQ i * h * h) :=
          rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi_pos hh) hh)
        have hz : curveZ D act u h i = sqrtRat (certS i / (certQ i * h * h)) D := by
          unfold curveZ; simp [hgt, hlt]
        simp only [hgt, hlt, ite_false, ite_true, hz]
        have hz0 : 0 ≤ sqrtRat (certS i / (certQ i * h * h)) D := sqrtRat_nonneg _ _
        have hz1 : sqrtRat (certS i / (certQ i * h * h)) D ≤ 1 := by
          rw [← sqrtRat_one hD]; exact sqrtRat_mono hrat_le1 hD
        have hsq_lo := sqrtRat_sq_le hrat_nn hD
        have hsq_hi := sqrtRat_sq_err_le_three hrat_nn hrat_le1 hD
        have hmul_lo := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
          (show 0 ≤ certS i / (certQ i * h * h) -
            sqrtRat (certS i / (certQ i * h * h)) D * sqrtRat (certS i / (certQ i * h * h)) D by grind)
        have hmul_hi := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
          (show 0 ≤ sqrtRat (certS i / (certQ i * h * h)) D * sqrtRat (certS i / (certQ i * h * h)) D +
            3 / (D : Rat) - certS i / (certQ i * h * h) by grind)
        have hhne : h * h ≠ 0 := by have := Rat.mul_pos hh hh; grind
        have hqcancel : certQ i * (certS i / (certQ i * h * h)) = certS i / (h * h) := by grind
        grind
      · have heq_i : i = act := by apply Fin.ext; omega
        rw [heq_i]
        have hqa_pos : 0 < certQ act := (cert_streams_basic.1 act).1
        have hqa_ne : certQ act ≠ 0 := by grind
        have hrat_lo : (1 : Rat) / 2 ≤ activePhi act u h / certQ act := by
          have hd := rat_div_nonneg (show 0 ≤ activePhi act u h - (1 / 2) * certQ act by grind) hqa_pos
          have heq : (activePhi act u h - (1 / 2) * certQ act) / certQ act =
              activePhi act u h / certQ act - 1 / 2 := by grind
          grind
        have hrat_hi : activePhi act u h / certQ act ≤ 1 := by
          have hd := rat_div_nonneg (show 0 ≤ certQ act - activePhi act u h by grind) hqa_pos
          have heq : (certQ act - activePhi act u h) / certQ act =
              1 - activePhi act u h / certQ act := by grind
          grind
        have hnotgt' : ¬ (act.val < act.val) := by omega
        simp only [hnotgt', ite_false, curveZ_eq_activePhi]
        have hz0 : 0 ≤ sqrtRat (activePhi act u h / certQ act) D := sqrtRat_nonneg _ _
        have hz1 : sqrtRat (activePhi act u h / certQ act) D ≤ 1 := by
          rw [← sqrtRat_one hD]; exact sqrtRat_mono hrat_hi hD
        have hsq_lo := sqrtRat_sq_le (show 0 ≤ activePhi act u h / certQ act by grind) hD
        have hsq_hi := sqrtRat_sq_err_le_three (show 0 ≤ activePhi act u h / certQ act by grind) hrat_hi hD
        have hmul_lo := Rat.mul_nonneg (show 0 ≤ certQ act by grind)
          (show 0 ≤ activePhi act u h / certQ act -
            sqrtRat (activePhi act u h / certQ act) D * sqrtRat (activePhi act u h / certQ act) D by grind)
        have hmul_hi := Rat.mul_nonneg (show 0 ≤ certQ act by grind)
          (show 0 ≤ sqrtRat (activePhi act u h / certQ act) D * sqrtRat (activePhi act u h / certQ act) D +
            3 / (D : Rat) - activePhi act u h / certQ act by grind)
        have hqcancel : certQ act * (activePhi act u h / certQ act) = activePhi act u h := by grind
        grind
  -- Sum of `target` equals `u * (1 - u)` exactly!
  have hsum_target : fsum 16 (fun i =>
      if act.val < i.val then certQ i
      else if i.val < act.val then certS i / (h * h)
      else activePhi act u h) = u * (1 - u) := by
    have hsplit : fsum 16 (fun i =>
        if act.val < i.val then certQ i
        else if i.val < act.val then certS i / (h * h)
        else activePhi act u h) =
        fsum 16 (fun i => if act.val < i.val then certQ i else 0) +
        fsum 16 (fun i => if i.val < act.val then certS i / (h * h) else 0) +
        fsum 16 (fun i => if i = act then activePhi act u h else 0) := by
      rw [← fsum_add, ← fsum_add]
      apply fsum_congr; intro i
      by_cases h1 : act.val < i.val
      · have h2 : ¬ (i.val < act.val) := by omega
        have h3 : i ≠ act := by intro heq; rw [heq] at h1; omega
        simp only [h1, h2, h3, ite_true, ite_false]; grind
      · by_cases h2 : i.val < act.val
        · have h3 : i ≠ act := by intro heq; rw [heq] at h2; omega
          simp only [h1, h2, h3, ite_true, ite_false]; grind
        · have h3 : i = act := by apply Fin.ext; omega
          rw [h3]; simp only [Nat.lt_irrefl, ite_false, ite_true]; grind
    rw [hsplit, fsum_certQ_gt act]
    have h3 : fsum 16 (fun i => if i = act then activePhi act u h else 0) = activePhi act u h := by
      have hsub : fsum 16 (fun i => if i = act then activePhi act u h else 0) =
          activePhi act u h * fsum 16 (fun i => if i = act then (1 : Rat) else 0) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; split <;> grind
      rw [hsub]
      have hone : fsum 16 (fun i => if i = act then (1 : Rat) else 0) = 1 := by
        have hind : ∀ (n : Nat) (k : Fin n), fsum n (fun i => if i = k then (1 : Rat) else 0) = 1 := by
          intro n
          induction n with
          | zero => intro k; exact Fin.elim0 k
          | succ n ih =>
            intro k
            rw [fsum]
            by_cases hlast : k = Fin.last n
            · rw [hlast]
              have h0 : fsum n (fun i : Fin n => if i.castSucc = Fin.last n then (1 : Rat) else 0) = 0 := by
                have hc : fsum n (fun i : Fin n => if i.castSucc = Fin.last n then (1 : Rat) else 0) =
                    fsum n (fun _ => (0 : Rat)) := by
                  apply fsum_congr; intro i
                  have hne : i.castSucc ≠ Fin.last n := by
                    intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
                  simp [hne]
                rw [hc, fsum_zero]
              rw [h0]; simp only [ite_true]; grind
            · have hklt : k.val < n := by
                have := k.isLt
                have hne : k.val ≠ n := by
                  intro h; exact hlast (by apply Fin.ext; simpa [Fin.last] using h)
                omega
              have h1 : fsum n (fun i : Fin n => if i.castSucc = k then (1 : Rat) else 0) = 1 := by
                have hc : fsum n (fun i : Fin n => if i.castSucc = k then (1 : Rat) else 0) =
                    fsum n (fun i : Fin n => if i = ⟨k.val, hklt⟩ then (1 : Rat) else 0) := by
                  apply fsum_congr; intro i
                  have hiff : (i.castSucc = k) ↔ (i = ⟨k.val, hklt⟩) := by
                    constructor
                    · intro h; apply Fin.ext; have := congrArg Fin.val h; simpa using this
                    · intro h; apply Fin.ext; have := congrArg Fin.val h; simpa using this
                  by_cases hi : i = ⟨k.val, hklt⟩
                  · have hi' : i.castSucc = k := hiff.mpr hi; grind
                  · have hi' : i.castSucc ≠ k := fun h => hi (hiff.mp h); grind
                rw [hc, ih ⟨k.val, hklt⟩]
              have hne : Fin.last n ≠ k := fun h => hlast h.symm
              rw [h1]; simp only [hne, ite_false]; grind
        exact hind 16 act
      rw [hone]; grind
    rw [h3]
    by_cases h0 : act.val = 0
    · have hlt0 : fsum 16 (fun i => if i.val < act.val then certS i / (h * h) else 0) = 0 := by
        have hz : fsum 16 (fun i => if i.val < act.val then certS i / (h * h) else 0) =
            fsum 16 (fun _ => (0 : Rat)) := by
          apply fsum_congr; intro i
          have hnot : ¬ (i.val < act.val) := by omega
          simp only [hnot, ite_false]
        rw [hz, fsum_zero]
      rw [hlt0]
      have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
      rw [hact0]; unfold activePhi
      have hs0 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
      rw [hs0]; simp; grind
    · have hdiv : fsum 16 (fun i => if i.val < act.val then certS i / (h * h) else 0) =
          knotJ act.castSucc / (h * h) := by
        have hfac : fsum 16 (fun i => if i.val < act.val then certS i / (h * h) else 0) =
            (1 / (h * h)) * fsum 16 (fun i => if i.val < act.val then certS i else 0) := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; split <;> grind
        rw [hfac, fsum_certS_lt act]; grind
      rw [hdiv]; unfold activePhi; simp [h0]; grind
  have hsum_hi : fsum 16 (fun i => certQ i * curveZ D act u h i * curveZ D act u h i) ≤
      u * (1 - u) := by
    rw [← hsum_target]; apply fsum_le; intro i; exact (hterm i).2.2.2
  have hsum_lo : u * (1 - u) - (3 : Rat) / (4 * (D : Rat)) ≤
      fsum 16 (fun i => certQ i * curveZ D act u h i * curveZ D act u h i) := by
    have h1 := fsum_le 16 _ _ (fun i => (hterm i).2.2.1)
    rw [fsum_sub, hsum_target] at h1
    have h2 : fsum 16 (fun i => certQ i * (3 / (D : Rat))) = (3 : Rat) / (4 * (D : Rat)) := by
      have hfac : fsum 16 (fun i => certQ i * (3 / (D : Rat))) =
          (3 / (D : Rat)) * fsum 16 certQ := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hfac, cert_streams_basic.2.2.2.2.2.2.2.1]; grind
    rw [h2] at h1; exact h1
  have hact_half : (1 : Rat) / 2 ≤ curveZ D act u h act := by
    rw [curveZ_eq_activePhi]
    have hqa_pos : 0 < certQ act := (cert_streams_basic.1 act).1
    have hqa_ne : certQ act ≠ 0 := by grind
    have hrat_lo : (1 : Rat) / 2 ≤ activePhi act u h / certQ act := by
      have hd := rat_div_nonneg (show 0 ≤ activePhi act u h - (1 / 2) * certQ act by grind) hqa_pos
      have heq : (activePhi act u h - (1 / 2) * certQ act) / certQ act =
          activePhi act u h / certQ act - 1 / 2 := by grind
      grind
    exact sqrtRat_ge_half_of_ge_half hD h2 hrat_lo
  exact ⟨fun i => ⟨(hterm i).1, (hterm i).2.1⟩, hact_half, by grind, by grind⟩

/-- Unified `curveZ` step monotonicity, step-size bound, and `h * z` non-increase
    for ANY valid step `(u₁, h₁) → (u₂, h₂)` with active index `act`. -/
private theorem curveZ_step_props {D N : Nat} (hD : 0 < D) (h2 : 2 ∣ D) (hN : 0 < N)
    (hD_ge : 10 * N ≤ D)
    (act : Fin 16) (u₁ h₁ u₂ h₂ : Rat)
    (hu_le : u₂ ≤ u₁) (hu_hi : u₁ ≤ 1)
    (hu_step : u₁ - u₂ ≤ (1 : Rat) / (N : Rat))
    (hh_lo : 0 ≤ h₂) (hh_le : h₂ ≤ h₁) (hh_hi : h₁ ≤ 1)
    (hh_step : h₁ - h₂ ≤ (10 : Rat) / (N : Rat))
    (hh2_pos : act.val ≠ 0 → (1 : Rat) / 50 ≤ h₂)
    (hz1_le1 : ∀ i : Fin 16, curveZ D act u₁ h₁ i ≤ 1)
    (hphi1_lo : (1 : Rat) / 2 * certQ act ≤ activePhi act u₁ h₁)
    (hphi2_hi : activePhi act u₂ h₂ ≤ certQ act)
    (hphi_mono : activePhi act u₁ h₁ ≤ activePhi act u₂ h₂)
    (hh2phi_mono : h₂ * h₂ * activePhi act u₂ h₂ ≤ h₁ * h₁ * activePhi act u₁ h₁) :
    ∀ i : Fin 16,
      curveZ D act u₁ h₁ i ≤ curveZ D act u₂ h₂ i ∧
      curveZ D act u₂ h₂ i - curveZ D act u₁ h₁ i ≤ (5001 : Rat) / (N : Rat) ∧
      h₂ * curveZ D act u₂ h₂ i - h₁ * curveZ D act u₁ h₁ i ≤ (1 : Rat) / (D : Rat) := by
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hinv_le : (1 : Rat) / (D : Rat) ≤ (1 : Rat) / (10 * (N : Rat)) := by
    have hD_rat : (10 : Rat) * (N : Rat) ≤ (D : Rat) := by
      have : ((10 * N : Nat) : Rat) ≤ (D : Rat) := by exact_mod_cast hD_ge
      grind
    have hd := rat_div_nonneg (show 0 ≤ (D : Rat) - 10 * (N : Rat) by grind)
      (Rat.mul_pos hDpos (by grind : (0 : Rat) < 10 * (N : Rat)))
    have heq : ((D : Rat) - 10 * (N : Rat)) / ((D : Rat) * (10 * (N : Rat))) =
        1 / (10 * (N : Rat)) - 1 / (D : Rat) := by grind
    grind
  have h10N_eq : (1 : Rat) / (10 * (N : Rat)) = (1 / 10) * (1 / (N : Rat)) := by grind
  have h3D_le : (3 : Rat) / (D : Rat) ≤ (1 : Rat) / (N : Rat) := by grind
  intro i
  have hqi_pos : 0 < certQ i := (cert_streams_basic.1 i).1
  have hqi_ne : certQ i ≠ 0 := by grind
  by_cases hgt : act.val < i.val
  · have hz1 : curveZ D act u₁ h₁ i = 1 := by unfold curveZ; simp [hgt]
    have hz2 : curveZ D act u₂ h₂ i = 1 := by unfold curveZ; simp [hgt]
    rw [hz1, hz2]
    have h1D : (0 : Rat) ≤ 1 / (D : Rat) := rat_div_nonneg (by grind) hDpos
    have h5N : (0 : Rat) ≤ 5001 / (N : Rat) := rat_div_nonneg (by grind) hNpos
    grind
  · by_cases hlt : i.val < act.val
    · have hact_ne : act.val ≠ 0 := by omega
      have hh2_ge : (1 : Rat) / 50 ≤ h₂ := hh2_pos hact_ne
      have hh2_p : 0 < h₂ := by grind
      have hh1_p : 0 < h₁ := by grind
      have hz1 : curveZ D act u₁ h₁ i = sqrtRat (certS i / (certQ i * h₁ * h₁)) D := by
        unfold curveZ; simp [hgt, hlt]
      have hz2 : curveZ D act u₂ h₂ i = sqrtRat (certS i / (certQ i * h₂ * h₂)) D := by
        unfold curveZ; simp [hgt, hlt]
      have hz1_le : sqrtRat (certS i / (certQ i * h₁ * h₁)) D ≤ 1 := by
        rw [← hz1]; exact hz1_le1 i
      rw [hz1, hz2]
      have hsi_pos : 0 < certS i := cert_streams_basic.2.1 i
      have h1_nn : 0 ≤ certS i / (certQ i * h₁ * h₁) :=
        rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi_pos hh1_p) hh1_p)
      have h2_nn : 0 ≤ certS i / (certQ i * h₂ * h₂) :=
        rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi_pos hh2_p) hh2_p)
      have hrat_le : certS i / (certQ i * h₁ * h₁) ≤ certS i / (certQ i * h₂ * h₂) := by
        have hsq := Rat.mul_nonneg (show 0 ≤ h₁ - h₂ by grind) (show 0 ≤ h₁ + h₂ by grind)
        have hden1 := Rat.mul_pos (Rat.mul_pos hqi_pos hh1_p) hh1_p
        have hden2 := Rat.mul_pos (Rat.mul_pos hqi_pos hh2_p) hh2_p
        have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ certS i by grind)
          (Rat.mul_nonneg (show 0 ≤ certQ i by grind) (show 0 ≤ h₁ * h₁ - h₂ * h₂ by grind)))
          (Rat.mul_pos hden1 hden2)
        have hn1 : certQ i * h₁ * h₁ ≠ 0 := by grind
        have hn2 : certQ i * h₂ * h₂ ≠ 0 := by grind
        have heq : certS i * (certQ i * (h₁ * h₁ - h₂ * h₂)) /
            ((certQ i * h₁ * h₁) * (certQ i * h₂ * h₂)) =
            certS i / (certQ i * h₂ * h₂) - certS i / (certQ i * h₁ * h₁) := by grind
        grind
      have hmono := sqrtRat_mono (D := D) hrat_le hD
      -- Key 3-line `(h₂ z₂)² ≤ (h₁ (z₁ + 1/D))²` bound!
      let z1 := sqrtRat (certS i / (certQ i * h₁ * h₁)) D
      let z2 := sqrtRat (certS i / (certQ i * h₂ * h₂)) D
      have hz1_nn : 0 ≤ z1 := sqrtRat_nonneg _ _
      have hz2_nn : 0 ≤ z2 := sqrtRat_nonneg _ _
      have hsq2 : z2 * z2 ≤ certS i / (certQ i * h₂ * h₂) := sqrtRat_sq_le h2_nn hD
      have hsq1 : certS i / (certQ i * h₁ * h₁) ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) := by
        have h := sqrtRatUp_sq_ge h1_nn hD
        rw [sqrtRatUp_eq_add _ hD] at h; exact h
      have hhz_sq : (h₂ * z2) * (h₂ * z2) ≤ (h₁ * (z1 + 1 / (D : Rat))) * (h₁ * (z1 + 1 / (D : Rat))) := by
        have hm2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₂ by grind))
          (show 0 ≤ certS i / (certQ i * h₂ * h₂) - z2 * z2 by grind)
        have hm1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₁ by grind) (show 0 ≤ h₁ by grind))
          (show 0 ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) - certS i / (certQ i * h₁ * h₁) by grind)
        have hc2 : h₂ * h₂ * (certS i / (certQ i * h₂ * h₂)) = certS i / certQ i := by
          have : h₂ * h₂ ≠ 0 := by have := Rat.mul_pos hh2_p hh2_p; grind
          grind
        have hc1 : h₁ * h₁ * (certS i / (certQ i * h₁ * h₁)) = certS i / certQ i := by
          have : h₁ * h₁ ≠ 0 := by have := Rat.mul_pos hh1_p hh1_p; grind
          grind
        grind
      have hhz_le : h₂ * z2 ≤ h₁ * (z1 + 1 / (D : Rat)) :=
        rat_le_of_sq_le (Rat.mul_nonneg (by grind) hz2_nn)
          (Rat.mul_nonneg (by grind) (by have := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos; grind))
          hhz_sq
      have hhz_diff : h₂ * z2 - h₁ * z1 ≤ 1 / (D : Rat) := by
        have := Rat.mul_nonneg (show 0 ≤ 1 - h₁ by grind) (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos)
        grind
      have hstep_z : z2 - z1 ≤ (5001 : Rat) / (N : Rat) := by
        have h1 : h₂ * (z2 - z1) ≤ (h₁ - h₂) * z1 + 1 / (D : Rat) := by grind
        have h2a := Rat.mul_nonneg (show 0 ≤ h₁ - h₂ by grind) (show 0 ≤ 1 - z1 by grind)
        have h3 : (1 : Rat) / 50 * (z2 - z1) ≤ h₂ * (z2 - z1) := by
          have := Rat.mul_nonneg (show 0 ≤ h₂ - 1 / 50 by grind) (show 0 ≤ z2 - z1 by grind); grind
        grind
      exact ⟨hmono, hstep_z, hhz_diff⟩
    · have heq_i : i = act := by apply Fin.ext; omega
      rw [heq_i, curveZ_eq_activePhi, curveZ_eq_activePhi]
      have hqa_pos : 0 < certQ act := (cert_streams_basic.1 act).1
      have hqa_ge : (8 : Rat) / 10000 ≤ certQ act := cert_streams_basic.2.2.2.2.2.2.2.2.2.2.2 act
      have hqa_ne : certQ act ≠ 0 := by grind
      have hrat1_lo : (1 : Rat) / 2 ≤ activePhi act u₁ h₁ / certQ act := by
        have hd := rat_div_nonneg (show 0 ≤ activePhi act u₁ h₁ - (1 / 2) * certQ act by grind) hqa_pos
        have heq : (activePhi act u₁ h₁ - (1 / 2) * certQ act) / certQ act =
            activePhi act u₁ h₁ / certQ act - 1 / 2 := by grind
        grind
      have hrat2_hi : activePhi act u₂ h₂ / certQ act ≤ 1 := by
        have hd := rat_div_nonneg (show 0 ≤ certQ act - activePhi act u₂ h₂ by grind) hqa_pos
        have heq : (certQ act - activePhi act u₂ h₂) / certQ act =
            1 - activePhi act u₂ h₂ / certQ act := by grind
        grind
      have hrat_le : activePhi act u₁ h₁ / certQ act ≤ activePhi act u₂ h₂ / certQ act := by
        have hd := rat_div_nonneg (show 0 ≤ activePhi act u₂ h₂ - activePhi act u₁ h₁ by grind) hqa_pos
        have heq : (activePhi act u₂ h₂ - activePhi act u₁ h₁) / certQ act =
            activePhi act u₂ h₂ / certQ act - activePhi act u₁ h₁ / certQ act := by grind
        grind
      have hmono := sqrtRat_mono (D := D) hrat_le hD
      let z1 := sqrtRat (activePhi act u₁ h₁ / certQ act) D
      let z2 := sqrtRat (activePhi act u₂ h₂ / certQ act) D
      have hz1_half : (1 : Rat) / 2 ≤ z1 := sqrtRat_ge_half_of_ge_half hD h2 hrat1_lo
      have hz2_half : (1 : Rat) / 2 ≤ z2 := by grind
      have hz1_nn : 0 ≤ z1 := by grind
      have hz2_nn : 0 ≤ z2 := by grind
      -- `h₂ z₂ - h₁ z₁ ≤ 1 / D` from `h₂² Φ₂ ≤ h₁² Φ₁`
      have hhz_diff : h₂ * z2 - h₁ * z1 ≤ 1 / (D : Rat) := by
        have hsq2 : z2 * z2 ≤ activePhi act u₂ h₂ / certQ act := sqrtRat_sq_le (by grind) hD
        have hsq1 : activePhi act u₁ h₁ / certQ act ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) := by
          have h := sqrtRatUp_sq_ge (x := activePhi act u₁ h₁ / certQ act) (by grind) hD
          rw [sqrtRatUp_eq_add _ hD] at h; exact h
        have hm2 := Rat.mul_nonneg (Rat.mul_nonneg hh_lo hh_lo)
          (show 0 ≤ activePhi act u₂ h₂ / certQ act - z2 * z2 by grind)
        have hm1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₁ by grind) (show 0 ≤ h₁ by grind))
          (show 0 ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) - activePhi act u₁ h₁ / certQ act by grind)
        have hdiv_mono : h₂ * h₂ * activePhi act u₂ h₂ / certQ act ≤
            h₁ * h₁ * activePhi act u₁ h₁ / certQ act := by
          have hd := rat_div_nonneg (show 0 ≤ h₁ * h₁ * activePhi act u₁ h₁ -
            h₂ * h₂ * activePhi act u₂ h₂ by grind) hqa_pos
          have heq : (h₁ * h₁ * activePhi act u₁ h₁ - h₂ * h₂ * activePhi act u₂ h₂) / certQ act =
              h₁ * h₁ * activePhi act u₁ h₁ / certQ act - h₂ * h₂ * activePhi act u₂ h₂ / certQ act := by
            grind
          grind
        have hsq : (h₂ * z2) * (h₂ * z2) ≤ (h₁ * (z1 + 1 / (D : Rat))) * (h₁ * (z1 + 1 / (D : Rat))) := by
          grind
        have hle := rat_le_of_sq_le (Rat.mul_nonneg hh_lo hz2_nn)
          (Rat.mul_nonneg (by grind) (by have := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos; grind))
          hsq
        have := Rat.mul_nonneg (show 0 ≤ 1 - h₁ by grind) (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos)
        grind
      -- `z2 - z1 ≤ (Φ₂ - Φ₁) / q_act + 3 / D ≤ (u₁ - u₂) / q_act + 3 / D ≤ 1251 / N ≤ 5001 / N`
      have hphi_diff : activePhi act u₂ h₂ - activePhi act u₁ h₁ ≤ u₁ - u₂ := by
        have hqdiff : u₂ * (1 - u₂) - u₁ * (1 - u₁) ≤ u₁ - u₂ := by
          have heq : u₂ * (1 - u₂) - u₁ * (1 - u₁) = (u₁ - u₂) * (u₁ + u₂ - 1) := by grind
          have h1 := Rat.mul_nonneg (show 0 ≤ u₁ - u₂ by grind) (show 0 ≤ 1 - (u₁ + u₂ - 1) by grind)
          grind
        unfold activePhi
        by_cases h0 : act.val = 0
        · simp only [h0, ite_true]; grind
        · simp only [h0, ite_false]
          have hh2_p : 0 < h₂ := by have := hh2_pos h0; grind
          have hh1_p : 0 < h₁ := by grind
          have hJ_nn : 0 ≤ knotJ act.castSucc := by
            rw [← fsum_certS_lt act]
            apply fsum_nonneg; intro k
            split
            · have := cert_streams_basic.2.1 k; grind
            · grind
          have hinv_diff : 0 ≤ knotJ act.castSucc / (h₂ * h₂) - knotJ act.castSucc / (h₁ * h₁) := by
            have hsq := Rat.mul_nonneg (show 0 ≤ h₁ - h₂ by grind) (show 0 ≤ h₁ + h₂ by grind)
            have hden := Rat.mul_pos (Rat.mul_pos hh1_p hh1_p) (Rat.mul_pos hh2_p hh2_p)
            have hd := rat_div_nonneg (Rat.mul_nonneg hJ_nn (show 0 ≤ h₁ * h₁ - h₂ * h₂ by grind)) hden
            have hn1 : h₁ * h₁ ≠ 0 := by have := Rat.mul_pos hh1_p hh1_p; grind
            have hn2 : h₂ * h₂ ≠ 0 := by have := Rat.mul_pos hh2_p hh2_p; grind
            have heq : knotJ act.castSucc * (h₁ * h₁ - h₂ * h₂) / ((h₁ * h₁) * (h₂ * h₂)) =
                knotJ act.castSucc / (h₂ * h₂) - knotJ act.castSucc / (h₁ * h₁) := by grind
            grind
          grind
      have hstep_z : z2 - z1 ≤ (5001 : Rat) / (N : Rat) := by
        have hsq2 : z2 * z2 ≤ activePhi act u₂ h₂ / certQ act := sqrtRat_sq_le (by grind) hD
        have hsq1 : activePhi act u₁ h₁ / certQ act ≤ z1 * z1 + 3 / (D : Rat) := by
          have := sqrtRat_sq_err_le_three (x := activePhi act u₁ h₁ / certQ act) (by grind) (by grind) hD
          grind
        have hdiff_sq : z2 * z2 - z1 * z1 ≤ (u₁ - u₂) / certQ act + 3 / (D : Rat) := by
          have hd := rat_div_nonneg (show 0 ≤ (u₁ - u₂) - (activePhi act u₂ h₂ - activePhi act u₁ h₁) by grind) hqa_pos
          have heq : ((u₁ - u₂) - (activePhi act u₂ h₂ - activePhi act u₁ h₁)) / certQ act =
              (u₁ - u₂) / certQ act - (activePhi act u₂ h₂ / certQ act - activePhi act u₁ h₁ / certQ act) := by
            grind
          grind
        have hdiv_q : (u₁ - u₂) / certQ act ≤ (1250 : Rat) / (N : Rat) := by
          have hd := rat_div_nonneg (show 0 ≤ 1 / (N : Rat) - (u₁ - u₂) by grind) hqa_pos
          have heq : (1 / (N : Rat) - (u₁ - u₂)) / certQ act =
              (1 / (N : Rat)) / certQ act - (u₁ - u₂) / certQ act := by grind
          have hd2 := rat_div_nonneg (show 0 ≤ certQ act - 8 / 10000 by grind)
            (Rat.mul_pos (Rat.mul_pos hqa_pos (by grind : (0 : Rat) < 8 / 10000)) hNpos)
          have heq2 : (certQ act - 8 / 10000) / (certQ act * (8 / 10000) * (N : Rat)) =
              1250 / (N : Rat) - (1 / (N : Rat)) / certQ act := by grind
          grind
        have hsum1 : z2 - z1 ≤ z2 * z2 - z1 * z1 := by
          have := Rat.mul_nonneg (show 0 ≤ z2 - z1 by grind) (show 0 ≤ z1 + z2 - 1 by grind)
          grind
        have h5001 : (1250 : Rat) / (N : Rat) + 1 / (N : Rat) ≤ (5001 : Rat) / (N : Rat) := by
          have := rat_div_nonneg (show 0 ≤ (3750 : Rat) by grind) hNpos; grind
        grind
      exact ⟨hmono, hstep_z, hhz_diff⟩

/-! ### Part 4B: Per-Segment State Invariants & Step Monotonicity / Lipschitz Bounds -/

/-- The rank-2 perturbation residual `δ = u(1 - u) - ∑ q_i z_i²`. -/
def certDelta (st : CertState) : Rat :=
  st.u * (1 - st.u) - fsum 16 (fun i => certQ i * st.z i * st.z i)

/-- The primary-row perturbation residual `w_err = (1 - h) u + (∑ (d_i - h)_+ q_i z_i²) / u - w`. -/
def certWerr (st : CertState) : Rat :=
  (1 - st.h) * st.u +
    fsum 16 (fun i => posPart (certDclip i - st.h) * certQ i * st.z i * st.z i) / st.u - st.w

private theorem certDscale_ge_10N {N : Nat} (hN : 0 < N) : 10 * N ≤ certDscale N := by
  unfold certDscale
  have h1 : 10 * N ≤ 1000000000000 * N := Nat.mul_le_mul_right N (by omega)
  have h2 : 1000000000000 * N * 1 ≤ 1000000000000 * N * N :=
    Nat.mul_le_mul_left (1000000000000 * N) hN
  omega

private theorem certDscale_even (N : Nat) : 2 ∣ certDscale N := by
  refine ⟨500000000000 * N * N, ?_⟩
  unfold certDscale; grind

private theorem knotJ16_exact : knotJ ⟨16, by omega⟩ = 108736479 / 6400000000 := by
  have hJ := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.1
  have hu := cert_knots_endpoints.2.2.2.2.1
  have hT : certT = 69 / 200 := rfl
  rw [hJ, hu, hT]; grind

private theorem certD_lt_T : certD < certT := by
  have hd := cert_params_basic.2.2.1
  have hT : certT = 69 / 200 := rfl
  grind

private theorem certA_bounds : (1 : Rat) / 2 < certA ∧ certA < 1 := by
  have ha := cert_params_basic.1
  grind

/-- State invariants for Phase 0 (`seg = 0`, `r ≤ N`). -/
private theorem phase0_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N) :
    let st := phase0State N r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    st.h = 1 ∧ st.w = 0 ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ (4 : Rat) / (D : Rat) ∧
    certWerr st = 0 := by
  dsimp only []
  let D := certDscale N
  have hD : 0 < D := certDscale_pos hN
  have h2 : 2 ∣ D := certDscale_even N
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hθ0 : (0 : Rat) ≤ (r : Rat) / (N : Rat) :=
    rat_div_nonneg (by have := natCast_le_rat (Nat.zero_le r); simp at this; exact this) hNpos
  have hθ1 : (r : Rat) / (N : Rat) ≤ 1 := by
    have hrle : (r : Rat) ≤ (N : Rat) := natCast_le_rat hr
    have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - (r : Rat) by grind) hNpos
    have hNne : (N : Rat) ≠ 0 := by grind
    have heq : ((N : Rat) - (r : Rat)) / (N : Rat) = 1 - (r : Rat) / (N : Rat) := by grind
    grind
  let θ : Rat := (r : Rat) / (N : Rat)
  have hθ2_0 : 0 ≤ θ * θ := Rat.mul_nonneg hθ0 hθ0
  have hθ2_1 : θ * θ ≤ 1 := by
    have := Rat.mul_nonneg hθ0 (show 0 ≤ 1 - θ by grind)
    grind
  have hJ : knotJ ⟨16, by omega⟩ = 108736479 / 6400000000 := knotJ16_exact
  have hrad_lo : (1 : Rat) / 2 ≤ 1 - 4 * θ * θ * knotJ ⟨16, by omega⟩ := by rw [hJ]; grind
  have hrad_hi : 1 - 4 * θ * θ * knotJ ⟨16, by omega⟩ ≤ 1 := by rw [hJ]; grind
  let R := sqrtRat (1 - 4 * θ * θ * knotJ ⟨16, by omega⟩) D
  have hR_lo : (1 : Rat) / 2 ≤ R := sqrtRat_ge_half_of_ge_half hD h2 hrad_lo
  have hR_hi : R ≤ 1 := by rw [← sqrtRat_one hD]; exact sqrtRat_mono hrad_hi hD
  have hu_lo : (1 : Rat) / 2 ≤ (1 + R) / 2 := by grind
  have hu_hi : (1 + R) / 2 ≤ 1 := by grind
  have hzInit_bounds : ∀ i : Fin 16,
      0 ≤ zInit D i ∧ zInit D i ≤ 1 ∧
      certS i - certQ i * (3 / (D : Rat)) ≤ certQ i * zInit D i * zInit D i ∧
      certQ i * zInit D i * zInit D i ≤ certS i := by
    intro i
    have hqi := (cert_streams_basic.1 i).1
    have hqi_ne : certQ i ≠ 0 := by grind
    have hsi := cert_streams_basic.2.1 i
    have hrat_lo : 0 ≤ certS i / certQ i := rat_div_nonneg (by grind) hqi
    have hrat_hi : certS i / certQ i ≤ 1 := by
      have := cert_streams_basic.2.2.2.2.2.2.1 i; grind
    have hz0 : 0 ≤ zInit D i := sqrtRat_nonneg _ _
    have hz1 : zInit D i ≤ 1 := by
      unfold zInit; rw [← sqrtRat_one hD]; exact sqrtRat_mono hrat_hi hD
    have hsq_le : zInit D i * zInit D i ≤ certS i / certQ i := sqrtRat_sq_le hrat_lo hD
    have hsq_ge : certS i / certQ i ≤ zInit D i * zInit D i + 3 / (D : Rat) := by
      have := sqrtRat_sq_err_le_three hrat_lo hrat_hi hD; unfold zInit; grind
    have hm1 := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
      (show 0 ≤ certS i / certQ i - zInit D i * zInit D i by grind)
    have hm2 := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
      (show 0 ≤ zInit D i * zInit D i + 3 / (D : Rat) - certS i / certQ i by grind)
    have hqeq : certQ i * (certS i / certQ i) = certS i := by grind
    grind
  have hz_bounds : ∀ i : Fin 16, 0 ≤ θ * zInit D i ∧ θ * zInit D i ≤ 1 := by
    intro i
    have ⟨h0, h1, _, _⟩ := hzInit_bounds i
    constructor
    · exact Rat.mul_nonneg hθ0 h0
    · have := Rat.mul_nonneg hθ0 (show 0 ≤ 1 - zInit D i by grind); grind
  have hR_sq_le : R * R ≤ 1 - 4 * θ * θ * knotJ ⟨16, by omega⟩ :=
    sqrtRat_sq_le (by grind) hD
  have hR_sq_ge : 1 - 4 * θ * θ * knotJ ⟨16, by omega⟩ ≤ R * R + 3 / (D : Rat) := by
    have := sqrtRat_sq_err_le_three (by grind) hrad_hi hD; dsimp only [R]; grind
  have hsum_hi : fsum 16 (fun i => certQ i * (θ * zInit D i) * (θ * zInit D i)) ≤
      θ * θ * knotJ ⟨16, by omega⟩ := by
    have heq : fsum 16 (fun i => certQ i * (θ * zInit D i) * (θ * zInit D i)) =
        θ * θ * fsum 16 (fun i => certQ i * zInit D i * zInit D i) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [heq, ← cert_streams_basic.2.2.2.2.2.2.2.2.1]
    have hle : fsum 16 (fun i => certQ i * zInit D i * zInit D i) ≤ fsum 16 certS := by
      apply fsum_le; intro i; exact (hzInit_bounds i).2.2.2
    have := Rat.mul_nonneg hθ2_0
      (show 0 ≤ fsum 16 certS - fsum 16 (fun i => certQ i * zInit D i * zInit D i) by grind)
    grind
  have hsum_lo : θ * θ * knotJ ⟨16, by omega⟩ - (3 : Rat) / (4 * (D : Rat)) ≤
      fsum 16 (fun i => certQ i * (θ * zInit D i) * (θ * zInit D i)) := by
    have heq : fsum 16 (fun i => certQ i * (θ * zInit D i) * (θ * zInit D i)) =
        θ * θ * fsum 16 (fun i => certQ i * zInit D i * zInit D i) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [heq]
    have hle : fsum 16 (fun i => certS i - certQ i * (3 / (D : Rat))) ≤
        fsum 16 (fun i => certQ i * zInit D i * zInit D i) := by
      apply fsum_le; intro i; exact (hzInit_bounds i).2.2.1
    have hsum_sub : fsum 16 (fun i => certS i - certQ i * (3 / (D : Rat))) =
        knotJ ⟨16, by omega⟩ - (3 : Rat) / (4 * (D : Rat)) := by
      rw [fsum_sub, cert_streams_basic.2.2.2.2.2.2.2.2.1]
      have hq : fsum 16 (fun i => certQ i * (3 / (D : Rat))) =
          (3 / (D : Rat)) * fsum 16 certQ := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hq, cert_streams_basic.2.2.2.2.2.2.2.1]; grind
    rw [hsum_sub] at hle
    have hmul := Rat.mul_nonneg hθ2_0
      (show 0 ≤ fsum 16 (fun i => certQ i * zInit D i * zInit D i) -
        (knotJ ⟨16, by omega⟩ - 3 / (4 * (D : Rat))) by grind)
    have herr := Rat.mul_nonneg (show 0 ≤ 1 - θ * θ by grind)
      (rat_div_nonneg (show 0 ≤ (3 : Rat) by grind) (by grind : (0 : Rat) < 4 * (D : Rat)))
    grind
  have hdelta_lo : 0 ≤ certDelta (phase0State N r) := by
    unfold certDelta phase0State; dsimp only []
    have hu_eq : (1 + R) / 2 * (1 - (1 + R) / 2) = (1 - R * R) / 4 := by grind
    grind
  have hdelta_hi : certDelta (phase0State N r) ≤ (4 : Rat) / (D : Rat) := by
    unfold certDelta phase0State; dsimp only []
    have hu_eq : (1 + R) / 2 * (1 - (1 + R) / 2) = (1 - R * R) / 4 := by grind
    have h4 : (3 : Rat) / (4 * (D : Rat)) + (3 : Rat) / (4 * (D : Rat)) ≤ 4 / (D : Rat) := by
      have hd := rat_div_nonneg (show 0 ≤ (10 : Rat) by grind) (by grind : (0 : Rat) < 4 * (D : Rat))
      have heq : (10 : Rat) / (4 * (D : Rat)) =
          4 / (D : Rat) - ((3 : Rat) / (4 * (D : Rat)) + (3 : Rat) / (4 * (D : Rat))) := by grind
      grind
    have hdiv4 : (3 : Rat) / (D : Rat) / 4 = 3 / (4 * (D : Rat)) := by grind
    grind
  have hwerr : certWerr (phase0State N r) = 0 := by
    unfold certWerr phase0State; dsimp only []
    have hzero : fsum 16 (fun i => posPart (certDclip i - 1) * certQ i * (θ * zInit D i) * (θ * zInit D i)) = 0 := by
      rw [← fsum_zero 16]; apply fsum_congr; intro i
      have hd := (cert_streams_basic.2.2.2.2.1 i).2
      have hd1 : certDclip i ≤ 1 := by have := cert_params_basic.2.2.1; grind
      have hp : posPart (certDclip i - 1) = 0 := by unfold posPart; split <;> grind
      rw [hp]; grind
    rw [hzero]; grind
  exact ⟨hu_lo, hu_hi, rfl, rfl, hz_bounds, hdelta_lo, hdelta_hi, hwerr⟩

/-- Step monotonicity and Lipschitz bounds for Phase 0 (`seg = 0`, `r < N`). -/
private theorem phase0_step {N r : Nat} (hN : 0 < N) (hr : r < N) :
    let s1 := phase0State N r
    let s2 := phase0State N (r + 1)
    s2.u ≤ s1.u ∧ s1.u - s2.u ≤ (1 : Rat) / (N : Rat) ∧
    s2.h ≤ s1.h ∧ s1.h - s2.h = 0 ∧
    s1.w ≤ s2.w ∧ s2.w - s1.w = 0 ∧
    (∀ i : Fin 16, s1.z i ≤ s2.z i ∧ s2.z i - s1.z i ≤ (1 : Rat) / (N : Rat)) := by
  dsimp only []
  let D := certDscale N
  have hD : 0 < D := certDscale_pos hN
  have h2 : 2 ∣ D := certDscale_even N
  have hD_ge : 10 * N ≤ D := certDscale_ge_10N hN
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hDne : (D : Rat) ≠ 0 := by grind
  let θ1 : Rat := (r : Rat) / (N : Rat)
  let θ2 : Rat := ((r + 1 : Nat) : Rat) / (N : Rat)
  have hθ_diff : θ2 - θ1 = 1 / (N : Rat) := by
    have h1 : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
    dsimp only [θ1, θ2]; rw [h1]; grind
  have hθ1_0 : 0 ≤ θ1 :=
    rat_div_nonneg (by have := natCast_le_rat (Nat.zero_le r); simp at this; exact this) hNpos
  have hθ2_0 : 0 ≤ θ2 :=
    rat_div_nonneg (by have := natCast_le_rat (Nat.zero_le (r + 1)); grind) hNpos
  have hθ2_1 : θ2 ≤ 1 := by
    have hle : ((r + 1 : Nat) : Rat) ≤ (N : Rat) := natCast_le_rat (by omega)
    have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - ((r + 1 : Nat) : Rat) by grind) hNpos
    have heq : ((N : Rat) - ((r + 1 : Nat) : Rat)) / (N : Rat) = 1 - θ2 := by dsimp only [θ2]; grind
    grind
  have hθ1_1 : θ1 ≤ 1 := by
    have hpos : (0 : Rat) ≤ 1 / (N : Rat) := rat_div_nonneg (by grind) hNpos
    grind
  have hθ1_sq : 0 ≤ θ1 * θ1 ∧ θ1 * θ1 ≤ 1 :=
    ⟨Rat.mul_nonneg hθ1_0 hθ1_0, by have := Rat.mul_nonneg hθ1_0 (show 0 ≤ 1 - θ1 by grind); grind⟩
  have hθ2_sq : 0 ≤ θ2 * θ2 ∧ θ2 * θ2 ≤ 1 :=
    ⟨Rat.mul_nonneg hθ2_0 hθ2_0, by have := Rat.mul_nonneg hθ2_0 (show 0 ≤ 1 - θ2 by grind); grind⟩
  have hθ_sq : 0 ≤ θ2 * θ2 - θ1 * θ1 ∧ θ2 * θ2 - θ1 * θ1 ≤ 2 / (N : Rat) := by
    have hsum_nn : 0 ≤ θ2 + θ1 := by grind
    have hsum_le : θ2 + θ1 ≤ 2 := by grind
    have hprod : θ2 * θ2 - θ1 * θ1 = (θ2 - θ1) * (θ2 + θ1) := by grind
    rw [hprod, hθ_diff]
    constructor
    · exact Rat.mul_nonneg (rat_div_nonneg (by grind) hNpos) hsum_nn
    · have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hNpos)
        (show 0 ≤ 2 - (θ2 + θ1) by grind)
      grind
  have hJ : knotJ ⟨16, by omega⟩ = 108736479 / 6400000000 := knotJ16_exact
  have hrad_le : 1 - 4 * θ2 * θ2 * knotJ ⟨16, by omega⟩ ≤ 1 - 4 * θ1 * θ1 * knotJ ⟨16, by omega⟩ := by
    rw [hJ]; grind
  let R1 := sqrtRat (1 - 4 * θ1 * θ1 * knotJ ⟨16, by omega⟩) D
  let R2 := sqrtRat (1 - 4 * θ2 * θ2 * knotJ ⟨16, by omega⟩) D
  have hR_mono : R2 ≤ R1 := sqrtRat_mono hrad_le hD
  have hR1_lo : (1 : Rat) / 2 ≤ R1 := sqrtRat_ge_half_of_ge_half hD h2 (by rw [hJ]; grind)
  have hR2_lo : (1 : Rat) / 2 ≤ R2 := sqrtRat_ge_half_of_ge_half hD h2 (by rw [hJ]; grind)
  have hR1_sq : R1 * R1 ≤ 1 - 4 * θ1 * θ1 * knotJ ⟨16, by omega⟩ :=
    sqrtRat_sq_le (by rw [hJ]; grind) hD
  have hR2_sq : 1 - 4 * θ2 * θ2 * knotJ ⟨16, by omega⟩ ≤ R2 * R2 + 3 / (D : Rat) := by
    have := sqrtRat_sq_err_le_three (x := 1 - 4 * θ2 * θ2 * knotJ ⟨16, by omega⟩)
      (by rw [hJ]; grind) (by rw [hJ]; grind) hD
    dsimp only [R2]; grind
  have h3D : (3 : Rat) / (D : Rat) ≤ (1 : Rat) / (N : Rat) := by
    have hDN : (10 : Rat) * (N : Rat) ≤ (D : Rat) := by
      have := natCast_le_rat hD_ge; simp at this; grind
    have hd := rat_div_nonneg (show 0 ≤ (D : Rat) - 3 * (N : Rat) by grind) (Rat.mul_pos hDpos hNpos)
    have heq : ((D : Rat) - 3 * (N : Rat)) / ((D : Rat) * (N : Rat)) =
        1 / (N : Rat) - 3 / (D : Rat) := by grind
    grind
  have hu_step : (1 + R1) / 2 - (1 + R2) / 2 ≤ 1 / (N : Rat) := by
    have hdiff_sq : R1 * R1 - R2 * R2 ≤ 8 * knotJ ⟨16, by omega⟩ / (N : Rat) + 3 / (D : Rat) := by
      have h1 : 4 * (θ2 * θ2 - θ1 * θ1) * knotJ ⟨16, by omega⟩ ≤ 8 * knotJ ⟨16, by omega⟩ / (N : Rat) := by
        rw [hJ]; grind
      grind
    have h8J : 8 * knotJ ⟨16, by omega⟩ / (N : Rat) ≤ 1 / (N : Rat) := by
      have hd := rat_div_nonneg (show 0 ≤ 1 - 8 * knotJ ⟨16, by omega⟩ by rw [hJ]; grind) hNpos
      have heq : (1 - 8 * knotJ ⟨16, by omega⟩) / (N : Rat) =
          1 / (N : Rat) - 8 * knotJ ⟨16, by omega⟩ / (N : Rat) := by grind
      grind
    have hlin : R1 - R2 ≤ R1 * R1 - R2 * R2 := by
      have := Rat.mul_nonneg (show 0 ≤ R1 - R2 by grind) (show 0 ≤ R1 + R2 - 1 by grind)
      grind
    grind
  refine ⟨by unfold phase0State; dsimp only []; grind,
          by unfold phase0State; dsimp only []; exact hu_step,
          by unfold phase0State; grind, by unfold phase0State; grind,
          by unfold phase0State; grind, by unfold phase0State; grind, ?_⟩
  intro i
  unfold phase0State; dsimp only []
  have hqi := (cert_streams_basic.1 i).1
  have hsi := cert_streams_basic.2.1 i
  have hrat_hi : certS i / certQ i ≤ 1 := by have := cert_streams_basic.2.2.2.2.2.2.1 i; grind
  have hz0 : 0 ≤ zInit D i := sqrtRat_nonneg _ _
  have hz1 : zInit D i ≤ 1 := by unfold zInit; rw [← sqrtRat_one hD]; exact sqrtRat_mono hrat_hi hD
  have hdiff : θ2 * zInit D i - θ1 * zInit D i = (1 / (N : Rat)) * zInit D i := by grind
  rw [show ((r + 1 : Nat) : Rat) / (N : Rat) * zInit D i - (r : Rat) / (N : Rat) * zInit D i =
      (1 / (N : Rat)) * zInit D i from hdiff]
  constructor
  · have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hNpos) hz0; grind
  · have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hNpos)
      (show 0 ≤ 1 - zInit D i by grind)
    grind

/-- State invariants for Phase 1 (`seg = 1`, `r ≤ N`). -/
private theorem phase1_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N) :
    let st := phase1State N r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    certT ≤ st.h ∧ st.h ≤ 1 ∧
    0 ≤ st.w ∧ st.w ≤ certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ (4 : Rat) / (D : Rat) ∧
    -(3 * (N : Rat) / (D : Rat)) ≤ certWerr st ∧ certWerr st ≤ 0 ∧
    0 ≤ st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ∧
    st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ≤ (1 : Rat) / (D : Rat) := by
  dsimp only []
  let D := certDscale N
  have hD : 0 < D := certDscale_pos hN
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hrle : (r : Rat) ≤ (N : Rat) := natCast_le_rat hr
  have hr0 : (0 : Rat) ≤ (r : Rat) := by have := natCast_le_rat (Nat.zero_le r); grind
  let θ : Rat := (r : Rat) / (N : Rat)
  have hθ0 : 0 ≤ θ := rat_div_nonneg hr0 hNpos
  have hθ1 : θ ≤ 1 := by
    have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - (r : Rat) by grind) hNpos
    have heq : ((N : Rat) - (r : Rat)) / (N : Rat) = 1 - θ := by dsimp only [θ]; grind
    grind
  let h : Rat := 1 - (1 - certT) * θ
  have hT_val : certT = 69 / 200 := rfl
  have hh_lo : certT ≤ h := by dsimp only [h]; rw [hT_val]; grind
  have hh_hi : h ≤ 1 := by dsimp only [h]; rw [hT_val]; grind
  have hh_pos : 0 < h := by grind
  have hh2_pos : 0 < h * h := Rat.mul_pos hh_pos hh_pos
  have hh2_ne : h * h ≠ 0 := by grind
  have hT2_pos : 0 < certT * certT := by rw [hT_val]; grind
  have hJ_exact : knotJ ⟨16, by omega⟩ = 108736479 / 6400000000 := knotJ16_exact
  have hJ_at_T : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
    rw [hJ_exact, hT_val]; grind
  have hrad_ge : (1 - certT) * (1 - certT) ≤ 1 - 4 * knotJ ⟨16, by omega⟩ / (h * h) := by
    rw [← hJ_at_T]
    have hsq : 0 ≤ h * h - certT * certT := by
      have := Rat.mul_nonneg (show 0 ≤ h - certT by grind) (show 0 ≤ h + certT by grind); grind
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
      (Rat.mul_pos hh2_pos hT2_pos)
    have hT2_ne : certT * certT ≠ 0 := by grind
    have heq : 4 * knotJ ⟨16, by omega⟩ * (h * h - certT * certT) / ((h * h) * (certT * certT)) =
        4 * knotJ ⟨16, by omega⟩ / (certT * certT) - 4 * knotJ ⟨16, by omega⟩ / (h * h) := by grind
    grind
  have hrad_le1 : 1 - 4 * knotJ ⟨16, by omega⟩ / (h * h) ≤ 1 := by
    have := rat_div_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hh2_pos
    grind
  let R := sqrtRat (1 - 4 * knotJ ⟨16, by omega⟩ / (h * h)) D
  have hR_ge_1mT : 1 - certT ≤ R := by
    have hkpos : 0 < 5000000000 * N * N := Nat.mul_pos (Nat.mul_pos (by omega) hN) hN
    have hsq_eq : sqrtRat ((1 - certT) * (1 - certT)) D = 1 - certT := by
      have hD200 : D = 200 * (5000000000 * N * N) := certDscale_div200 N
      have h131 : 1 - certT = ((131 : Nat) : Rat) / ((200 : Nat) : Rat) := by rw [hT_val]; grind
      rw [hD200, h131]
      exact sqrtRat_rat_sq 131 200 (5000000000 * N * N) (by omega) hkpos
    rw [← hsq_eq]
    exact sqrtRat_mono hrad_ge hD
  have hR_le1 : R ≤ 1 := by rw [← sqrtRat_one hD]; exact sqrtRat_mono hrad_le1 hD
  let u : Rat := (1 + R) / 2
  have hu_lo : (1 : Rat) / 2 ≤ u := by dsimp only [u]; rw [hT_val] at hR_ge_1mT; grind
  have hu_hi : u ≤ 1 := by dsimp only [u]; grind
  have hR_sq_le : R * R ≤ 1 - 4 * knotJ ⟨16, by omega⟩ / (h * h) :=
    sqrtRat_sq_le (by rw [hT_val] at hrad_ge; grind) hD
  have hR_sq_ge : 1 - 4 * knotJ ⟨16, by omega⟩ / (h * h) ≤ R * R + 3 / (D : Rat) := by
    have := sqrtRat_sq_err_le_three (x := 1 - 4 * knotJ ⟨16, by omega⟩ / (h * h))
      (by rw [hT_val] at hrad_ge; grind) hrad_le1 hD
    dsimp only [R]; grind
  have hu_id : u * (1 - u) = (1 - R * R) / 4 := by dsimp only [u]; grind
  have huJ_lo : 0 ≤ u * (1 - u) - knotJ ⟨16, by omega⟩ / (h * h) := by rw [hu_id]; grind
  have huJ_hi : u * (1 - u) - knotJ ⟨16, by omega⟩ / (h * h) ≤ (1 : Rat) / (D : Rat) := by
    rw [hu_id]
    have h34 : (3 : Rat) / (4 * (D : Rat)) ≤ 1 / (D : Rat) := by
      have hd := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) (by grind : (0 : Rat) < 4 * (D : Rat))
      have heq : (1 : Rat) / (4 * (D : Rat)) = 1 / (D : Rat) - 3 / (4 * (D : Rat)) := by grind
      grind
    have hdiv : (3 : Rat) / (D : Rat) / 4 = 3 / (4 * (D : Rat)) := by grind
    grind
  -- `(1 - h) * u ≤ certA` from `upper_w_almost_mono` at `(h, certT, J_16, R, 1 - certT, 0)`!
  have h1mhu_le_a : (1 - h) * u ≤ certA := by
    have hmono := upper_w_almost_mono (h₁ := h) (h₂ := certT) (J := knotJ ⟨16, by omega⟩)
      (R₁ := R) (R₂ := 1 - certT) (ε := 0)
      (by grind) hh_lo hh_hi (by rw [hJ_exact]; grind) (by grind)
      hR_ge_1mT (by grind) hR_sq_le (by rw [hJ_at_T]; grind) (by grind)
    have ha_eq : (1 - certT) * ((1 + (1 - certT)) / 2) = certA := by unfold certA; grind
    dsimp only [u]; grind
  have h1mhu_nn : 0 ≤ (1 - h) * u := Rat.mul_nonneg (by grind) (by grind)
  have hr3D_nn : 0 ≤ (r : Rat) * (3 / (D : Rat)) :=
    Rat.mul_nonneg hr0 (rat_div_nonneg (by grind) hDpos)
  have hr3D_le : (r : Rat) * (3 / (D : Rat)) ≤ 3 * (N : Rat) / (D : Rat) := by
    have := Rat.mul_nonneg (show 0 ≤ (N : Rat) - (r : Rat) by grind)
      (rat_div_nonneg (show 0 ≤ (3 : Rat) by grind) hDpos)
    grind
  let w : Rat := rmin certA ((1 - h) * u + (r : Rat) * (3 / (D : Rat)))
  have hw_lo : (1 - h) * u ≤ w := by dsimp only [w]; unfold rmin; split <;> grind
  have hw_hi : w ≤ certA := by dsimp only [w]; unfold rmin; split <;> grind
  have hw_ub : w ≤ (1 - h) * u + 3 * (N : Rat) / (D : Rat) := by
    dsimp only [w]; unfold rmin; split <;> grind
  have hz_props : ∀ i : Fin 16,
      let zi := sqrtRat (certS i / (certQ i * h * h)) D
      0 ≤ zi ∧ zi ≤ 1 ∧
      certS i / (h * h) - certQ i * (3 / (D : Rat)) ≤ certQ i * zi * zi ∧
      certQ i * zi * zi ≤ certS i / (h * h) := by
    intro i; dsimp only []
    have hqi := (cert_streams_basic.1 i).1
    have hqi_ne : certQ i ≠ 0 := by grind
    have hsi := cert_streams_basic.2.1 i
    have hki_le : knotH i.succ ≤ h := by
      have h16 : knotH ⟨16, by omega⟩ = certT := cert_knots_endpoints.2.2.2.1
      have hmono := knotH_mono (i := i.succ) (j := ⟨16, by omega⟩) (by simp [Fin.succ]; omega)
      grind
    have hki_pos : 0 < knotH i.succ := by
      have := cert_knots_ordered.2.2.2.2.2.2 i; grind
    have hsq_le : knotH i.succ * knotH i.succ ≤ h * h := by
      have := Rat.mul_nonneg (show 0 ≤ h - knotH i.succ by grind) (show 0 ≤ h + knotH i.succ by grind)
      grind
    have hrat_nn : 0 ≤ certS i / (certQ i * h * h) :=
      rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi hh_pos) hh_pos)
    have hrat_le1 : certS i / (certQ i * h * h) ≤ 1 := by
      have hbase := (cert_streams_basic.2.2.2.2.2.1 i).2
      have hden1 : 0 < certQ i * knotH i.succ * knotH i.succ :=
        Rat.mul_pos (Rat.mul_pos hqi hki_pos) hki_pos
      have hden2 : 0 < certQ i * h * h := Rat.mul_pos (Rat.mul_pos hqi hh_pos) hh_pos
      have hd := rat_div_nonneg
        (Rat.mul_nonneg (show 0 ≤ certS i by grind)
          (Rat.mul_nonneg (show 0 ≤ certQ i by grind)
            (show 0 ≤ h * h - knotH i.succ * knotH i.succ by grind)))
        (Rat.mul_pos hden1 hden2)
      have hn1 : certQ i * knotH i.succ * knotH i.succ ≠ 0 := by grind
      have hn2 : certQ i * h * h ≠ 0 := by grind
      have heq : certS i * (certQ i * (h * h - knotH i.succ * knotH i.succ)) /
          ((certQ i * knotH i.succ * knotH i.succ) * (certQ i * h * h)) =
          certS i / (certQ i * knotH i.succ * knotH i.succ) - certS i / (certQ i * h * h) := by grind
      grind
    have hz0 : 0 ≤ sqrtRat (certS i / (certQ i * h * h)) D := sqrtRat_nonneg _ _
    have hz1 : sqrtRat (certS i / (certQ i * h * h)) D ≤ 1 := by
      rw [← sqrtRat_one hD]; exact sqrtRat_mono hrat_le1 hD
    have hsq1 := sqrtRat_sq_le hrat_nn hD
    have hsq2 := sqrtRat_sq_err_le_three hrat_nn hrat_le1 hD
    have hm1 := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
      (show 0 ≤ certS i / (certQ i * h * h) -
        sqrtRat (certS i / (certQ i * h * h)) D * sqrtRat (certS i / (certQ i * h * h)) D by grind)
    have hm2 := Rat.mul_nonneg (show 0 ≤ certQ i by grind)
      (show 0 ≤ sqrtRat (certS i / (certQ i * h * h)) D * sqrtRat (certS i / (certQ i * h * h)) D +
        3 / (D : Rat) - certS i / (certQ i * h * h) by grind)
    have hqeq : certQ i * (certS i / (certQ i * h * h)) = certS i / (h * h) := by grind
    grind
  have hsum_hi : fsum 16 (fun i => certQ i * sqrtRat (certS i / (certQ i * h * h)) D *
      sqrtRat (certS i / (certQ i * h * h)) D) ≤ knotJ ⟨16, by omega⟩ / (h * h) := by
    have hle : fsum 16 (fun i => certQ i * sqrtRat (certS i / (certQ i * h * h)) D *
        sqrtRat (certS i / (certQ i * h * h)) D) ≤ fsum 16 (fun i => certS i / (h * h)) := by
      apply fsum_le; intro i; exact (hz_props i).2.2.2
    have hS : fsum 16 (fun i => certS i / (h * h)) = knotJ ⟨16, by omega⟩ / (h * h) := by
      rw [← cert_streams_basic.2.2.2.2.2.2.2.2.1]
      have h1 : fsum 16 (fun i => certS i / (h * h)) = (1 / (h * h)) * fsum 16 certS := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [h1]; grind
    grind
  have hsum_lo : knotJ ⟨16, by omega⟩ / (h * h) - (3 : Rat) / (4 * (D : Rat)) ≤
      fsum 16 (fun i => certQ i * sqrtRat (certS i / (certQ i * h * h)) D *
        sqrtRat (certS i / (certQ i * h * h)) D) := by
    have hle : fsum 16 (fun i => certS i / (h * h) - certQ i * (3 / (D : Rat))) ≤
        fsum 16 (fun i => certQ i * sqrtRat (certS i / (certQ i * h * h)) D *
          sqrtRat (certS i / (certQ i * h * h)) D) := by
      apply fsum_le; intro i; exact (hz_props i).2.2.1
    have hS : fsum 16 (fun i => certS i / (h * h) - certQ i * (3 / (D : Rat))) =
        knotJ ⟨16, by omega⟩ / (h * h) - (3 : Rat) / (4 * (D : Rat)) := by
      rw [fsum_sub]
      have h1 : fsum 16 (fun i => certS i / (h * h)) = knotJ ⟨16, by omega⟩ / (h * h) := by
        rw [← cert_streams_basic.2.2.2.2.2.2.2.2.1]
        have h' : fsum 16 (fun i => certS i / (h * h)) = (1 / (h * h)) * fsum 16 certS := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
        rw [h']; grind
      have h2 : fsum 16 (fun i => certQ i * (3 / (D : Rat))) = (3 : Rat) / (4 * (D : Rat)) := by
        have h' : fsum 16 (fun i => certQ i * (3 / (D : Rat))) = (3 / (D : Rat)) * fsum 16 certQ := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
        rw [h', cert_streams_basic.2.2.2.2.2.2.2.1]; grind
      rw [h1, h2]
    grind
  have hdelta_lo : 0 ≤ certDelta (phase1State N r) := by
    unfold certDelta phase1State; dsimp only []; grind
  have hdelta_hi : certDelta (phase1State N r) ≤ (4 : Rat) / (D : Rat) := by
    unfold certDelta phase1State; dsimp only []
    have h4 : (1 : Rat) / (D : Rat) + (3 : Rat) / (4 * (D : Rat)) ≤ 4 / (D : Rat) := by
      have hd := rat_div_nonneg (show 0 ≤ (9 : Rat) by grind) (by grind : (0 : Rat) < 4 * (D : Rat))
      have heq : (9 : Rat) / (4 * (D : Rat)) =
          4 / (D : Rat) - ((1 : Rat) / (D : Rat) + (3 : Rat) / (4 * (D : Rat))) := by grind
      grind
    grind
  have hwerr_eq : certWerr (phase1State N r) = (1 - h) * u - w := by
    unfold certWerr phase1State; dsimp only []
    have hzero : fsum 16 (fun i => posPart (certDclip i - h) * certQ i *
        sqrtRat (certS i / (certQ i * h * h)) D * sqrtRat (certS i / (certQ i * h * h)) D) = 0 := by
      rw [← fsum_zero 16]; apply fsum_congr; intro i
      have hd := (cert_streams_basic.2.2.2.2.1 i).2
      have hdT := certD_lt_T
      have hp : posPart (certDclip i - h) = 0 := by unfold posPart; split <;> grind
      rw [hp]; grind
    rw [hzero]; grind
  have hw0 : 0 ≤ w := by grind
  exact ⟨hu_lo, hu_hi, hh_lo, hh_hi, hw0, hw_hi,
         fun i => ⟨(hz_props i).1, (hz_props i).2.1⟩,
         hdelta_lo, hdelta_hi, by rw [hwerr_eq]; grind, by rw [hwerr_eq]; grind, huJ_lo, huJ_hi⟩

/-- Step monotonicity, Lipschitz bounds, and `h * z` upper increment for Phase 1 (`seg = 1`, `r < N`). -/
private theorem phase1_step {N r : Nat} (hN : 0 < N) (hr : r < N) :
    let s1 := phase1State N r
    let s2 := phase1State N (r + 1)
    let D := certDscale N
    s2.u ≤ s1.u ∧ s1.u - s2.u ≤ (10 : Rat) / (N : Rat) ∧
    s2.h ≤ s1.h ∧ s1.h - s2.h ≤ (1 : Rat) / (N : Rat) ∧
    s1.w ≤ s2.w ∧ s2.w - s1.w ≤ (2 : Rat) / (N : Rat) ∧
    (∀ i : Fin 16,
      s1.z i ≤ s2.z i ∧
      s2.z i - s1.z i ≤ (4 : Rat) / (N : Rat) ∧
      s2.h * s2.z i - s1.h * s1.z i ≤ (1 : Rat) / (D : Rat)) := by
  dsimp only []
  let D := certDscale N
  have hD : 0 < D := certDscale_pos hN
  have hD_ge : 10 * N ≤ D := certDscale_ge_10N hN
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat hD
  have hDne : (D : Rat) ≠ 0 := by grind
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hinv1 := phase1_inv hN (by omega : r ≤ N)
  have hinv2 := phase1_inv hN (by omega : r + 1 ≤ N)
  let h1 : Rat := (phase1State N r).h
  let h2 : Rat := (phase1State N (r + 1)).h
  have hT_val : certT = 69 / 200 := rfl
  have hh_diff : h1 - h2 = (1 - certT) / (N : Rat) := by
    dsimp only [h1, h2]; unfold phase1State; dsimp only []
    have h1r : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
    rw [h1r]; grind
  have hh_le : h2 ≤ h1 := by
    have := rat_div_nonneg (show 0 ≤ 1 - certT by rw [hT_val]; grind) hNpos; grind
  have hh_step : h1 - h2 ≤ 1 / (N : Rat) := by
    have hd := rat_div_nonneg (show 0 ≤ certT by rw [hT_val]; grind) hNpos
    have heq : certT / (N : Rat) = 1 / (N : Rat) - (1 - certT) / (N : Rat) := by grind
    grind
  have hh1_lo : certT ≤ h1 := hinv1.2.2.1
  have hh1_hi : h1 ≤ 1 := hinv1.2.2.2.1
  have hh2_lo : certT ≤ h2 := hinv2.2.2.1
  have hh2_hi : h2 ≤ 1 := hinv2.2.2.2.1
  have hh1_pos : 0 < h1 := by rw [hT_val] at hh1_lo; grind
  have hh2_pos : 0 < h2 := by rw [hT_val] at hh2_lo; grind
  have hJ_exact : knotJ ⟨16, by omega⟩ = 108736479 / 6400000000 := knotJ16_exact
  let R1 := sqrtRat (1 - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1)) D
  let R2 := sqrtRat (1 - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2)) D
  have hR_mono : R2 ≤ R1 := by
    apply sqrtRat_mono _ hD
    have hsq := Rat.mul_nonneg (show 0 ≤ h1 - h2 by grind) (show 0 ≤ h1 + h2 by grind)
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
      (Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) (Rat.mul_pos hh2_pos hh2_pos))
    have hn1 : h1 * h1 ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
    have hn2 : h2 * h2 ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
    have heq : 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) / ((h1 * h1) * (h2 * h2)) =
        4 * knotJ ⟨16, by omega⟩ / (h2 * h2) - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) := by grind
    grind
  have hR1_ge : 1 - certT ≤ R1 := by
    have hkpos : 0 < 5000000000 * N * N := Nat.mul_pos (Nat.mul_pos (by omega) hN) hN
    have hsq_eq : sqrtRat ((1 - certT) * (1 - certT)) D = 1 - certT := by
      have hD200 : D = 200 * (5000000000 * N * N) := certDscale_div200 N
      have h131 : 1 - certT = ((131 : Nat) : Rat) / ((200 : Nat) : Rat) := by rw [hT_val]; grind
      rw [hD200, h131]
      exact sqrtRat_rat_sq 131 200 (5000000000 * N * N) (by omega) hkpos
    rw [← hsq_eq]
    apply sqrtRat_mono _ hD
    have hJ_at_T : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
      rw [hJ_exact, hT_val]; grind
    rw [← hJ_at_T]
    have hsq := Rat.mul_nonneg (show 0 ≤ h1 - certT by grind) (show 0 ≤ h1 + certT by grind)
    have hT2 : 0 < certT * certT := by rw [hT_val]; grind
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
      (Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) hT2)
    have hn1 : h1 * h1 ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
    have hTn : certT * certT ≠ 0 := by grind
    have heq : 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - certT * certT) / ((h1 * h1) * (certT * certT)) =
        4 * knotJ ⟨16, by omega⟩ / (certT * certT) - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) := by grind
    grind
  have hR2_ge : 1 - certT ≤ R2 := by
    have hkpos : 0 < 5000000000 * N * N := Nat.mul_pos (Nat.mul_pos (by omega) hN) hN
    have hsq_eq : sqrtRat ((1 - certT) * (1 - certT)) D = 1 - certT := by
      have hD200 : D = 200 * (5000000000 * N * N) := certDscale_div200 N
      have h131 : 1 - certT = ((131 : Nat) : Rat) / ((200 : Nat) : Rat) := by rw [hT_val]; grind
      rw [hD200, h131]
      exact sqrtRat_rat_sq 131 200 (5000000000 * N * N) (by omega) hkpos
    rw [← hsq_eq]
    apply sqrtRat_mono _ hD
    have hJ_at_T : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
      rw [hJ_exact, hT_val]; grind
    rw [← hJ_at_T]
    have hsq := Rat.mul_nonneg (show 0 ≤ h2 - certT by grind) (show 0 ≤ h2 + certT by grind)
    have hT2 : 0 < certT * certT := by rw [hT_val]; grind
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
      (Rat.mul_pos (Rat.mul_pos hh2_pos hh2_pos) hT2)
    have hn2 : h2 * h2 ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
    have hTn : certT * certT ≠ 0 := by grind
    have heq : 4 * knotJ ⟨16, by omega⟩ * (h2 * h2 - certT * certT) / ((h2 * h2) * (certT * certT)) =
        4 * knotJ ⟨16, by omega⟩ / (certT * certT) - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) := by grind
    grind
  have hR1_sq : R1 * R1 ≤ 1 - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) := by
    apply sqrtRat_sq_le _ hD
    have hJ_at_T : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
      rw [hJ_exact, hT_val]; grind
    have hsq := Rat.mul_nonneg (show 0 ≤ h1 - certT by grind) (show 0 ≤ h1 + certT by grind)
    have hT2 : 0 < certT * certT := by rw [hT_val]; grind
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
      (Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) hT2)
    have hn1 : h1 * h1 ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
    have hTn : certT * certT ≠ 0 := by grind
    have heq : 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - certT * certT) / ((h1 * h1) * (certT * certT)) =
        4 * knotJ ⟨16, by omega⟩ / (certT * certT) - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) := by grind
    have hnn : 0 ≤ (1 - certT) * (1 - certT) := Rat.mul_nonneg (by rw [hT_val]; grind) (by rw [hT_val]; grind)
    grind
  have hR2_sq : 1 - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) ≤ R2 * R2 + 3 / (D : Rat) := by
    have hrad0 : 0 ≤ 1 - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) := by
      have hJ_at_T : 1 - 4 * knotJ ⟨16, by omega⟩ / (certT * certT) = (1 - certT) * (1 - certT) := by
        rw [hJ_exact, hT_val]; grind
      have hsq := Rat.mul_nonneg (show 0 ≤ h2 - certT by grind) (show 0 ≤ h2 + certT by grind)
      have hT2 : 0 < certT * certT := by rw [hT_val]; grind
      have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hsq)
        (Rat.mul_pos (Rat.mul_pos hh2_pos hh2_pos) hT2)
      have hn2 : h2 * h2 ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
      have hTn : certT * certT ≠ 0 := by grind
      have heq : 4 * knotJ ⟨16, by omega⟩ * (h2 * h2 - certT * certT) / ((h2 * h2) * (certT * certT)) =
          4 * knotJ ⟨16, by omega⟩ / (certT * certT) - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) := by grind
      have hnn : 0 ≤ (1 - certT) * (1 - certT) := Rat.mul_nonneg (by rw [hT_val]; grind) (by rw [hT_val]; grind)
      grind
    have hrad1 : 1 - 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) ≤ 1 := by
      have := rat_div_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind)
        (Rat.mul_pos hh2_pos hh2_pos)
      grind
    have := sqrtRat_sq_err_le_three hrad0 hrad1 hD
    dsimp only [R2]; grind
  have h3D_le_1N : (3 : Rat) / (D : Rat) ≤ (1 : Rat) / (N : Rat) := by
    have hDN : (10 : Rat) * (N : Rat) ≤ (D : Rat) := by
      have := natCast_le_rat hD_ge; simp at this; grind
    have hd := rat_div_nonneg (show 0 ≤ (D : Rat) - 3 * (N : Rat) by grind) (Rat.mul_pos hDpos hNpos)
    have heq : ((D : Rat) - 3 * (N : Rat)) / ((D : Rat) * (N : Rat)) =
        1 / (N : Rat) - 3 / (D : Rat) := by grind
    grind
  have hu1_eq : (phase1State N r).u = (1 + R1) / 2 := rfl
  have hu2_eq : (phase1State N (r + 1)).u = (1 + R2) / 2 := rfl
  have hw1_eq : (phase1State N r).w = rmin certA ((1 - h1) * (phase1State N r).u + (r : Rat) * (3 / (D : Rat))) := rfl
  have hw2_eq : (phase1State N (r + 1)).w = rmin certA ((1 - h2) * (phase1State N (r + 1)).u + ((r + 1 : Nat) : Rat) * (3 / (D : Rat))) := rfl
  have hu_le : (phase1State N (r + 1)).u ≤ (phase1State N r).u := by
    rw [hu1_eq, hu2_eq]; grind
  have hu_step : (phase1State N r).u - (phase1State N (r + 1)).u ≤ (10 : Rat) / (N : Rat) := by
    have hu_diff : (phase1State N r).u - (phase1State N (r + 1)).u = (R1 - R2) / 2 := by
      rw [hu1_eq, hu2_eq]; grind
    rw [hu_diff]
    have hden_ge : (1 : Rat) / 81 ≤ (h1 * h1) * (h2 * h2) := by
      have h1_ge : (1 : Rat) / 3 ≤ h1 := by rw [hT_val] at hh1_lo; grind
      have h2_ge : (1 : Rat) / 3 ≤ h2 := by rw [hT_val] at hh2_lo; grind
      have h1sq : (1 : Rat) / 9 ≤ h1 * h1 := by
        have := Rat.mul_nonneg (show 0 ≤ h1 - 1 / 3 by grind) (show 0 ≤ h1 + 1 / 3 by grind); grind
      have h2sq : (1 : Rat) / 9 ≤ h2 * h2 := by
        have := Rat.mul_nonneg (show 0 ≤ h2 - 1 / 3 by grind) (show 0 ≤ h2 + 1 / 3 by grind); grind
      have := Rat.mul_nonneg (show 0 ≤ h1 * h1 - 1 / 9 by grind) (show 0 ≤ h2 * h2 by grind)
      have := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 9 by grind) (show 0 ≤ h2 * h2 - 1 / 9 by grind)
      grind
    have hinv_diff : 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) ≤
        18 / (N : Rat) := by
      have hnum : 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) ≤ 2 / (9 * (N : Rat)) := by
        have h12 : h1 * h1 - h2 * h2 ≤ 2 / (N : Rat) := by
          have := Rat.mul_nonneg (show 0 ≤ h1 - h2 by grind) (show 0 ≤ 2 - (h1 + h2) by grind)
          have := Rat.mul_nonneg (show 0 ≤ (2 : Rat) by grind) (show 0 ≤ 1 / (N : Rat) - (h1 - h2) by grind)
          grind
        have := Rat.mul_nonneg (show 0 ≤ 4 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind)
          (show 0 ≤ 2 / (N : Rat) - (h1 * h1 - h2 * h2) by grind)
        have hJle : 4 * knotJ ⟨16, by omega⟩ * (2 / (N : Rat)) ≤ 2 / (9 * (N : Rat)) := by
          have hd := rat_div_nonneg (show 0 ≤ 2 / 9 - 8 * knotJ ⟨16, by omega⟩ by rw [hJ_exact]; grind) hNpos
          have heq : (2 / 9 - 8 * knotJ ⟨16, by omega⟩) / (N : Rat) =
              2 / (9 * (N : Rat)) - 4 * knotJ ⟨16, by omega⟩ * (2 / (N : Rat)) := by grind
          grind
        grind
      have hden_pos : 0 < (h1 * h1) * (h2 * h2) :=
        Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) (Rat.mul_pos hh2_pos hh2_pos)
      have hden_ne : (h1 * h1) * (h2 * h2) ≠ 0 := by grind
      have hn1 : h1 * h1 ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
      have hn2 : h2 * h2 ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
      have heq : 4 * knotJ ⟨16, by omega⟩ / (h2 * h2) - 4 * knotJ ⟨16, by omega⟩ / (h1 * h1) =
          4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) / ((h1 * h1) * (h2 * h2)) := by grind
      rw [heq]
      have hmul : 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) ≤ 18 / (N : Rat) * ((h1 * h1) * (h2 * h2)) := by
        have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (18 : Rat) by grind) hNpos)
          (show 0 ≤ (h1 * h1) * (h2 * h2) - 1 / 81 by grind)
        have h29 : (18 : Rat) / (N : Rat) * ((1 : Rat) / 81) = 2 / (9 * (N : Rat)) := by grind
        grind
      have hd := rat_div_nonneg (show 0 ≤ 18 / (N : Rat) * ((h1 * h1) * (h2 * h2)) -
          4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) by grind) hden_pos
      have heq2 : (18 / (N : Rat) * ((h1 * h1) * (h2 * h2)) -
          4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2)) / ((h1 * h1) * (h2 * h2)) =
          18 / (N : Rat) - 4 * knotJ ⟨16, by omega⟩ * (h1 * h1 - h2 * h2) / ((h1 * h1) * (h2 * h2)) := by grind
      grind
    have hlin : R1 - R2 ≤ R1 * R1 - R2 * R2 := by
      have := Rat.mul_nonneg (show 0 ≤ R1 - R2 by grind)
        (show 0 ≤ R1 + R2 - 1 by rw [hT_val] at hR1_ge hR2_ge; grind)
      grind
    have h19 : (19 : Rat) / (N : Rat) ≤ (20 : Rat) / (N : Rat) := by
      have := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hNpos; grind
    grind
  -- `w` monotonicity via `upper_w_almost_mono` with `ε = 3 / D`!
  have hw_raw_mono : (1 - h1) * (phase1State N r).u + (r : Rat) * (3 / (D : Rat)) ≤
      (1 - h2) * (phase1State N (r + 1)).u + ((r + 1 : Nat) : Rat) * (3 / (D : Rat)) := by
    have hm := upper_w_almost_mono (h₁ := h1) (h₂ := h2) (J := knotJ ⟨16, by omega⟩)
      (R₁ := R1) (R₂ := R2) (ε := 3 / (D : Rat))
      hh2_lo hh_le hh1_hi (by rw [hJ_exact]; grind) (by grind)
      hR1_ge hR2_ge hR1_sq hR2_sq (rat_div_nonneg (by grind) hDpos)
    have h1r : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
    have hu1_eq : (phase1State N r).u = (1 + R1) / 2 := rfl
    have hu2_eq : (phase1State N (r + 1)).u = (1 + R2) / 2 := rfl
    rw [h1r, hu1_eq, hu2_eq]; grind
  have hw_mono : (phase1State N r).w ≤ (phase1State N (r + 1)).w := by
    rw [hw1_eq, hw2_eq]; unfold rmin
    split <;> split <;> grind
  have hw_step : (phase1State N (r + 1)).w - (phase1State N r).w ≤ (2 : Rat) / (N : Rat) := by
    have hraw_diff : ((1 - h2) * (phase1State N (r + 1)).u + ((r + 1 : Nat) : Rat) * (3 / (D : Rat))) -
        ((1 - h1) * (phase1State N r).u + (r : Rat) * (3 / (D : Rat))) ≤ 2 / (N : Rat) := by
      have h1r : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
      have hsub : (1 - h2) * (phase1State N (r + 1)).u - (1 - h1) * (phase1State N r).u =
          (h1 - h2) * (phase1State N r).u - (1 - h2) * ((phase1State N r).u - (phase1State N (r + 1)).u) := by
        grind
      have hterm1 : (h1 - h2) * (phase1State N r).u ≤ h1 - h2 := by
        have := Rat.mul_nonneg (show 0 ≤ h1 - h2 by grind) (show 0 ≤ 1 - (phase1State N r).u by exact by have := hinv1.2.1; grind)
        grind
      have hterm2 : 0 ≤ (1 - h2) * ((phase1State N r).u - (phase1State N (r + 1)).u) :=
        Rat.mul_nonneg (by grind) (by grind)
      rw [h1r]; grind
    rw [hw1_eq, hw2_eq]; unfold rmin
    split <;> split <;> grind
  refine ⟨hu_le, hu_step, hh_le, hh_step, hw_mono, hw_step, ?_⟩
  intro i
  have hz1_eq : (phase1State N r).z i = sqrtRat (certS i / (certQ i * h1 * h1)) D := rfl
  have hz2_eq : (phase1State N (r + 1)).z i = sqrtRat (certS i / (certQ i * h2 * h2)) D := rfl
  rw [hz1_eq, hz2_eq]
  have hqi := (cert_streams_basic.1 i).1
  have hqi_ne : certQ i ≠ 0 := by grind
  have hsi := cert_streams_basic.2.1 i
  have hrat_mono : certS i / (certQ i * h1 * h1) ≤ certS i / (certQ i * h2 * h2) := by
    have hsq := Rat.mul_nonneg (show 0 ≤ h1 - h2 by grind) (show 0 ≤ h1 + h2 by grind)
    have hden1 : 0 < certQ i * h1 * h1 := Rat.mul_pos (Rat.mul_pos hqi hh1_pos) hh1_pos
    have hden2 : 0 < certQ i * h2 * h2 := Rat.mul_pos (Rat.mul_pos hqi hh2_pos) hh2_pos
    have hd := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ certS i by grind)
      (Rat.mul_nonneg (show 0 ≤ certQ i by grind) hsq)) (Rat.mul_pos hden1 hden2)
    have hn1 : certQ i * h1 * h1 ≠ 0 := by grind
    have hn2 : certQ i * h2 * h2 ≠ 0 := by grind
    have hn12 : certQ i * h1 * h1 * (certQ i * h2 * h2) ≠ 0 := by
      have := Rat.mul_pos hden1 hden2; grind
    have heq : certS i * (certQ i * (h1 * h1 - h2 * h2)) / ((certQ i * h1 * h1) * (certQ i * h2 * h2)) =
        certS i / (certQ i * h2 * h2) - certS i / (certQ i * h1 * h1) := by grind
    grind
  have hz_mono : sqrtRat (certS i / (certQ i * h1 * h1)) D ≤ sqrtRat (certS i / (certQ i * h2 * h2)) D :=
    sqrtRat_mono hrat_mono hD
  have hhz_diff : h2 * sqrtRat (certS i / (certQ i * h2 * h2)) D -
      h1 * sqrtRat (certS i / (certQ i * h1 * h1)) D ≤ (1 : Rat) / (D : Rat) := by
    let z1 := sqrtRat (certS i / (certQ i * h1 * h1)) D
    let z2 := sqrtRat (certS i / (certQ i * h2 * h2)) D
    have hz1_0 : 0 ≤ z1 := sqrtRat_nonneg _ _
    have hz2_0 : 0 ≤ z2 := sqrtRat_nonneg _ _
    have hsq2 : z2 * z2 ≤ certS i / (certQ i * h2 * h2) :=
      sqrtRat_sq_le (rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi hh2_pos) hh2_pos)) hD
    have hlt1 : certS i / (certQ i * h1 * h1) ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) := by
      have h := sqrtRat_sq_err (x := certS i / (certQ i * h1 * h1))
        (rat_div_nonneg (by grind) (Rat.mul_pos (Rat.mul_pos hqi hh1_pos) hh1_pos)) hD
      dsimp only [z1] at h ⊢
      have hexp : (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) - z1 * z1 = (2 * z1 + 1 / (D : Rat)) / (D : Rat) := by
        grind
      grind
    have hh2_sq : (h2 * z2) * (h2 * z2) ≤ certS i / certQ i := by
      have hm := Rat.mul_nonneg (show 0 ≤ h2 * h2 by exact Rat.mul_nonneg (by grind) (by grind))
        (show 0 ≤ certS i / (certQ i * h2 * h2) - z2 * z2 by grind)
      have hh2ne : h2 * h2 ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
      have heq : h2 * h2 * (certS i / (certQ i * h2 * h2)) = certS i / certQ i := by grind
      grind
    have hh1_sq : certS i / certQ i ≤ (h1 * (z1 + 1 / (D : Rat))) * (h1 * (z1 + 1 / (D : Rat))) := by
      have hm := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ h1) (by grind : 0 ≤ h1))
        (show 0 ≤ (z1 + 1 / (D : Rat)) * (z1 + 1 / (D : Rat)) - certS i / (certQ i * h1 * h1) by grind)
      have hh1ne : h1 * h1 ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
      have heq : h1 * h1 * (certS i / (certQ i * h1 * h1)) = certS i / certQ i := by grind
      grind
    have hle_prod : h2 * z2 ≤ h1 * (z1 + 1 / (D : Rat)) :=
      rat_le_of_sq_le (Rat.mul_nonneg (by grind) hz2_0)
        (Rat.mul_nonneg (by grind) (by have := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos; grind))
        (by grind)
    have h1D : h1 * (1 / (D : Rat)) ≤ 1 / (D : Rat) := by
      have := Rat.mul_nonneg (show 0 ≤ 1 - h1 by grind) (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos)
      grind
    grind
  have hz_step : sqrtRat (certS i / (certQ i * h2 * h2)) D -
      sqrtRat (certS i / (certQ i * h1 * h1)) D ≤ (4 : Rat) / (N : Rat) := by
    let z1 := sqrtRat (certS i / (certQ i * h1 * h1)) D
    let z2 := sqrtRat (certS i / (certQ i * h2 * h2)) D
    have hz1_le1 : z1 ≤ 1 := (hinv1.2.2.2.2.2.2.1 i).2
    have hmul_bd : h2 * (z2 - z1) ≤ 1 / (N : Rat) + 1 / (D : Rat) := by
      have hhz_nn := Rat.mul_nonneg (show 0 ≤ h1 - h2 by grind) (show 0 ≤ 1 - z1 by grind)
      have heq : h2 * (z2 - z1) = (h2 * z2 - h1 * z1) + (h1 - h2) * z1 := by grind
      grind
    have h2_ge : (1 : Rat) / 3 ≤ h2 := by rw [hT_val] at hh2_lo; grind
    have hmul_ge : (1 : Rat) / 3 * (z2 - z1) ≤ h2 * (z2 - z1) := by
      have := Rat.mul_nonneg (show 0 ≤ h2 - 1 / 3 by grind) (show 0 ≤ z2 - z1 by grind); grind
    grind
  exact ⟨hz_mono, hz_step, hhz_diff⟩

/-! ### Part 4C: Upper-Curve & Lower-Curve Active-Stream Monotonicity + Upper-Segment Proofs -/

private theorem curveU_mono {h₁ h₂ : Rat} (h1_0 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) (h2_1 : h₂ < 1) :
    curveU h₁ ≤ curveU h₂ := by
  by_cases heq : h₁ = h₂
  · rw [heq]; grind
  · have hlt : h₁ < h₂ := by grind
    have := (curveU_secant_concave h1_0 hlt h2_1).1
    grind

private theorem curveH_mono {u₁ u₂ : Rat} (hu₁ : (1 : Rat) / 2 ≤ u₁) (h12 : u₁ ≤ u₂) :
    curveH u₁ ≤ curveH u₂ := by
  by_cases heq : u₁ = u₂
  · rw [heq]; grind
  · have hlt : u₁ < u₂ := by grind
    have hc := (curveH_secant_concave hu₁ hlt).1
    have hp := curveH'_pos (u := u₂) (by grind)
    have := Rat.mul_pos hp (show 0 < u₂ - u₁ by grind)
    grind

private theorem curveU_bounds {h : Rat} (hlo : certD ≤ h) (hhi : h ≤ certT) :
    (1 : Rat) / 2 ≤ curveU h ∧ curveU h ≤ 1 := by
  have hD0 : (0 : Rat) < certD := by
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
    have := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
    grind
  have hT_lt1 : certT < 1 := by unfold certT; grind
  have hlo_u : certUd ≤ curveU h := by
    rw [← cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact curveU_mono (by grind) hlo (by grind)
  have hhi_u : curveU h ≤ knotU ⟨16, by omega⟩ := by
    have h16 : curveU certT = knotU ⟨16, by omega⟩ := by
      rw [← cert_knots_endpoints.2.2.2.1]
      exact curveU_knotH_upper ⟨16, by omega⟩ (by simp)
    rw [← h16]
    exact curveU_mono (by grind) hhi hT_lt1
  have hud_lo : (1 : Rat) / 2 ≤ certUd := by
    have h1 := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := (cert_knots_ordered.2.2.1 ⟨10, by omega⟩).1
    grind
  have hu16_hi : knotU ⟨16, by omega⟩ ≤ 1 := (cert_knots_ordered.2.2.1 ⟨16, by omega⟩).2
  grind

private theorem curveH_bounds {u : Rat} (hlo : (1 : Rat) / 2 ≤ u) (hhi : u ≤ certUd) :
    0 ≤ curveH u ∧ curveH u ≤ certD := by
  have h0 : curveH ((1 : Rat) / 2) = 0 := by
    rw [← cert_knots_endpoints.2.1, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
    exact cert_knots_endpoints.1
  have h1 : curveH certUd = certD := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hge := curveH_mono (show (1 : Rat) / 2 ≤ 1 / 2 by grind) hlo
  have hle := curveH_mono hlo hhi
  grind

private theorem upper_tangent_mono {h₁ h₂ : Rat} (h1_lo : certD ≤ h₁) (h12 : h₁ ≤ h₂) (h2_hi : h₂ ≤ certT) :
    tangentJ h₁ (curveU h₁) (curveH'Upper h₁) ≤ tangentJ h₂ (curveU h₂) (curveH'Upper h₂) ∧
    tangentP h₂ (curveU h₂) (curveH'Upper h₂) ≤ tangentP h₁ (curveU h₁) (curveH'Upper h₁) := by
  by_cases heq : h₁ = h₂
  · rw [heq]; exact ⟨by grind, by grind⟩
  · have hlt : h₁ < h₂ := by grind
    have hD_pos : (0 : Rat) < certD := by
      have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
      have := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
      grind
    have hT_lt1 : certT < 1 := by unfold certT; grind
    have hc := curveU_secant_concave (by grind) hlt (by grind)
    have hu1 := (curveU_bounds h1_lo (by grind)).1
    have hsto := secant_tangent_ordering hu1 hc.1 (by grind) hlt
      (curveH'Upper_pos (by grind)) (curveH'Upper_pos (by grind)) hc.2.1 hc.2.2
    exact ⟨by grind, by grind⟩

private theorem lower_tangent_mono {u₁ u₂ : Rat} (hu₁ : (1 : Rat) / 2 ≤ u₁) (hh₁ : 0 < curveH u₁)
    (h12 : u₁ ≤ u₂) :
    tangentJ (curveH u₁) u₁ (curveH' u₁) ≤ tangentJ (curveH u₂) u₂ (curveH' u₂) ∧
    tangentP (curveH u₂) u₂ (curveH' u₂) ≤ tangentP (curveH u₁) u₁ (curveH' u₁) := by
  by_cases heq : u₁ = u₂
  · rw [heq]; exact ⟨by grind, by grind⟩
  · have hlt : u₁ < u₂ := by grind
    have hc := curveH_secant_concave hu₁ hlt
    have hp1 := curveH'_pos hu₁
    have hp2 := curveH'_pos (u := u₂) (by grind)
    have hh_lt : curveH u₁ < curveH u₂ := by
      have := Rat.mul_pos hp2 (show 0 < u₂ - u₁ by grind); grind
    have hsto := secant_tangent_ordering hu₁ hlt hh₁ hh_lt hp1 hp2 hc.1 hc.2
    exact ⟨by grind, by grind⟩

private theorem activePhi_at_upper_knot (act : Fin 16) :
    activePhi act (knotU act.succ) (knotH act.succ) =
      certS act / (knotH act.succ * knotH act.succ) := by
  unfold activePhi
  have hpt := cert_knots_ordered.2.2.2.2.2.1 act.succ
  have hh_pos : (1 : Rat) / 50 ≤ knotH act.succ := cert_knots_ordered.2.2.2.2.2.2 act
  have hhsq_ne : knotH act.succ * knotH act.succ ≠ 0 := by
    have := Rat.mul_pos (show 0 < knotH act.succ by grind) (show 0 < knotH act.succ by grind); grind
  by_cases h0 : act.val = 0
  · simp only [h0, ite_true]
    have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
    rw [hact0] at hpt hhsq_ne ⊢
    have h1 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
    have h2 : (⟨0, by omega⟩ : Fin 16).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
    have hS0 : certS ⟨0, by omega⟩ = knotJ ⟨1, by omega⟩ := by
      unfold certS; rw [h1, h2, cert_knots_endpoints.2.2.2.2.2.2.2.2.1]; grind
    rw [h1] at hpt hhsq_ne ⊢; rw [hS0]; grind
  · simp only [h0, ite_false]
    have hS : certS act = knotJ act.succ - knotJ act.castSucc := rfl
    rw [hS]; grind

private theorem activePhi_at_lower_knot (act : Fin 16) :
    activePhi act (knotU act.castSucc) (knotH act.castSucc) = certQ act := by
  unfold activePhi
  have hQ : certQ act = knotP act.castSucc - knotP act.succ := rfl
  by_cases h0 : act.val = 0
  · simp only [h0, ite_true]
    have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
    rw [hact0] at hQ ⊢
    have h1 : (⟨0, by omega⟩ : Fin 16).castSucc = ⟨0, by omega⟩ := by apply Fin.ext; rfl
    have h2 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
    rw [h1, h2] at hQ; rw [h1, cert_knots_endpoints.2.1]
    have hp0 := cert_knots_endpoints.2.2.2.2.2.1
    grind
  · simp only [h0, ite_false]
    have hpt := cert_knots_ordered.2.2.2.2.2.1 act.castSucc
    have hpred : ∃ j : Fin 16, act.castSucc = j.succ :=
      ⟨⟨act.val - 1, by omega⟩, by apply Fin.ext; simp; omega⟩
    rcases hpred with ⟨j, hj⟩
    have hh_pos : (1 : Rat) / 50 ≤ knotH act.castSucc := by
      rw [hj]; exact cert_knots_ordered.2.2.2.2.2.2 j
    have hhsq_ne : knotH act.castSucc * knotH act.castSucc ≠ 0 := by
      have := Rat.mul_pos (show 0 < knotH act.castSucc by grind) (show 0 < knotH act.castSucc by grind); grind
    grind

private theorem activePhi_upper_knot_ge_half (act : Fin 16) :
    (1 : Rat) / 2 * certQ act ≤ activePhi act (knotU act.succ) (knotH act.succ) := by
  rw [activePhi_at_upper_knot]
  have hbase := (cert_streams_basic.2.2.2.2.2.1 act).1
  have hq := (cert_streams_basic.1 act).1
  have hqne : certQ act ≠ 0 := by grind
  have hh_pos : (1 : Rat) / 50 ≤ knotH act.succ := cert_knots_ordered.2.2.2.2.2.2 act
  have hhsq_ne : knotH act.succ * knotH act.succ ≠ 0 := by
    have := Rat.mul_pos (show 0 < knotH act.succ by grind) (show 0 < knotH act.succ by grind); grind
  have hm := Rat.mul_nonneg (show 0 ≤ certQ act by grind)
    (show 0 ≤ certS act / (certQ act * knotH act.succ * knotH act.succ) - 1 / 2 by grind)
  have heq : certQ act * (certS act / (certQ act * knotH act.succ * knotH act.succ)) =
      certS act / (knotH act.succ * knotH act.succ) := by grind
  grind

/-- Zero-calculus monotonicity of `activePhi` and `h² activePhi` along the upper curve (`seg = 2..7`). -/
private theorem upper_activePhi_mono {act : Fin 16} (hact : 10 ≤ act.val)
    {h₁ h₂ : Rat} (h1_d : certD ≤ h₁) (h1_k : knotH act.castSucc ≤ h₁)
    (h12 : h₁ ≤ h₂) (h2_hi : h₂ ≤ knotH act.succ) :
    activePhi act (curveU h₂) h₂ ≤ activePhi act (curveU h₁) h₁ ∧
    h₁ * h₁ * activePhi act (curveU h₁) h₁ ≤ h₂ * h₂ * activePhi act (curveU h₂) h₂ := by
  by_cases heq : h₁ = h₂
  · rw [heq]; exact ⟨by grind, by grind⟩
  · have hlt : h₁ < h₂ := by grind
    have hact_ne : act.val ≠ 0 := by omega
    have hD_pos : (0 : Rat) < certD := by
      have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
      have := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
      grind
    have h2_T : h₂ ≤ certT := by
      have := (cert_knots_ordered.2.2.2.1 act.succ).2; grind
    have hT_lt1 : certT < 1 := by unfold certT; grind
    have hc := curveU_secant_concave (by grind) hlt (by grind)
    have hu1 := (curveU_bounds h1_d (by grind)).1
    have hsto := secant_tangent_ordering hu1 hc.1 (by grind) hlt
      (curveH'Upper_pos (by grind)) (curveH'Upper_pos (by grind)) hc.2.1 hc.2.2
    have hJ_le : knotJ act.castSucc ≤ secantJ h₁ (curveU h₁) h₂ (curveU h₂) := by
      have hJ_1 : knotJ act.castSucc ≤ tangentJ h₁ (curveU h₁) (curveH'Upper h₁) := by
        by_cases h10 : act.val = 10
        · have hact10 : act.castSucc = ⟨10, by omega⟩ := by apply Fin.ext; simp [Fin.castSucc]; omega
          rw [hact10]
          have hbp := cert_breakpoint_tangent_ordering.2.2.2.2.2.2.2.2.1
          have htm := (upper_tangent_mono (show certD ≤ certD by grind) h1_d (by grind)).1
          rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] at htm
          grind
        · have h11 : 11 ≤ act.castSucc.val := by simp [Fin.castSucc]; omega
          have htm := (upper_tangent_mono (by
            have h11_ge := knotH_mono (i := ⟨11, by omega⟩) (j := act.castSucc) h11
            have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1
            grind) h1_k (by grind)).1
          have hJ_knot : knotJ act.castSucc =
              tangentJ (knotH act.castSucc) (curveU (knotH act.castSucc))
                (curveH'Upper (knotH act.castSucc)) := by
            unfold knotJ knotH'
            have hnot : ¬ (act.castSucc.val ≤ 10) := by omega
            simp only [hnot, ite_false]
            rw [curveU_knotH_upper act.castSucc h11]
          rw [hJ_knot]; exact htm
      grind
    have hP_le : knotP act.succ ≤ secantP h₁ (curveU h₁) h₂ (curveU h₂) := by
      have h11 : 11 ≤ act.succ.val := by simp [Fin.succ]; omega
      have htm := (upper_tangent_mono (by grind) h2_hi (cert_knots_ordered.2.2.2.1 act.succ).2).2
      have hP_knot : knotP act.succ =
          tangentP (knotH act.succ) (curveU (knotH act.succ)) (curveH'Upper (knotH act.succ)) := by
        unfold knotP knotH'
        have hnot : ¬ (act.succ.val ≤ 10) := by omega
        simp only [hnot, ite_false]
        rw [curveU_knotH_upper act.succ h11]
      rw [hP_knot]; grind
    have hti := tangent_interp_step (by grind) hlt hJ_le hP_le
    unfold activePhi; simp only [hact_ne, ite_false]
    exact hti

/-- Zero-calculus monotonicity of `activePhi` and `h² activePhi` along the lower curve (`seg = 8..18`). -/
private theorem lower_activePhi_mono {act : Fin 16} (hact : act.val ≤ 10)
    {u₁ u₂ : Rat} (h1_k : knotU act.castSucc ≤ u₁)
    (h12 : u₁ ≤ u₂) (h2_d : u₂ ≤ certUd) (h2_k : u₂ ≤ knotU act.succ) :
    activePhi act u₂ (curveH u₂) ≤ activePhi act u₁ (curveH u₁) ∧
    curveH u₁ * curveH u₁ * activePhi act u₁ (curveH u₁) ≤
      curveH u₂ * curveH u₂ * activePhi act u₂ (curveH u₂) := by
  by_cases heq : u₁ = u₂
  · rw [heq]; exact ⟨by grind, by grind⟩
  · have hlt : u₁ < u₂ := by grind
    have hu1_half : (1 : Rat) / 2 ≤ u₁ := by
      have := (cert_knots_ordered.2.2.1 act.castSucc).1; grind
    have hP_le_u2 : knotP act.succ ≤ tangentP (curveH u₂) u₂ (curveH' u₂) := by
      by_cases h10 : act.val = 10
      · have hsucc11 : act.succ = ⟨11, by omega⟩ := by apply Fin.ext; simp [Fin.succ]; omega
        rw [hsucc11]
        have hbp := cert_breakpoint_tangent_ordering.2.2.1
        have hh2_pos : 0 < curveH u₂ := by
          have h0 : curveH ((1 : Rat) / 2) = 0 := by
            rw [← cert_knots_endpoints.2.1, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
            exact cert_knots_endpoints.1
          have hc := (curveH_secant_concave (show (1 : Rat) / 2 ≤ 1 / 2 by grind) (by grind : (1 : Rat) / 2 < u₂)).1
          have := Rat.mul_pos (curveH'_pos (u := u₂) (by grind)) (show 0 < u₂ - 1 / 2 by grind)
          grind
        have htm := (lower_tangent_mono (by grind) hh2_pos h2_d).2
        rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at htm
        grind
      · have hle10 : act.succ.val ≤ 10 := by simp [Fin.succ]; omega
        have hh2_pos : 0 < curveH u₂ := by
          have h0 : curveH ((1 : Rat) / 2) = 0 := by
            rw [← cert_knots_endpoints.2.1, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
            exact cert_knots_endpoints.1
          have hc := (curveH_secant_concave (show (1 : Rat) / 2 ≤ 1 / 2 by grind) (by grind : (1 : Rat) / 2 < u₂)).1
          have := Rat.mul_pos (curveH'_pos (u := u₂) (by grind)) (show 0 < u₂ - 1 / 2 by grind)
          grind
        have htm := (lower_tangent_mono (by grind) hh2_pos h2_k).2
        have hP_knot : knotP act.succ =
            tangentP (curveH (knotU act.succ)) (knotU act.succ) (curveH' (knotU act.succ)) := by
          unfold knotP knotH'
          simp only [hle10, ite_true]
          rw [curveH_knotU_lower act.succ hle10]
        rw [hP_knot]; exact htm
    by_cases h0 : act.val = 0
    · -- `act = 0`: `activePhi 0 u h = u(1 - u) - knotP 1`
      have hact0 : act = ⟨0, by omega⟩ := by apply Fin.ext; exact h0
      have hsucc1 : act.succ = ⟨1, by omega⟩ := by apply Fin.ext; simp [Fin.succ]; omega
      unfold activePhi; simp only [h0, ite_true]
      have hphi_dec : u₂ * (1 - u₂) - knotP ⟨1, by omega⟩ ≤ u₁ * (1 - u₁) - knotP ⟨1, by omega⟩ := by
        have := Rat.mul_nonneg (show 0 ≤ u₂ - u₁ by grind) (show 0 ≤ u₁ + u₂ - 1 by grind)
        grind
      have hh2_dec : curveH u₁ * curveH u₁ * (u₁ * (1 - u₁) - knotP ⟨1, by omega⟩) ≤
          curveH u₂ * curveH u₂ * (u₂ * (1 - u₂) - knotP ⟨1, by omega⟩) := by
        by_cases hu1_eq : u₁ = 1 / 2
        · have hh1_zero : curveH u₁ = 0 := by
            rw [hu1_eq, ← cert_knots_endpoints.2.1, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
            exact cert_knots_endpoints.1
          rw [hh1_zero]
          have hphi2_nn : 0 ≤ u₂ * (1 - u₂) - knotP ⟨1, by omega⟩ := by
            have hge := activePhi_upper_knot_ge_half ⟨0, by omega⟩
            unfold activePhi at hge; simp only [ite_true] at hge
            have hq0 := (cert_streams_basic.1 ⟨0, by omega⟩).1
            have h1 : (⟨0, by omega⟩ : Fin 16).succ = ⟨1, by omega⟩ := by apply Fin.ext; rfl
            rw [h1] at hge
            have hq2 := Rat.mul_nonneg (show 0 ≤ knotU ⟨1, by omega⟩ - u₂ by rw [← hsucc1]; grind)
              (show 0 ≤ u₂ + knotU ⟨1, by omega⟩ - 1 by
                have := (cert_knots_ordered.2.2.1 ⟨1, by omega⟩).1; grind)
            grind
          have hh2_sq : 0 ≤ curveH u₂ * curveH u₂ := by
            have := (curveH_bounds (by grind) h2_d).1; exact Rat.mul_nonneg this this
          have := Rat.mul_nonneg hh2_sq hphi2_nn
          grind
        · have hu1_gt : (1 : Rat) / 2 < u₁ := by grind
          have hh1_pos : 0 < curveH u₁ := by
            have h0c : curveH ((1 : Rat) / 2) = 0 := by
              rw [← cert_knots_endpoints.2.1, curveH_knotU_lower ⟨0, by omega⟩ (by simp)]
              exact cert_knots_endpoints.1
            have hc := (curveH_secant_concave (show (1 : Rat) / 2 ≤ 1 / 2 by grind) hu1_gt).1
            have := Rat.mul_pos (curveH'_pos hu1_half) (show 0 < u₁ - 1 / 2 by grind)
            grind
          have hc := curveH_secant_concave hu1_half hlt
          have hp1 := curveH'_pos hu1_half
          have hp2 := curveH'_pos (u := u₂) (by grind)
          have hh_lt : curveH u₁ < curveH u₂ := by
            have := Rat.mul_pos hp2 (show 0 < u₂ - u₁ by grind); grind
          have hsto := secant_tangent_ordering hu1_half hlt hh1_pos hh_lt hp1 hp2 hc.1 hc.2
          have hJ0 : (0 : Rat) ≤ secantJ (curveH u₁) u₁ (curveH u₂) u₂ := by
            have hJ1_nn : 0 ≤ tangentJ (curveH u₁) u₁ (curveH' u₁) := by
              unfold tangentJ
              have hh1_nn : 0 ≤ curveH u₁ := by grind
              have hnum := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hh1_nn hh1_nn) hh1_nn)
                (show 0 ≤ 2 * u₁ - 1 by grind)
              exact rat_div_nonneg hnum (by grind)
            grind
          have hP1 : knotP ⟨1, by omega⟩ ≤ secantP (curveH u₁) u₁ (curveH u₂) u₂ := by
            rw [← hsucc1]; grind
          have hti := (tangent_interp_step hh1_pos hh_lt hJ0 hP1).2
          have hzero1 : (0 : Rat) / (curveH u₁ * curveH u₁) = 0 := by grind
          have hzero2 : (0 : Rat) / (curveH u₂ * curveH u₂) = 0 := by grind
          rw [hzero1, hzero2] at hti; grind
      exact ⟨hphi_dec, hh2_dec⟩
    · -- `1 ≤ act.val ≤ 10`
      have hpred : ∃ j : Fin 16, act.castSucc = j.succ :=
        ⟨⟨act.val - 1, by omega⟩, by apply Fin.ext; simp; omega⟩
      rcases hpred with ⟨j, hj⟩
      have hh_k_pos : (1 : Rat) / 50 ≤ knotH act.castSucc := by
        rw [hj]; exact cert_knots_ordered.2.2.2.2.2.2 j
      have hh_k_eq : curveH (knotU act.castSucc) = knotH act.castSucc :=
        curveH_knotU_lower act.castSucc (by simp [Fin.castSucc]; omega)
      have hh1_ge : (1 : Rat) / 50 ≤ curveH u₁ := by
        have hm := curveH_mono (cert_knots_ordered.2.2.1 act.castSucc).1 h1_k
        rw [hh_k_eq] at hm; grind
      have hh1_pos : 0 < curveH u₁ := by grind
      have hc := curveH_secant_concave hu1_half hlt
      have hp1 := curveH'_pos hu1_half
      have hp2 := curveH'_pos (u := u₂) (by grind)
      have hh_lt : curveH u₁ < curveH u₂ := by
        have := Rat.mul_pos hp2 (show 0 < u₂ - u₁ by grind); grind
      have hsto := secant_tangent_ordering hu1_half hlt hh1_pos hh_lt hp1 hp2 hc.1 hc.2
      have hJ_le : knotJ act.castSucc ≤ secantJ (curveH u₁) u₁ (curveH u₂) u₂ := by
        have htm := (lower_tangent_mono (cert_knots_ordered.2.2.1 act.castSucc).1
          (by rw [hh_k_eq]; grind) h1_k).1
        have hJ_knot : knotJ act.castSucc =
            tangentJ (curveH (knotU act.castSucc)) (knotU act.castSucc) (curveH' (knotU act.castSucc)) := by
          unfold knotJ knotH'
          have hle10 : act.castSucc.val ≤ 10 := by simp [Fin.castSucc]; omega
          simp only [hle10, ite_true]
          rw [hh_k_eq]
        rw [hJ_knot]; grind
      have hP_le : knotP act.succ ≤ secantP (curveH u₁) u₁ (curveH u₂) u₂ := by grind
      have hti := tangent_interp_step hh1_pos hh_lt hJ_le hP_le
      unfold activePhi; simp only [h0, ite_false]
      exact hti

/-- At the breakpoint `(certUd, certD)`, `activePhi 10` is bracketed in `[q₁₀/2, q₁₀]`. -/
private theorem activePhi_at_breakpoint :
    (1 : Rat) / 2 * certQ ⟨10, by omega⟩ ≤ activePhi ⟨10, by omega⟩ certUd certD ∧
    activePhi ⟨10, by omega⟩ certUd certD ≤ certQ ⟨10, by omega⟩ := by
  have h11 : (⟨10, by omega⟩ : Fin 16).succ = ⟨11, by omega⟩ := by apply Fin.ext; rfl
  have h10 : (⟨10, by omega⟩ : Fin 16).castSucc = ⟨10, by omega⟩ := by apply Fin.ext; rfl
  constructor
  · have hge := activePhi_upper_knot_ge_half ⟨10, by omega⟩
    have hm := (upper_activePhi_mono (act := ⟨10, by omega⟩) (h₁ := certD) (h₂ := knotH ⟨11, by omega⟩)
      (by simp)
      (by grind)
      (by rw [h10]; have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1; grind)
      (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1; grind)
      (by rw [h11]; grind)).1
    rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        curveU_knotH_upper ⟨11, by omega⟩ (by simp), ← h11] at hm
    grind
  · have hm := (lower_activePhi_mono (act := ⟨10, by omega⟩) (u₁ := knotU ⟨10, by omega⟩) (u₂ := certUd)
      (by simp)
      (by rw [h10]; grind)
      (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1; grind)
      (by grind)
      (by rw [h11]; have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.1; grind)).1
    rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        curveH_knotU_lower ⟨10, by omega⟩ (by simp), ← h10, activePhi_at_lower_knot] at hm
    exact hm

/-- State invariants for any Upper-Curve segment (`seg = 2..7`, `r ≤ N`). -/
private theorem upperSeg_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N)
    (act : Fin 16) (hHi hLo : Rat)
    (hact : 10 ≤ act.val)
    (hLo_d : certD ≤ hLo) (hLo_k : knotH act.castSucc ≤ hLo)
    (hLo_lt : hLo < hHi) (hHi_eq : hHi = knotH act.succ)
    (hLo_phi : activePhi act (curveU hLo) hLo ≤ certQ act) :
    let st := upperSegState N act hHi hLo r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    certD ≤ st.h ∧ st.h ≤ certT ∧
    st.w = certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    certWerr st = 0 ∧
    (1 : Rat) / 2 * certQ act ≤ activePhi act st.u st.h ∧
    activePhi act st.u st.h ≤ certQ act := by
  dsimp only []
  have hD : 0 < certDscale N := certDscale_pos hN
  have hD2 : 2 ∣ certDscale N := certDscale_even N
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat hD
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  let h := (upperSegState N act hHi hLo r).h
  have hh_eq : h = hHi - (hHi - hLo) * ((r : Rat) / (N : Rat)) := rfl
  have hθ0 : (0 : Rat) ≤ (r : Rat) / (N : Rat) := rat_div_nonneg (natCast_le_rat (Nat.zero_le r)) hNpos
  have hθ1 : (r : Rat) / (N : Rat) ≤ 1 := by
    have hrN : (r : Rat) ≤ (N : Rat) := natCast_le_rat hr
    have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - (r : Rat) by grind) hNpos
    have heq : ((N : Rat) - (r : Rat)) / (N : Rat) = 1 - (r : Rat) / (N : Rat) := by grind
    grind
  have hh_lo_seg : hLo ≤ h := by
    rw [hh_eq]
    have := Rat.mul_nonneg (show 0 ≤ hHi - hLo by grind) (show 0 ≤ 1 - (r : Rat) / (N : Rat) by grind)
    grind
  have hh_hi_seg : h ≤ hHi := by
    rw [hh_eq]
    have := Rat.mul_nonneg (show 0 ≤ hHi - hLo by grind) hθ0
    grind
  have hh_d : certD ≤ h := by grind
  have hh_T : h ≤ certT := by
    have := (cert_knots_ordered.2.2.2.1 act.succ).2; grind
  have hu_eq : (upperSegState N act hHi hLo r).u = curveU h := rfl
  have hu_bd := curveU_bounds hh_d hh_T
  have hphi_lo : (1 : Rat) / 2 * certQ act ≤ activePhi act (curveU h) h := by
    have hm := (upper_activePhi_mono hact hh_d (by grind) hh_hi_seg (by grind)).1
    rw [hHi_eq, curveU_knotH_upper act.succ (by simp [Fin.succ]; omega)] at hm
    have hge := activePhi_upper_knot_ge_half act
    grind
  have hphi_hi : activePhi act (curveU h) h ≤ certQ act := by
    have hm := (upper_activePhi_mono hact hLo_d hLo_k hh_lo_seg (by grind)).1
    grind
  have hD_pos : (0 : Rat) < certD := by
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
    have := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
    grind
  have hcz := curveZ_delta_and_bounds hD hD2 act (curveU h) h
    (fun _ => by grind)
    (fun i hlt => by
      have h1 := knotH_mono (i := i.succ) (j := act.castSucc) (by simp [Fin.succ, Fin.castSucc]; omega)
      grind)
    hphi_lo hphi_hi
  have hz_eq : (upperSegState N act hHi hLo r).z = curveZ (certDscale N) act (curveU h) h := rfl
  have hdelta_lo : 0 ≤ certDelta (upperSegState N act hHi hLo r) := by
    unfold certDelta; rw [hu_eq, hz_eq]; exact hcz.2.2.1
  have hdelta_hi : certDelta (upperSegState N act hHi hLo r) ≤ 4 / (certDscale N : Rat) := by
    unfold certDelta; rw [hu_eq, hz_eq]
    have h1 := hcz.2.2.2
    have hd := rat_div_nonneg (show 0 ≤ (13 : Rat) / 4 by grind) hDpos
    have hDne : (certDscale N : Rat) ≠ 0 := by grind
    have heq : (13 / 4) / (certDscale N : Rat) = 4 / (certDscale N : Rat) - 3 / (4 * (certDscale N : Rat)) := by
      grind
    grind
  have hwerr : certWerr (upperSegState N act hHi hLo r) = 0 := by
    unfold certWerr
    have hsum0 : fsum 16 (fun i =>
        posPart (certDclip i - h) * certQ i *
          (upperSegState N act hHi hLo r).z i * (upperSegState N act hHi hLo r).z i) = 0 := by
      have hc : fsum 16 (fun i =>
          posPart (certDclip i - h) * certQ i *
            (upperSegState N act hHi hLo r).z i * (upperSegState N act hHi hLo r).z i) =
          fsum 16 (fun _ => (0 : Rat)) := by
        apply fsum_congr; intro i
        have hdi := (cert_streams_basic.2.2.2.2.1 i).2
        have hpp : posPart (certDclip i - h) = 0 := by unfold posPart; split <;> grind
        rw [hpp]; grind
      rw [hc, fsum_zero]
    have hw_eq : (upperSegState N act hHi hLo r).w = certA := rfl
    have hh_eq' : (upperSegState N act hHi hLo r).h = h := rfl
    rw [hh_eq', hsum0, hu_eq, hw_eq]
    unfold curveU
    have h1mh : 1 - h ≠ 0 := by unfold certT at hh_T; grind
    have hu_ne : certA / (1 - h) ≠ 0 := by
      have := certA_bounds; grind
    grind
  exact ⟨by rw [hu_eq]; exact hu_bd.1, by rw [hu_eq]; exact hu_bd.2,
         hh_d, hh_T, rfl, hcz.1, hdelta_lo, hdelta_hi, hwerr,
         by rw [hu_eq]; exact hphi_lo, by rw [hu_eq]; exact hphi_hi⟩

/-- Step invariants for any Upper-Curve segment (`seg = 2..7`, `r < N`). -/
private theorem upperSeg_step {N r : Nat} (hN : 0 < N) (hr : r < N)
    (act : Fin 16) (hHi hLo : Rat)
    (hact : 10 ≤ act.val)
    (hLo_d : certD ≤ hLo) (hLo_k : knotH act.castSucc ≤ hLo)
    (hLo_lt : hLo < hHi) (hHi_eq : hHi = knotH act.succ)
    (hLo_phi : activePhi act (curveU hLo) hLo ≤ certQ act) :
    let st1 := upperSegState N act hHi hLo r
    let st2 := upperSegState N act hHi hLo (r + 1)
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 1 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 1 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 0 ∧
    ∀ i : Fin 16,
      st1.z i ≤ st2.z i ∧
      st2.z i - st1.z i ≤ 5001 / (N : Rat) ∧
      st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat) := by
  dsimp only []
  have hD : 0 < certDscale N := certDscale_pos hN
  have hD2 : 2 ∣ certDscale N := certDscale_even N
  have hD_ge : 10 * N ≤ certDscale N := certDscale_ge_10N hN
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNne : (N : Rat) ≠ 0 := by grind
  have hinv1 := upperSeg_inv hN (by omega : r ≤ N) act hHi hLo hact hLo_d hLo_k hLo_lt hHi_eq hLo_phi
  have hinv2 := upperSeg_inv hN (by omega : r + 1 ≤ N) act hHi hLo hact hLo_d hLo_k hLo_lt hHi_eq hLo_phi
  let h1 := (upperSegState N act hHi hLo r).h
  let h2 := (upperSegState N act hHi hLo (r + 1)).h
  have hh_diff : h1 - h2 = (hHi - hLo) / (N : Rat) := by
    change (hHi - (hHi - hLo) * ((r : Rat) / (N : Rat))) -
      (hHi - (hHi - hLo) * (((r + 1 : Nat) : Rat) / (N : Rat))) = (hHi - hLo) / (N : Rat)
    have h1r : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
    rw [h1r]; grind
  have hh_le : h2 ≤ h1 := by
    have := rat_div_nonneg (show 0 ≤ hHi - hLo by grind) hNpos; grind
  have hh_span : hHi - hLo ≤ (1 : Rat) / 5 := by
    have hT : certT = 69 / 200 := rfl
    have hD_ge_15 : (1 : Rat) / 5 ≤ certD := by
      have := cert_params_basic.2.2.1; grind
    have hHi_T : hHi ≤ certT := by rw [hHi_eq]; exact (cert_knots_ordered.2.2.2.1 act.succ).2
    grind
  have hh_step : h1 - h2 ≤ 1 / (N : Rat) := by
    have hd := rat_div_nonneg (show 0 ≤ 1 - (hHi - hLo) by grind) hNpos
    have heq : (1 - (hHi - hLo)) / (N : Rat) = 1 / (N : Rat) - (hHi - hLo) / (N : Rat) := by grind
    grind
  have hu1_eq : (upperSegState N act hHi hLo r).u = curveU h1 := rfl
  have hu2_eq : (upperSegState N act hHi hLo (r + 1)).u = curveU h2 := rfl
  have hT_val : certT = 69 / 200 := rfl
  have hD_pos : (0 : Rat) < certD := by
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
    have := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
    grind
  have hu_le : curveU h2 ≤ curveU h1 := curveU_mono (by grind) hh_le (by have := hinv1.2.2.2.1; grind)
  have hu_step : curveU h1 - curveU h2 ≤ 1 / (N : Rat) := by
    have h1m1 : (131 : Rat) / 200 ≤ 1 - h1 := by have := hinv1.2.2.2.1; grind
    have h1m2 : (131 : Rat) / 200 ≤ 1 - h2 := by have := hinv2.2.2.2.1; grind
    have hden_ge : (131 : Rat) / 200 * (131 / 200) ≤ (1 - h1) * (1 - h2) := by
      have a := Rat.mul_nonneg (show 0 ≤ (1 - h1) - 131 / 200 by grind) (show 0 ≤ 1 - h2 by grind)
      have b := Rat.mul_nonneg (show 0 ≤ (131 : Rat) / 200 by grind) (show 0 ≤ (1 - h2) - 131 / 200 by grind)
      grind
    have hden_pos : 0 < (1 - h1) * (1 - h2) := by grind
    have h1m1_ne : 1 - h1 ≠ 0 := by grind
    have h1m2_ne : 1 - h2 ≠ 0 := by grind
    have hdu : curveU h1 - curveU h2 = certA * (h1 - h2) / ((1 - h1) * (1 - h2)) := by
      unfold curveU; grind
    rw [hdu]
    have hA_bd := certA_bounds
    have hnum_le : certA * (h1 - h2) ≤ ((1 : Rat) / 5) * (1 / (N : Rat)) := by
      have h1_le : h1 - h2 ≤ ((1 : Rat) / 5) / (N : Rat) := by
        have hd := rat_div_nonneg (show 0 ≤ 1 / 5 - (hHi - hLo) by grind) hNpos
        have heq : (1 / 5 - (hHi - hLo)) / (N : Rat) = (1 / 5) / (N : Rat) - (hHi - hLo) / (N : Rat) := by grind
        grind
      have a := Rat.mul_nonneg (show 0 ≤ 1 - certA by grind) (show 0 ≤ h1 - h2 by grind)
      grind
    have hmul : certA * (h1 - h2) ≤ (1 / (N : Rat)) * ((1 - h1) * (1 - h2)) := by
      have a := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hNpos)
        (show 0 ≤ (1 - h1) * (1 - h2) - 1 / 5 by grind)
      grind
    have hd := rat_div_nonneg (show 0 ≤ (1 / (N : Rat)) * ((1 - h1) * (1 - h2)) - certA * (h1 - h2) by grind)
      hden_pos
    have hden_ne : (1 - h1) * (1 - h2) ≠ 0 := by grind
    have heq : ((1 / (N : Rat)) * ((1 - h1) * (1 - h2)) - certA * (h1 - h2)) / ((1 - h1) * (1 - h2)) =
        1 / (N : Rat) - certA * (h1 - h2) / ((1 - h1) * (1 - h2)) := by grind
    grind
  have hphi_pair := upper_activePhi_mono hact hinv2.2.2.1
    (by
      have hh2_lo : hLo ≤ h2 := by
        change hLo ≤ hHi - (hHi - hLo) * (((r + 1 : Nat) : Rat) / (N : Rat))
        have hθ1 : ((r + 1 : Nat) : Rat) / (N : Rat) ≤ 1 := by
          have hrN : ((r + 1 : Nat) : Rat) ≤ (N : Rat) := natCast_le_rat (by omega)
          have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - ((r + 1 : Nat) : Rat) by grind) hNpos
          have heq : ((N : Rat) - ((r + 1 : Nat) : Rat)) / (N : Rat) = 1 - ((r + 1 : Nat) : Rat) / (N : Rat) := by grind
          grind
        have := Rat.mul_nonneg (show 0 ≤ hHi - hLo by grind) (show 0 ≤ 1 - ((r + 1 : Nat) : Rat) / (N : Rat) by grind)
        grind
      grind)
    hh_le
    (by
      have hh1_hi : h1 ≤ hHi := by
        change hHi - (hHi - hLo) * ((r : Rat) / (N : Rat)) ≤ hHi
        have := Rat.mul_nonneg (show 0 ≤ hHi - hLo by grind)
          (rat_div_nonneg (natCast_le_rat (Nat.zero_le r)) hNpos)
        grind
      grind)
  have hcz := curveZ_step_props hD hD2 hN hD_ge act (curveU h1) h1 (curveU h2) h2
    hu_le (by rw [← hu1_eq]; exact hinv1.2.1) hu_step
    (by have := hinv2.2.2.1; grind) hh_le (by have := hinv1.2.2.2.1; grind)
    (by have := rat_div_nonneg (show 0 ≤ (9 : Rat) by grind) hNpos; grind)
    (fun _ => by
      have h10 := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
      have h10_ge := cert_knots_ordered.2.2.2.2.2.2 ⟨9, by omega⟩
      have := hinv2.2.2.1
      grind)
    (fun i => (hinv1.2.2.2.2.2.1 i).2)
    hinv1.2.2.2.2.2.2.2.2.2.1
    hinv2.2.2.2.2.2.2.2.2.2.2
    hphi_pair.1
    hphi_pair.2
  refine ⟨by rw [hu1_eq, hu2_eq]; exact hu_le,
          by rw [hu1_eq, hu2_eq]; exact hu_step,
          hh_le, hh_step, by change certA ≤ certA; grind, by change certA - certA ≤ 0; grind,
          hcz⟩

/-! ### Part 4D: Lower-Segment Proofs, Master `certState` Invariants, `certSched` Bounds -/

/-- State invariants for any Lower-Curve segment (`seg = 8..18`, `r ≤ N`). -/
private theorem lowerSeg_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N)
    (act : Fin 16) (uHi uLo : Rat)
    (hact : act.val ≤ 10)
    (hLo_eq : uLo = knotU act.castSucc)
    (hLo_lt : uLo < uHi) (hHi_ud : uHi ≤ certUd) (hHi_k : uHi ≤ knotU act.succ)
    (hHi_phi : (1 : Rat) / 2 * certQ act ≤ activePhi act uHi (curveH uHi)) :
    let st := lowerSegState N act uHi uLo r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    0 ≤ st.h ∧ st.h ≤ certD ∧
    (act.val ≠ 0 → (1 : Rat) / 50 ≤ st.h) ∧
    st.w = certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    certWerr st = 0 ∧
    (1 : Rat) / 2 * certQ act ≤ activePhi act st.u st.h ∧
    activePhi act st.u st.h ≤ certQ act ∧
    (∀ i : Fin 16, 13 ≤ i.val → st.z i = 1) := by
  dsimp only []
  have hD : 0 < certDscale N := certDscale_pos hN
  have hD2 : 2 ∣ certDscale N := certDscale_even N
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat hD
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  let u := (lowerSegState N act uHi uLo r).u
  have hu_eq : u = uHi - (uHi - uLo) * ((r : Rat) / (N : Rat)) := rfl
  have hθ0 : (0 : Rat) ≤ (r : Rat) / (N : Rat) :=
    rat_div_nonneg (natCast_le_rat (Nat.zero_le r)) hNpos
  have hθ1 : (r : Rat) / (N : Rat) ≤ 1 := by
    have hrN : (r : Rat) ≤ (N : Rat) := natCast_le_rat hr
    have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - (r : Rat) by grind) hNpos
    have heq : ((N : Rat) - (r : Rat)) / (N : Rat) = 1 - (r : Rat) / (N : Rat) := by grind
    grind
  have hu_lo_seg : uLo ≤ u := by
    rw [hu_eq]
    have := Rat.mul_nonneg (show 0 ≤ uHi - uLo by grind) (show 0 ≤ 1 - (r : Rat) / (N : Rat) by grind)
    grind
  have hu_hi_seg : u ≤ uHi := by
    rw [hu_eq]
    have := Rat.mul_nonneg (show 0 ≤ uHi - uLo by grind) hθ0
    grind
  have hu_half : (1 : Rat) / 2 ≤ u := by
    have := (cert_knots_ordered.2.2.1 act.castSucc).1; grind
  have hu_ud : u ≤ certUd := by grind
  have hu_one : u ≤ 1 := by
    have h1 := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := (cert_knots_ordered.2.2.1 ⟨11, by omega⟩).2
    grind
  have hh_eq : (lowerSegState N act uHi uLo r).h = curveH u := rfl
  have hh_bd := curveH_bounds hu_half hu_ud
  have h150 : act.val ≠ 0 → (1 : Rat) / 50 ≤ curveH u := by
    intro hne
    have h1_le : knotU ⟨1, by omega⟩ ≤ u := by
      have hm := knotU_mono (i := ⟨1, by omega⟩) (j := act.castSucc) (by simp [Fin.castSucc]; omega)
      grind
    have hcm := curveH_mono (cert_knots_ordered.2.2.1 ⟨1, by omega⟩).1 h1_le
    rw [curveH_knotU_lower ⟨1, by omega⟩ (by simp)] at hcm
    have hge := knotH_one_ge
    grind
  have hphi_lo : (1 : Rat) / 2 * certQ act ≤ activePhi act u (curveH u) := by
    have hm := (lower_activePhi_mono hact (by grind) hu_hi_seg hHi_ud hHi_k).1
    grind
  have hphi_hi : activePhi act u (curveH u) ≤ certQ act := by
    have hm := (lower_activePhi_mono hact (by grind) hu_lo_seg (by grind) (by
      have := cert_knots_ordered.2.1 act; grind)).1
    have hlo_phi : activePhi act uLo (curveH uLo) = certQ act := by
      rw [hLo_eq, curveH_knotU_lower act.castSucc (by simp [Fin.castSucc]; omega)]
      exact activePhi_at_lower_knot act
    grind
  have hcz := curveZ_delta_and_bounds hD hD2 act u (curveH u)
    (fun hne => by have := h150 hne; grind)
    (fun i hlt => by
      have hi10 : i.succ.val ≤ 10 := by simp [Fin.succ]; omega
      have hku : knotU i.succ ≤ u := by
        have := knotU_mono (i := i.succ) (j := act.castSucc) (by simp [Fin.succ, Fin.castSucc]; omega)
        grind
      have hcm := curveH_mono (cert_knots_ordered.2.2.1 i.succ).1 hku
      rw [curveH_knotU_lower i.succ hi10] at hcm
      exact hcm)
    hphi_lo hphi_hi
  have hz_eq : (lowerSegState N act uHi uLo r).z = curveZ (certDscale N) act u (curveH u) := rfl
  have htail : ∀ i : Fin 16, 13 ≤ i.val → (lowerSegState N act uHi uLo r).z i = 1 := by
    intro i hi
    rw [hz_eq]; unfold curveZ
    have hlt : act.val < i.val := by omega
    simp [hlt]
  have hdelta_lo : 0 ≤ certDelta (lowerSegState N act uHi uLo r) := by
    unfold certDelta; rw [hz_eq]; exact hcz.2.2.1
  have hdelta_hi : certDelta (lowerSegState N act uHi uLo r) ≤ 4 / (certDscale N : Rat) := by
    unfold certDelta; rw [hz_eq]
    change u * (1 - u) - fsum 16 (fun i =>
      certQ i * curveZ (certDscale N) act u (curveH u) i * curveZ (certDscale N) act u (curveH u) i) ≤
      4 / (certDscale N : Rat)
    have h1 := hcz.2.2.2
    have hDne : (certDscale N : Rat) ≠ 0 := by grind
    have hd := rat_div_nonneg (show 0 ≤ (13 : Rat) by grind) (show 0 < 4 * (certDscale N : Rat) by grind)
    have heq : 3 / (4 * (certDscale N : Rat)) =
        4 / (certDscale N : Rat) - 13 / (4 * (certDscale N : Rat)) := by
      grind
    grind
  have hwerr : certWerr (lowerSegState N act uHi uLo r) = 0 := by
    unfold certWerr
    have hsum_eq : fsum 16 (fun i =>
        posPart (certDclip i - curveH u) * certQ i *
          (lowerSegState N act uHi uLo r).z i * (lowerSegState N act uHi uLo r).z i) =
        (certD - curveH u) * certM := by
      have hcon : fsum 16 (fun i =>
          posPart (certDclip i - curveH u) * certQ i *
            (lowerSegState N act uHi uLo r).z i * (lowerSegState N act uHi uLo r).z i) =
          (certD - curveH u) * fsum 16 (fun i => if 13 ≤ i.val then certQ i else 0) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i
        by_cases hi : 13 ≤ i.val
        · have hdc : certDclip i = certD := by unfold certDclip; simp [hi]
          have hzi : (lowerSegState N act uHi uLo r).z i = 1 := htail i hi
          have hpp : posPart (certD - curveH u) = certD - curveH u := by
            unfold posPart; split <;> grind
          rw [hdc, hzi, hpp]; simp [hi]
        · have hdc : certDclip i = 0 := by unfold certDclip; simp [hi]
          have hpp : posPart ((0 : Rat) - curveH u) = 0 := by
            unfold posPart; split <;> grind
          rw [hdc, hpp]; simp [hi]
      rw [hcon, fsum_certQ_clip_tail]
    have hh_eq' : (lowerSegState N act uHi uLo r).h = curveH u := rfl
    have hu_eq' : (lowerSegState N act uHi uLo r).u = u := rfl
    have hw_eq' : (lowerSegState N act uHi uLo r).w = certA := rfl
    rw [hh_eq', hu_eq', hw_eq', hsum_eq]
    have heq0 := curveH_eq u
    have hune : u ≠ 0 := by grind
    grind
  exact ⟨hu_half, hu_one, hh_bd.1, hh_bd.2, h150, rfl, hcz.1, hdelta_lo, hdelta_hi, hwerr,
         by rw [hh_eq]; exact hphi_lo, by rw [hh_eq]; exact hphi_hi, htail⟩

/-- Step invariants for any Lower-Curve segment (`seg = 8..18`, `r < N`). -/
private theorem lowerSeg_step {N r : Nat} (hN : 0 < N) (hr : r < N)
    (act : Fin 16) (uHi uLo : Rat)
    (hact : act.val ≤ 10)
    (hLo_eq : uLo = knotU act.castSucc)
    (hLo_lt : uLo < uHi) (hHi_ud : uHi ≤ certUd) (hHi_k : uHi ≤ knotU act.succ)
    (hHi_phi : (1 : Rat) / 2 * certQ act ≤ activePhi act uHi (curveH uHi)) :
    let st1 := lowerSegState N act uHi uLo r
    let st2 := lowerSegState N act uHi uLo (r + 1)
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 1 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 10 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 0 ∧
    ∀ i : Fin 16,
      st1.z i ≤ st2.z i ∧
      st2.z i - st1.z i ≤ 5001 / (N : Rat) ∧
      st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat) := by
  dsimp only []
  have hD : 0 < certDscale N := certDscale_pos hN
  have hD2 : 2 ∣ certDscale N := certDscale_even N
  have hD_ge : 10 * N ≤ certDscale N := certDscale_ge_10N hN
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hinv1 := lowerSeg_inv hN (by omega : r ≤ N) act uHi uLo hact hLo_eq hLo_lt hHi_ud hHi_k hHi_phi
  have hinv2 := lowerSeg_inv hN (by omega : r + 1 ≤ N) act uHi uLo hact hLo_eq hLo_lt hHi_ud hHi_k hHi_phi
  let u1 := (lowerSegState N act uHi uLo r).u
  let u2 := (lowerSegState N act uHi uLo (r + 1)).u
  have hu_diff : u1 - u2 = (uHi - uLo) / (N : Rat) := by
    change (uHi - (uHi - uLo) * ((r : Rat) / (N : Rat))) -
      (uHi - (uHi - uLo) * (((r + 1 : Nat) : Rat) / (N : Rat))) = (uHi - uLo) / (N : Rat)
    have h1r : ((r + 1 : Nat) : Rat) = (r : Rat) + 1 := by simp
    have hNne : (N : Rat) ≠ 0 := by grind
    rw [h1r]; grind
  have hu_le : u2 ≤ u1 := by
    have := rat_div_nonneg (show 0 ≤ uHi - uLo by grind) hNpos; grind
  have hu_step : u1 - u2 ≤ 1 / (N : Rat) := by
    have hspan : uHi - uLo ≤ 1 := by
      have ha := (cert_knots_ordered.2.2.1 act.castSucc).1
      have hb := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hc := (cert_knots_ordered.2.2.1 ⟨11, by omega⟩).2
      rw [hLo_eq]; grind
    have hd := rat_div_nonneg (show 0 ≤ 1 - (uHi - uLo) by grind) hNpos
    have hNne : (N : Rat) ≠ 0 := by grind
    have heq : (1 - (uHi - uLo)) / (N : Rat) = 1 / (N : Rat) - (uHi - uLo) / (N : Rat) := by grind
    grind
  have hh1_eq : (lowerSegState N act uHi uLo r).h = curveH u1 := rfl
  have hh2_eq : (lowerSegState N act uHi uLo (r + 1)).h = curveH u2 := rfl
  have hh_le : curveH u2 ≤ curveH u1 := curveH_mono hinv2.1 hu_le
  have hh_step : curveH u1 - curveH u2 ≤ 10 / (N : Rat) := by
    by_cases heq : u2 = u1
    · rw [heq]; have := rat_div_nonneg (show 0 ≤ (10 : Rat) by grind) hNpos; grind
    · have hlt : u2 < u1 := by grind
      have hc := (curveH_secant_concave hinv2.1 hlt).2
      have hp := curveH'_le_ten hinv2.1 hinv2.2.1
      have hm := Rat.mul_nonneg (show 0 ≤ 10 - curveH' u2 by grind) (show 0 ≤ u1 - u2 by grind)
      have h10 := Rat.mul_nonneg (show 0 ≤ (10 : Rat) by grind) (show 0 ≤ 1 / (N : Rat) - (u1 - u2) by grind)
      grind
  have hu2_lo : uLo ≤ u2 := by
    change uLo ≤ uHi - (uHi - uLo) * (((r + 1 : Nat) : Rat) / (N : Rat))
    have hθ1 : ((r + 1 : Nat) : Rat) / (N : Rat) ≤ 1 := by
      have hrN : ((r + 1 : Nat) : Rat) ≤ (N : Rat) := natCast_le_rat (by omega)
      have hd := rat_div_nonneg (show 0 ≤ (N : Rat) - ((r + 1 : Nat) : Rat) by grind) hNpos
      have hNne : (N : Rat) ≠ 0 := by grind
      have heq : ((N : Rat) - ((r + 1 : Nat) : Rat)) / (N : Rat) = 1 - ((r + 1 : Nat) : Rat) / (N : Rat) := by grind
      grind
    have := Rat.mul_nonneg (show 0 ≤ uHi - uLo by grind) (show 0 ≤ 1 - ((r + 1 : Nat) : Rat) / (N : Rat) by grind)
    grind
  have hu1_hi : u1 ≤ uHi := by
    change uHi - (uHi - uLo) * ((r : Rat) / (N : Rat)) ≤ uHi
    have := Rat.mul_nonneg (show 0 ≤ uHi - uLo by grind)
      (rat_div_nonneg (natCast_le_rat (Nat.zero_le r)) hNpos)
    grind
  have hphi_pair := lower_activePhi_mono hact (by grind) hu_le (by grind) (by grind)
  have hh1_le1 : curveH u1 ≤ 1 := by
    have := hinv1.2.2.2.1
    have := certD_lt_T
    unfold certT at this
    grind
  have hcz := curveZ_step_props hD hD2 hN hD_ge act u1 (curveH u1) u2 (curveH u2)
    hu_le hinv1.2.1 hu_step hinv2.2.2.1 hh_le hh1_le1 hh_step
    (fun hne => by have := hinv2.2.2.2.2.1 hne; exact this)
    (fun i => (hinv1.2.2.2.2.2.2.1 i).2)
    hinv1.2.2.2.2.2.2.2.2.2.2.1
    hinv2.2.2.2.2.2.2.2.2.2.2.2.1
    hphi_pair.1
    hphi_pair.2
  refine ⟨hu_le, hu_step,
          by rw [hh1_eq, hh2_eq]; exact hh_le,
          by rw [hh1_eq, hh2_eq]; exact hh_step,
          by change certA ≤ certA; grind, by change certA - certA ≤ 0; grind,
          by rw [hh1_eq, hh2_eq]; exact hcz⟩

private theorem upperSeg_knot_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N)
    (act : Fin 16) (hact : 11 ≤ act.val) :
    let st := upperSegState N act (knotH act.succ) (knotH act.castSucc) r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    certD ≤ st.h ∧ st.h ≤ certT ∧
    st.w = certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    certWerr st = 0 := by
  have h11 : certD ≤ knotH act.castSucc := by
    have := knotH_mono (i := ⟨11, by omega⟩) (j := act.castSucc) (by simp [Fin.castSucc]; omega)
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1
    grind
  have hphi : activePhi act (curveU (knotH act.castSucc)) (knotH act.castSucc) ≤ certQ act := by
    rw [curveU_knotH_upper act.castSucc (by simp [Fin.castSucc]; omega), activePhi_at_lower_knot act]
    grind
  have h := upperSeg_inv hN hr act (knotH act.succ) (knotH act.castSucc)
    (by omega) h11 (by grind) (cert_knots_ordered.1 act) rfl hphi
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
         h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

private theorem upperSeg_knot_step {N r : Nat} (hN : 0 < N) (hr : r < N)
    (act : Fin 16) (hact : 11 ≤ act.val) :
    let st1 := upperSegState N act (knotH act.succ) (knotH act.castSucc) r
    let st2 := upperSegState N act (knotH act.succ) (knotH act.castSucc) (r + 1)
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 1 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 1 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 0 ∧
    ∀ i : Fin 16,
      st1.z i ≤ st2.z i ∧
      st2.z i - st1.z i ≤ 5001 / (N : Rat) ∧
      st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat) := by
  have h11 : certD ≤ knotH act.castSucc := by
    have := knotH_mono (i := ⟨11, by omega⟩) (j := act.castSucc) (by simp [Fin.castSucc]; omega)
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1
    grind
  have hphi : activePhi act (curveU (knotH act.castSucc)) (knotH act.castSucc) ≤ certQ act := by
    rw [curveU_knotH_upper act.castSucc (by simp [Fin.castSucc]; omega), activePhi_at_lower_knot act]
    grind
  exact upperSeg_step hN hr act (knotH act.succ) (knotH act.castSucc)
    (by omega) h11 (by grind) (cert_knots_ordered.1 act) rfl hphi

private theorem lowerSeg_knot_inv {N r : Nat} (hN : 0 < N) (hr : r ≤ N)
    (act : Fin 16) (hact : act.val ≤ 9) :
    let st := lowerSegState N act (knotU act.succ) (knotU act.castSucc) r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    0 ≤ st.h ∧ st.h ≤ certD ∧
    st.w = certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    certWerr st = 0 ∧
    (∀ i : Fin 16, 13 ≤ i.val → st.z i = 1) := by
  have hud : knotU act.succ ≤ certUd := by
    have := knotU_mono (i := act.succ) (j := ⟨10, by omega⟩) (by simp [Fin.succ]; omega)
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1
    grind
  have hphi : (1 : Rat) / 2 * certQ act ≤ activePhi act (knotU act.succ) (curveH (knotU act.succ)) := by
    rw [curveH_knotU_lower act.succ (by simp [Fin.succ]; omega)]
    exact activePhi_upper_knot_ge_half act
  have h := lowerSeg_inv hN hr act (knotU act.succ) (knotU act.castSucc)
    (by omega) rfl (cert_knots_ordered.2.1 act) hud (by grind) hphi
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem lowerSeg_knot_step {N r : Nat} (hN : 0 < N) (hr : r < N)
    (act : Fin 16) (hact : act.val ≤ 9) :
    let st1 := lowerSegState N act (knotU act.succ) (knotU act.castSucc) r
    let st2 := lowerSegState N act (knotU act.succ) (knotU act.castSucc) (r + 1)
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 1 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 10 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 0 ∧
    ∀ i : Fin 16,
      st1.z i ≤ st2.z i ∧
      st2.z i - st1.z i ≤ 5001 / (N : Rat) ∧
      st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat) := by
  have hud : knotU act.succ ≤ certUd := by
    have := knotU_mono (i := act.succ) (j := ⟨10, by omega⟩) (by simp [Fin.succ]; omega)
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1
    grind
  have hphi : (1 : Rat) / 2 * certQ act ≤ activePhi act (knotU act.succ) (curveH (knotU act.succ)) := by
    rw [curveH_knotU_lower act.succ (by simp [Fin.succ]; omega)]
    exact activePhi_upper_knot_ge_half act
  exact lowerSeg_step hN hr act (knotU act.succ) (knotU act.castSucc)
    (by omega) rfl (cert_knots_ordered.2.1 act) hud (by grind) hphi

/-- Unified per-segment state invariants across all 19 segments (`seg < 19`, `r ≤ N`). -/
private theorem segState_inv {N seg r : Nat} (hN : 0 < N) (hseg : seg < 19) (hr : r ≤ N) :
    let st := segState N seg r
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    0 ≤ st.h ∧ st.h ≤ 1 ∧
    0 ≤ st.w ∧ st.w ≤ certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    -(3 * (N : Rat) / (D : Rat)) ≤ certWerr st ∧ certWerr st ≤ 0 ∧
    (seg = 0 → st.h = 1 ∧ st.w = 0 ∧ certWerr st = 0) ∧
    (seg = 1 → certT ≤ st.h ∧
      0 ≤ st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ∧
      st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ≤ 1 / (D : Rat)) ∧
    (2 ≤ seg → seg ≤ 7 → certD ≤ st.h ∧ st.h ≤ certT ∧ st.w = certA ∧ certWerr st = 0) ∧
    (8 ≤ seg → st.h ≤ certD ∧ st.w = certA ∧ certWerr st = 0 ∧
      (∀ i : Fin 16, 13 ≤ i.val → st.z i = 1)) := by
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat (certDscale_pos hN)
  have hNnn : (0 : Rat) ≤ (N : Rat) := natCast_le_rat (Nat.zero_le N)
  have h3ND : 0 ≤ 3 * (N : Rat) / (certDscale N : Rat) := rat_div_nonneg (by grind) hDpos
  have hA_nn : 0 ≤ certA := by have := certA_bounds; grind
  have hT_le1 : certT ≤ 1 := by unfold certT; grind
  have hD_pos : 0 ≤ certD := by
    have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1
    have := (cert_knots_ordered.2.2.2.1 ⟨10, by omega⟩).1
    grind
  have hD_le_T : certD ≤ certT := by have := certD_lt_T; grind
  match seg, hseg with
  | 0, _ =>
    dsimp only [segState]
    have h := phase0_inv hN hr
    refine ⟨h.1, h.2.1, by grind, by grind, by grind, by grind, h.2.2.2.2.1,
            h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, by grind, by grind,
            fun _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩,
            fun h1 => by omega, fun h2 _ => by omega, fun h8 => by omega⟩
  | 1, _ =>
    dsimp only [segState]
    have h := phase1_inv hN hr
    refine ⟨h.1, h.2.1, by grind, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
            fun h0 => by omega,
            fun _ => ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩,
            fun h2 _ => by omega, fun h8 => by omega⟩
  | 2, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_inv hN hr ⟨15, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h8 => by omega⟩
  | 3, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_inv hN hr ⟨14, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h8 => by omega⟩
  | 4, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_inv hN hr ⟨13, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h8 => by omega⟩
  | 5, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_inv hN hr ⟨12, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h8 => by omega⟩
  | 6, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_inv hN hr ⟨11, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩,
            fun h8 => by omega⟩
  | 7, _ =>
    dsimp only [segState]
    have hphi7 : activePhi ⟨10, by omega⟩ (curveU certD) certD ≤ certQ ⟨10, by omega⟩ := by
      rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact activePhi_at_breakpoint.2
    have h := upperSeg_inv hN hr ⟨10, by omega⟩ (knotH ⟨11, by omega⟩) certD
      (by simp) (by grind) (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1; grind)
      cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1 rfl hphi7
    refine ⟨h.1, h.2.1, by grind, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega,
            fun _ _ => ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩,
            fun h8 => by omega⟩
  | 8, _ =>
    dsimp only [segState]
    have hphi8 : (1 : Rat) / 2 * certQ ⟨10, by omega⟩ ≤ activePhi ⟨10, by omega⟩ certUd (curveH certUd) := by
      rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact activePhi_at_breakpoint.1
    have h := lowerSeg_inv hN hr ⟨10, by omega⟩ certUd (knotU ⟨10, by omega⟩)
      (by simp) rfl cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grind)
      (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.1; grind) hphi8
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  | 9, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨9, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 10, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨8, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 11, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨7, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 12, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨6, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 13, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨5, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 14, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨4, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 15, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨3, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 16, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨2, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 17, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨1, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | 18, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_inv hN hr ⟨0, by omega⟩ (by simp)
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, hA_nn, by grind, h.2.2.2.2.2.1,
            h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, by grind, by grind,
            fun h0 => by omega, fun h1 => by omega, fun _ h7 => by omega,
            fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩⟩
  | _ + 19, h => omega

/-- Unified per-segment step invariants across all 19 segments (`seg < 19`, `r < N`). -/
private theorem segState_step {N seg r : Nat} (hN : 0 < N) (hseg : seg < 19) (hr : r < N) :
    let st1 := segState N seg r
    let st2 := segState N seg (r + 1)
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 10 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 10 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 2 / (N : Rat) ∧
    (∀ i : Fin 16,
      st1.z i ≤ st2.z i ∧
      st2.z i - st1.z i ≤ 5001 / (N : Rat)) ∧
    (1 ≤ seg → ∀ i : Fin 16, st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat)) := by
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have h10 : (1 : Rat) / (N : Rat) ≤ 10 / (N : Rat) := by
    have := rat_div_nonneg (show 0 ≤ (9 : Rat) by grind) hNpos; grind
  have h20 : (0 : Rat) ≤ 2 / (N : Rat) := rat_div_nonneg (by grind) hNpos
  have h5001 : (1 : Rat) / (N : Rat) ≤ 5001 / (N : Rat) := by
    have := rat_div_nonneg (show 0 ≤ (5000 : Rat) by grind) hNpos; grind
  have h4_5001 : (4 : Rat) / (N : Rat) ≤ 5001 / (N : Rat) := by
    have := rat_div_nonneg (show 0 ≤ (4997 : Rat) by grind) hNpos; grind
  match seg, hseg with
  | 0, _ =>
    dsimp only [segState]
    have h := phase0_step hN hr
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, by have := (h.2.2.2.2.2.2 i).2; grind⟩,
            fun h1 => by omega⟩
  | 1, _ =>
    dsimp only [segState]
    have h := phase1_step hN hr
    refine ⟨h.1, h.2.1, h.2.2.1, by grind, h.2.2.2.2.1, h.2.2.2.2.2.1,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, by have := (h.2.2.2.2.2.2 i).2.1; grind⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 2, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_step hN hr ⟨15, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 3, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_step hN hr ⟨14, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 4, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_step hN hr ⟨13, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 5, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_step hN hr ⟨12, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 6, _ =>
    dsimp only [segState]
    have h := upperSeg_knot_step hN hr ⟨11, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 7, _ =>
    dsimp only [segState]
    have hphi7 : activePhi ⟨10, by omega⟩ (curveU certD) certD ≤ certQ ⟨10, by omega⟩ := by
      rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact activePhi_at_breakpoint.2
    have h := upperSeg_step hN hr ⟨10, by omega⟩ (knotH ⟨11, by omega⟩) certD
      (by simp) (by grind) (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.1; grind)
      cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.1 rfl hphi7
    refine ⟨h.1, by grind, h.2.2.1, by grind, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 8, _ =>
    dsimp only [segState]
    have hphi8 : (1 : Rat) / 2 * certQ ⟨10, by omega⟩ ≤ activePhi ⟨10, by omega⟩ certUd (curveH certUd) := by
      rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact activePhi_at_breakpoint.1
    have h := lowerSeg_step hN hr ⟨10, by omega⟩ certUd (knotU ⟨10, by omega⟩)
      (by simp) rfl cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.1 (by grind)
      (by have := cert_knots_endpoints.2.2.2.2.2.2.2.2.2.2.2.2.2.1; grind) hphi8
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 9, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨9, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 10, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨8, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 11, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨7, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 12, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨6, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 13, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨5, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 14, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨4, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 15, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨3, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 16, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨2, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 17, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨1, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | 18, _ =>
    dsimp only [segState]
    have h := lowerSeg_knot_step hN hr ⟨0, by omega⟩ (by simp)
    refine ⟨h.1, by grind, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by grind,
            fun i => ⟨(h.2.2.2.2.2.2 i).1, (h.2.2.2.2.2.2 i).2.1⟩,
            fun _ i => (h.2.2.2.2.2.2 i).2.2⟩
  | _ + 19, h => omega

/-- Global state invariants for `certState N k` (`k : Fin (19 * N + 1)`). -/
private theorem certState_inv {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) :
    let st := certState N k
    let D := certDscale N
    (1 : Rat) / 2 ≤ st.u ∧ st.u ≤ 1 ∧
    0 ≤ st.h ∧ st.h ≤ 1 ∧
    0 ≤ st.w ∧ st.w ≤ certA ∧
    (∀ i : Fin 16, 0 ≤ st.z i ∧ st.z i ≤ 1) ∧
    0 ≤ certDelta st ∧ certDelta st ≤ 4 / (D : Rat) ∧
    -(3 * (N : Rat) / (D : Rat)) ≤ certWerr st ∧ certWerr st ≤ 0 ∧
    (k.val ≤ N → st.h = 1 ∧ st.w = 0 ∧ certWerr st = 0) ∧
    (N ≤ k.val → k.val ≤ 2 * N →
      certT ≤ st.h ∧
      0 ≤ st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ∧
      st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ≤ 1 / (D : Rat)) ∧
    (2 * N ≤ k.val → k.val ≤ 8 * N →
      certD ≤ st.h ∧ st.h ≤ certT ∧ st.w = certA ∧ certWerr st = 0) ∧
    (8 * N ≤ k.val →
      st.h ≤ certD ∧ st.w = certA ∧ certWerr st = 0 ∧
      (∀ i : Fin 16, 13 ≤ i.val → st.z i = 1)) := by
  unfold certState
  by_cases hlast : k.val = 19 * N
  · simp only [hlast, ite_true]
    have h := segState_inv hN (seg := 18) (r := N) (by omega) (by omega)
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
            fun hle => by omega, fun _ hle => by omega, fun _ hle => by omega,
            fun _ => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)⟩
  · simp only [hlast, ite_false]
    have hklt : k.val < 19 * N := by have := k.isLt; omega
    have hseg : k.val / N < 19 := Nat.div_lt_of_lt_mul (by omega)
    have hr : k.val % N ≤ N := Nat.le_of_lt (Nat.mod_lt k.val hN)
    have h := segState_inv hN (seg := k.val / N) (r := k.val % N) hseg hr
    have hdiv_mod := Nat.div_add_mod k.val N
    have hk_eq : k.val = N * (k.val / N) + k.val % N := by omega
    have hr_lt : k.val % N < N := Nat.mod_lt k.val hN
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
            h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
            ?_, ?_, ?_, ?_⟩
    · intro hle
      by_cases hkN : k.val = N
      · have hd1 : k.val / N = 1 := by rw [hkN]; exact Nat.div_self hN
        have hm0 : k.val % N = 0 := by rw [hkN]; exact Nat.mod_self N
        have heq : segState N (k.val / N) (k.val % N) = segState N 0 N := by
          rw [hd1, hm0, ← segState_junction N hN 0 (by omega)]
        rw [heq]
        have h0 := segState_inv hN (seg := 0) (r := N) (by omega) (by omega)
        exact h0.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      · have hd0 : k.val / N = 0 := Nat.div_eq_of_lt (by omega)
        exact h.2.2.2.2.2.2.2.2.2.2.2.1 hd0
    · intro hlo hhi
      by_cases hk2N : k.val = 2 * N
      · have hd2 : k.val / N = 2 := by
          rw [hk2N, show 2 * N = N * 2 by omega, Nat.mul_div_right 2 hN]
        have hm0 : k.val % N = 0 := by
          rw [hk2N, show 2 * N = N * 2 by omega, Nat.mul_mod_right]
        have heq : segState N (k.val / N) (k.val % N) = segState N 1 N := by
          rw [hd2, hm0, ← segState_junction N hN 1 (by omega)]
        rw [heq]
        have h1 := segState_inv hN (seg := 1) (r := N) (by omega) (by omega)
        exact h1.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      · have hd1 : k.val / N = 1 := by
          have hlo1 : 1 ≤ k.val / N := Nat.div_pos hlo hN
          have hhi1 : k.val / N < 2 := by
            by_cases h2 : 2 ≤ k.val / N
            · have := Nat.mul_le_mul_left N h2; omega
            · omega
          omega
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 hd1
    · intro hlo hhi
      by_cases hk8N : k.val = 8 * N
      · have hd8 : k.val / N = 8 := by
          rw [hk8N, show 8 * N = N * 8 by omega, Nat.mul_div_right 8 hN]
        have hm0 : k.val % N = 0 := by
          rw [hk8N, show 8 * N = N * 8 by omega, Nat.mul_mod_right]
        have heq : segState N (k.val / N) (k.val % N) = segState N 7 N := by
          rw [hd8, hm0, ← segState_junction N hN 7 (by omega)]
        rw [heq]
        have h7 := segState_inv hN (seg := 7) (r := N) (by omega) (by omega)
        exact h7.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
      · have hd2 : 2 ≤ k.val / N := by
          by_cases h0 : k.val / N < 2
          · have : k.val / N ≤ 1 := by omega
            have := Nat.mul_le_mul_left N this; omega
          · omega
        have hd7 : k.val / N ≤ 7 := by
          by_cases h8 : 8 ≤ k.val / N
          · have := Nat.mul_le_mul_left N h8; omega
          · omega
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hd2 hd7
    · intro hlo
      have hd8 : 8 ≤ k.val / N := by
        by_cases h7 : k.val / N < 8
        · have : k.val / N ≤ 7 := by omega
          have := Nat.mul_le_mul_left N this; omega
        · omega
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hd8

/-- Global step invariants for `j : Fin (19 * N)`. -/
private theorem certState_step_props {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) :
    let st1 := certState N j.castSucc
    let st2 := certState N j.succ
    let D := certDscale N
    st2.u ≤ st1.u ∧ st1.u - st2.u ≤ 10 / (N : Rat) ∧
    st2.h ≤ st1.h ∧ st1.h - st2.h ≤ 10 / (N : Rat) ∧
    st1.w ≤ st2.w ∧ st2.w - st1.w ≤ 2 / (N : Rat) ∧
    (∀ i : Fin 16, st1.z i ≤ st2.z i ∧ st2.z i - st1.z i ≤ 5001 / (N : Rat)) ∧
    (N ≤ j.val → ∀ i : Fin 16, st2.h * st2.z i - st1.h * st1.z i ≤ 1 / (D : Rat)) := by
  have hs := certState_step N hN j
  have hseg : j.val / N < 19 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
  have hr : j.val % N < N := Nat.mod_lt j.val hN
  have h := segState_step hN hseg hr
  dsimp only []
  rw [hs.1, hs.2]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_⟩
  intro hN_le
  exact h.2.2.2.2.2.2.2 (Nat.div_pos hN_le hN)

/-- Nonnegativity of every step increment `certSched N j i c ≥ 0`. -/
theorem certSched_nonneg {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (i c : Fin 17) :
    0 ≤ certSched N j i c := by
  unfold certSched pathIncrements certPath
  have h1 := certState_inv hN j.castSucc
  have h2 := certState_inv hN j.succ
  have hs := certState_step_props hN j
  have hmono := rank2W_mono certK certQ certDclip
    (certState N j.castSucc).u (certState N j.castSucc).h (certState N j.castSucc).w (certState N j.castSucc).z
    (certState N j.succ).u (certState N j.succ).h (certState N j.succ).w (certState N j.succ).z
    (fun r => by have := (cert_streams_basic.2.2.1 r).1; grind)
    (fun r => by have := (cert_streams_basic.1 r).1; grind)
    (by have := h2.1; grind)
    hs.1
    h1.2.2.2.1
    hs.2.2.1
    (fun r => by
      have := (cert_streams_basic.2.2.2.2.1 r).2
      have := cert_knots_ordered.2.2.2.1 ⟨16, by omega⟩
      have := cert_knots_endpoints.2.2.2.1
      have hT : certT = 69 / 200 := rfl
      have := certD_lt_T
      grind)
    hs.2.2.2.2.1
    (fun r => (h1.2.2.2.2.2.2.1 r).1)
    (fun r => (hs.2.2.2.2.2.2.1 r).1)
    i c
  grind

private theorem rmax_sub_le (a b d : Rat) (hba : b ≤ a) :
    rmax a d - rmax b d ≤ a - b := by
  unfold rmax
  split <;> split <;> grind

/-- Explicit uniform entry bound `certSched N j i c ≤ 7000 / N` for all `j, i, c`. -/
theorem certSched_entry_bound {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (i c : Fin 17) :
    certSched N j i c ≤ (7000 : Rat) / (N : Rat) := by
  unfold certSched pathIncrements certPath
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have h1 := certState_inv hN j.castSucc
  have h2 := certState_inv hN j.succ
  have hs := certState_step_props hN j
  let st1 := certState N j.castSucc
  let st2 := certState N j.succ
  change rank2W certK certQ certDclip st2.u st2.h st2.w st2.z i c -
      rank2W certK certQ certDclip st1.u st1.h st1.w st1.z i c ≤ (7000 : Rat) / (N : Rat)
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ c
    · rw [rank2W_00, rank2W_00]
      have h2_7 : (2 : Rat) / (N : Rat) ≤ (7000 : Rat) / (N : Rat) := by
        have := rat_div_nonneg (show 0 ≤ (6998 : Rat) by grind) hNpos; grind
      have := hs.2.2.2.2.2.1
      grind
    · intro c'
      rw [rank2W_0j, rank2W_0j]
      have hkc : certK c' ≤ 2 := (cert_streams_basic.2.2.1 c').2
      have hkc0 : 0 ≤ certK c' := by have := (cert_streams_basic.2.2.1 c').1; grind
      have hqc : certQ c' ≤ 1 / 4 := (cert_streams_basic.1 c').2
      have hqc0 : 0 ≤ certQ c' := by have := (cert_streams_basic.1 c').1; grind
      have hkq : certK c' * certQ c' ≤ 1 / 2 := by
        have ha := Rat.mul_nonneg (show 0 ≤ 2 - certK c' by grind) hqc0
        have hb := Rat.mul_nonneg (show 0 ≤ (2 : Rat) by grind) (show 0 ≤ 1 / 4 - certQ c' by grind)
        grind
      have hkq0 : 0 ≤ certK c' * certQ c' := Rat.mul_nonneg hkc0 hqc0
      have hdz := hs.2.2.2.2.2.2.1 c'
      have ha := Rat.mul_nonneg (show 0 ≤ 1 / 2 - certK c' * certQ c' by grind)
        (show 0 ≤ st2.z c' - st1.z c' by grind)
      have hb := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 2 by grind)
        (show 0 ≤ 5001 / (N : Rat) - (st2.z c' - st1.z c') by grind)
      have hle : (1 : Rat) / 2 * (5001 / (N : Rat)) ≤ 7000 / (N : Rat) := by
        have := rat_div_nonneg (show 0 ≤ (8999 : Rat) / 2 by grind) hNpos; grind
      grind
  · intro i'
    have hki_lo : (3 : Rat) / 2 ≤ certK i' := (cert_streams_basic.2.2.1 i').1
    have hki_pos : 0 < certK i' := by grind
    have hki_ne : certK i' ≠ 0 := by grind
    refine Fin.cases ?_ ?_ c
    · rw [rank2W_i0, rank2W_i0]
      have hd1 : certDclip i' ≤ 1 := by
        have := (cert_streams_basic.2.2.2.2.1 i').2
        have := certD_lt_T
        unfold certT at this; grind
      have hrm_le : rmax st2.h (certDclip i') ≤ rmax st1.h (certDclip i') :=
        rmax_mono_left hs.2.2.1
      have hrm_diff : rmax st1.h (certDclip i') - rmax st2.h (certDclip i') ≤ 10 / (N : Rat) := by
        have := rmax_sub_le st1.h st2.h (certDclip i') hs.2.2.1; grind
      have hrm2_le1 : rmax st2.h (certDclip i') ≤ 1 := rmax_le_one h2.2.2.2.1 hd1
      have hnum : (1 - rmax st2.h (certDclip i')) * st2.z i' -
          (1 - rmax st1.h (certDclip i')) * st1.z i' ≤ 5011 / (N : Rat) := by
        have heq : (1 - rmax st2.h (certDclip i')) * st2.z i' -
            (1 - rmax st1.h (certDclip i')) * st1.z i' =
            (rmax st1.h (certDclip i') - rmax st2.h (certDclip i')) * st1.z i' +
            (1 - rmax st2.h (certDclip i')) * (st2.z i' - st1.z i') := by grind
        have hz1 := (h1.2.2.2.2.2.2.1 i').1
        have hz2 := (h1.2.2.2.2.2.2.1 i').2
        have hzs := (hs.2.2.2.2.2.2.1 i').1
        have hrm2_nn : 0 ≤ rmax st2.h (certDclip i') := by
          unfold rmax; have := h2.2.2.1; have := (cert_streams_basic.2.2.2.2.1 i').1; split <;> grind
        have ha := Rat.mul_nonneg (show 0 ≤ rmax st1.h (certDclip i') - rmax st2.h (certDclip i') by grind)
          (show 0 ≤ 1 - st1.z i' by grind)
        have hb := Rat.mul_nonneg hrm2_nn (show 0 ≤ st2.z i' - st1.z i' by grind)
        have := (hs.2.2.2.2.2.2.1 i').2
        grind
      have hdiv : ((1 - rmax st2.h (certDclip i')) * st2.z i' -
          (1 - rmax st1.h (certDclip i')) * st1.z i') / certK i' ≤ 7000 / (N : Rat) := by
        have hmul : (1 - rmax st2.h (certDclip i')) * st2.z i' -
            (1 - rmax st1.h (certDclip i')) * st1.z i' ≤ (7000 / (N : Rat)) * certK i' := by
          have ha := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (7000 : Rat) by grind) hNpos)
            (show 0 ≤ certK i' - 3 / 2 by grind)
          have hb := rat_div_nonneg (show 0 ≤ (5389 : Rat) by grind) hNpos
          grind
        have hd := rat_div_nonneg (show 0 ≤ (7000 / (N : Rat)) * certK i' -
          ((1 - rmax st2.h (certDclip i')) * st2.z i' -
           (1 - rmax st1.h (certDclip i')) * st1.z i') by grind) hki_pos
        have heq_d : ((7000 / (N : Rat)) * certK i' -
          ((1 - rmax st2.h (certDclip i')) * st2.z i' -
           (1 - rmax st1.h (certDclip i')) * st1.z i')) / certK i' =
          7000 / (N : Rat) - ((1 - rmax st2.h (certDclip i')) * st2.z i' -
           (1 - rmax st1.h (certDclip i')) * st1.z i') / certK i' := by grind
        grind
      have heq_sub : (1 - rmax st2.h (certDclip i')) * st2.z i' / certK i' -
          (1 - rmax st1.h (certDclip i')) * st1.z i' / certK i' =
          ((1 - rmax st2.h (certDclip i')) * st2.z i' -
           (1 - rmax st1.h (certDclip i')) * st1.z i') / certK i' := by grind
      grind
    · intro c'
      rw [rank2W_ij, rank2W_ij]
      have hkc : certK c' ≤ 2 := (cert_streams_basic.2.2.1 c').2
      have hkc0 : 0 ≤ certK c' := by have := (cert_streams_basic.2.2.1 c').1; grind
      have hqc : certQ c' ≤ 1 / 4 := (cert_streams_basic.1 c').2
      have hqc0 : 0 ≤ certQ c' := by have := (cert_streams_basic.1 c').1; grind
      have hkq : certK c' * certQ c' ≤ 1 / 2 := by
        have ha := Rat.mul_nonneg (show 0 ≤ 2 - certK c' by grind) hqc0
        have hb := Rat.mul_nonneg (show 0 ≤ (2 : Rat) by grind) (show 0 ≤ 1 / 4 - certQ c' by grind)
        grind
      have hkq0 : 0 ≤ certK c' * certQ c' := Rat.mul_nonneg hkc0 hqc0
      have hcoef : certK c' * certQ c' / certK i' ≤ 1 / 3 := by
        have hm : certK c' * certQ c' ≤ (1 / 3) * certK i' := by grind
        have hd := rat_div_nonneg (show 0 ≤ (1 / 3) * certK i' - certK c' * certQ c' by grind) hki_pos
        have heq_c : ((1 / 3) * certK i' - certK c' * certQ c') / certK i' =
          1 / 3 - certK c' * certQ c' / certK i' := by grind
        grind
      have hcoef0 : 0 ≤ certK c' * certQ c' / certK i' := rat_div_nonneg hkq0 hki_pos
      have hu1_pos : (0 : Rat) < st1.u := by have := h1.1; grind
      have hu2_pos : (0 : Rat) < st2.u := by have := h2.1; grind
      have hu1_ne : st1.u ≠ 0 := by grind
      have hu2_ne : st2.u ≠ 0 := by grind
      have hz1i := h1.2.2.2.2.2.2.1 i'
      have hz1c := h1.2.2.2.2.2.2.1 c'
      have hz2c := h2.2.2.2.2.2.2.1 c'
      have hzsi := hs.2.2.2.2.2.2.1 i'
      have hzsc := hs.2.2.2.2.2.2.1 c'
      have hprod_diff : st2.z i' * st2.z c' - st1.z i' * st1.z c' ≤ 10002 / (N : Rat) := by
        have heq : st2.z i' * st2.z c' - st1.z i' * st1.z c' =
            (st2.z i' - st1.z i') * st2.z c' + st1.z i' * (st2.z c' - st1.z c') := by grind
        have ha := Rat.mul_nonneg (show 0 ≤ st2.z i' - st1.z i' by grind) (show 0 ≤ 1 - st2.z c' by grind)
        have hb := Rat.mul_nonneg (show 0 ≤ 1 - st1.z i' by grind) (show 0 ≤ st2.z c' - st1.z c' by grind)
        grind
      have hzprod1_nn : 0 ≤ st1.z i' * st1.z c' := Rat.mul_nonneg hz1i.1 hz1c.1
      have hzprod1_le1 : st1.z i' * st1.z c' ≤ 1 := by
        have := Rat.mul_nonneg hz1i.1 (show 0 ≤ 1 - st1.z c' by grind)
        have := hz1i.2
        grind
      have hterm1 : (st2.z i' * st2.z c' - st1.z i' * st1.z c') / st2.u ≤ 20004 / (N : Rat) := by
        have hm : st2.z i' * st2.z c' - st1.z i' * st1.z c' ≤ (20004 / (N : Rat)) * st2.u := by
          have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (20004 : Rat) by grind) hNpos)
            (show 0 ≤ st2.u - 1 / 2 by have := h2.1; grind)
          grind
        have hd := rat_div_nonneg (show 0 ≤ (20004 / (N : Rat)) * st2.u -
          (st2.z i' * st2.z c' - st1.z i' * st1.z c') by grind) hu2_pos
        have heq_t : ((20004 / (N : Rat)) * st2.u -
          (st2.z i' * st2.z c' - st1.z i' * st1.z c')) / st2.u =
          20004 / (N : Rat) - (st2.z i' * st2.z c' - st1.z i' * st1.z c') / st2.u := by grind
        grind
      have hterm2 : st1.z i' * st1.z c' * (st1.u - st2.u) / (st1.u * st2.u) ≤ 40 / (N : Rat) := by
        have hden : (1 : Rat) / 4 ≤ st1.u * st2.u := by
          have a := Rat.mul_nonneg (show 0 ≤ st1.u - 1 / 2 by have := h1.1; grind) (show 0 ≤ st2.u by grind)
          have b := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 2 by grind) (show 0 ≤ st2.u - 1 / 2 by have := h2.1; grind)
          grind
        have hnum : st1.z i' * st1.z c' * (st1.u - st2.u) ≤ 10 / (N : Rat) := by
          have a := Rat.mul_nonneg (show 0 ≤ 1 - st1.z i' * st1.z c' by grind)
            (show 0 ≤ st1.u - st2.u by have := hs.1; grind)
          have := hs.2.1
          grind
        have hm : st1.z i' * st1.z c' * (st1.u - st2.u) ≤ (40 / (N : Rat)) * (st1.u * st2.u) := by
          have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (40 : Rat) by grind) hNpos)
            (show 0 ≤ st1.u * st2.u - 1 / 4 by grind)
          grind
        have hu12_ne : st1.u * st2.u ≠ 0 := by grind
        have hd := rat_div_nonneg (show 0 ≤ (40 / (N : Rat)) * (st1.u * st2.u) -
          st1.z i' * st1.z c' * (st1.u - st2.u) by grind) (Rat.mul_pos hu1_pos hu2_pos)
        have heq_t : ((40 / (N : Rat)) * (st1.u * st2.u) -
          st1.z i' * st1.z c' * (st1.u - st2.u)) / (st1.u * st2.u) =
          40 / (N : Rat) - st1.z i' * st1.z c' * (st1.u - st2.u) / (st1.u * st2.u) := by grind
        grind
      have hfrac_diff : st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u ≤ 20044 / (N : Rat) := by
        have heq : st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u =
            (st2.z i' * st2.z c' - st1.z i' * st1.z c') / st2.u +
            st1.z i' * st1.z c' * (st1.u - st2.u) / (st1.u * st2.u) := by
          have hu12 : st1.u * st2.u ≠ 0 := by grind
          grind
        grind
      have hfrac_nn : 0 ≤ st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u := by
        have hnum1 : st1.z i' * st1.z c' ≤ st2.z i' * st2.z c' := by
          have heq : st2.z i' * st2.z c' - st1.z i' * st1.z c' =
              (st2.z i' - st1.z i') * st2.z c' + st1.z i' * (st2.z c' - st1.z c') := by grind
          have a := Rat.mul_nonneg (show 0 ≤ st2.z i' - st1.z i' by grind) hz2c.1
          have b := Rat.mul_nonneg hz1i.1 (show 0 ≤ st2.z c' - st1.z c' by grind)
          grind
        have a := Rat.mul_nonneg (show 0 ≤ st2.z i' * st2.z c' - st1.z i' * st1.z c' by grind)
          (show 0 ≤ st1.u by grind)
        have b := Rat.mul_nonneg hzprod1_nn (show 0 ≤ st1.u - st2.u by have := hs.1; grind)
        have hu12_ne : st1.u * st2.u ≠ 0 := by grind
        have hd := rat_div_nonneg (show 0 ≤ st2.z i' * st2.z c' * st1.u - st1.z i' * st1.z c' * st2.u by grind)
          (Rat.mul_pos hu1_pos hu2_pos)
        have heq : (st2.z i' * st2.z c' * st1.u - st1.z i' * st1.z c' * st2.u) / (st1.u * st2.u) =
            st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u := by grind
        grind
      have hm1 := Rat.mul_nonneg (show 0 ≤ 1 / 3 - certK c' * certQ c' / certK i' by grind) hfrac_nn
      have hm2 := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 3 by grind)
        (show 0 ≤ 20044 / (N : Rat) - (st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u) by grind)
      have heq : certK c' * certQ c' * (st2.z i' * st2.z c') / (certK i' * st2.u) -
          certK c' * certQ c' * (st1.z i' * st1.z c') / (certK i' * st1.u) =
          (certK c' * certQ c' / certK i') * (st2.z i' * st2.z c' / st2.u - st1.z i' * st1.z c' / st1.u) := by
        grind
      have h7000 : (1 : Rat) / 3 * (20044 / (N : Rat)) ≤ 7000 / (N : Rat) := by
        have := rat_div_nonneg (show 0 ≤ (956 : Rat) / 3 by grind) hNpos; grind
      grind

/-! ### Part 5: Diagonal & Off-Diagonal Positive Variation Bounds (`Apos`, `Bpos`) -/

private theorem certState_h_ge_D {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) (hk : k.val ≤ 8 * N) :
    certD ≤ (certState N k).h := by
  have hinv := certState_inv hN k
  have hDT := certD_lt_T
  have hT1 : certT ≤ 1 := by unfold certT; grind
  by_cases hk1 : k.val ≤ N
  · have := (hinv.2.2.2.2.2.2.2.2.2.2.2.1 hk1).1; grind
  · by_cases hk2 : k.val ≤ 2 * N
    · have := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hk2).1; grind
    · exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) hk).1

private theorem certState_w_eq_A {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) (hk : 2 * N ≤ k.val) :
    (certState N k).w = certA := by
  have hinv := certState_inv hN k
  by_cases hk8 : k.val ≤ 8 * N
  · exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk hk8).2.2.1
  · exact (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)).2.1

private theorem certState_N_eq_phase0N {N : Nat} (hN : 0 < N) :
    certState N ⟨N, by omega⟩ = phase0State N N := by
  unfold certState
  have hne : ¬ (N = 19 * N) := by omega
  simp only [hne, ite_false]
  rw [Nat.div_self hN, Nat.mod_self N, ← segState_junction N hN 0 (by omega)]
  rfl

private theorem mul_N_div_D_le {N : Nat} (hN : 0 < N) {a b : Rat} (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * (N : Rat) * (N : Rat) + b * (N : Rat)) / (certDscale N : Rat) ≤
      (a + b) / (1000000000000 : Rat) := by
  have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
  have hNge1 : (1 : Rat) ≤ (N : Rat) := natCast_le_rat hN
  have hN_le_sq : (N : Rat) ≤ (N : Rat) * (N : Rat) := by
    have := Rat.mul_nonneg (show 0 ≤ (N : Rat) - 1 by grind) (show 0 ≤ (N : Rat) by grind)
    grind
  have hb_le : b * (N : Rat) ≤ b * ((N : Rat) * (N : Rat)) := by
    have := Rat.mul_nonneg hb (show 0 ≤ (N : Rat) * (N : Rat) - (N : Rat) by grind)
    grind
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat (certDscale_pos hN)
  have hD_eq : (certDscale N : Rat) = 1000000000000 * ((N : Rat) * (N : Rat)) := by
    unfold certDscale
    simp only [Rat.natCast_mul]
    grind
  have hNN_pos : (0 : Rat) < (N : Rat) * (N : Rat) := Rat.mul_pos hNpos hNpos
  have hNN_ne : (N : Rat) * (N : Rat) ≠ 0 := by grind
  have hnum : a * (N : Rat) * (N : Rat) + b * (N : Rat) ≤ (a + b) * ((N : Rat) * (N : Rat)) := by
    grind
  have hd := rat_div_nonneg (show 0 ≤ (a + b) * ((N : Rat) * (N : Rat)) -
    (a * (N : Rat) * (N : Rat) + b * (N : Rat)) by grind) hDpos
  rw [hD_eq] at hd ⊢
  generalize a * (N : Rat) * (N : Rat) + b * (N : Rat) = X at hd ⊢
  generalize (N : Rat) * (N : Rat) = M at hNN_ne hd ⊢
  have heq1 : ((a + b) * M - X) / (1000000000000 * M) = (a + b) / 1000000000000 - X / (1000000000000 * M) := by
    grind
  grind

private theorem posPart_le_of_rabs {x e : Rat} (he : 0 ≤ e) (hx : rabs x ≤ e) : posPart x ≤ e := by
  have := le_rabs x
  unfold posPart; split <;> grind

private theorem certK_ne_zero (i : Fin 16) : certK i ≠ 0 := by
  have := (cert_streams_basic.2.2.1 i).1; grind

private theorem certKQ_bounds (i : Fin 16) : 0 ≤ certK i * certQ i ∧ certK i * certQ i ≤ 1 / 2 := by
  have hk := cert_streams_basic.2.2.1 i
  have hq := cert_streams_basic.1 i
  have ha := Rat.mul_nonneg (show 0 ≤ 2 - certK i by grind) (show 0 ≤ certQ i by grind)
  have hb := Rat.mul_nonneg (show 0 ≤ (2 : Rat) by grind) (show 0 ≤ 1 / 4 - certQ i by grind)
  exact ⟨Rat.mul_nonneg (by grind) (by grind), by grind⟩

/-- Exact matrix entry of `H(certPath N k)` at step `k`. -/
private def Hcert (N : Nat) (k : Fin (19 * N + 1)) (b c : Fin 17) : Rat :=
  Hmat certLam (certPath N k) b c

private theorem Hdiff_certSched_eq {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (b c : Fin 17) :
    Hdiff certLam (certSched N) j b c = Hcert N j.succ b c - Hcert N j.castSucc b c := by
  unfold Hcert certSched
  exact Hdiff_pathIncrements certLam (certPath N) (certPath_zero N hN) j b c

private theorem Hcert_ij_bound {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) (i' j' : Fin 16) :
    0 ≤ Hcert N k i'.succ j'.succ ∧ Hcert N k i'.succ j'.succ ≤ 4 / (certDscale N : Rat) := by
  unfold Hcert certPath certLam
  dsimp only []
  have hinv := certState_inv hN k
  let st := certState N k
  have hu_ne : st.u ≠ 0 := by have := hinv.1; grind
  rw [Hmat_rank2W_ij certB certK certQ certDclip st.u st.h st.w st.z hu_ne certK_ne_zero i' j']
  have hδ : certDelta st = st.u * (1 - st.u) - fsum 16 (fun r => certQ r * st.z r * st.z r) := rfl
  rw [← hδ]
  have hB : 0 ≤ certB ∧ certB ≤ 1 := by have := cert_params_basic; grind
  have hki := certKQ_bounds i'
  have hkj := certKQ_bounds j'
  have hzi := hinv.2.2.2.2.2.2.1 i'
  have hzj := hinv.2.2.2.2.2.2.1 j'
  have hzprod : 0 ≤ st.z i' * st.z j' ∧ st.z i' * st.z j' ≤ 1 := by
    have a := Rat.mul_nonneg hzi.1 hzj.1
    have b := Rat.mul_nonneg hzi.1 (show 0 ≤ 1 - st.z j' by grind)
    exact ⟨a, by grind⟩
  have hkqp : 0 ≤ (certK i' * certQ i') * (certK j' * certQ j') ∧
      (certK i' * certQ i') * (certK j' * certQ j') ≤ 1 / 4 := by
    have a := Rat.mul_nonneg hki.1 hkj.1
    have b := Rat.mul_nonneg (show 0 ≤ 1 / 2 - certK i' * certQ i' by grind) hkj.1
    have c := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 2 by grind) (show 0 ≤ 1 / 2 - certK j' * certQ j' by grind)
    exact ⟨a, by grind⟩
  have hcoef_nn : 0 ≤ certB * ((certK i' * certQ i') * (certK j' * certQ j')) * (st.z i' * st.z j') :=
    Rat.mul_nonneg (Rat.mul_nonneg hB.1 hkqp.1) hzprod.1
  have hcoef_le : certB * ((certK i' * certQ i') * (certK j' * certQ j')) * (st.z i' * st.z j') ≤ 1 / 4 := by
    have ha := Rat.mul_nonneg (show 0 ≤ 1 - certB by grind) hkqp.1
    have hb := Rat.mul_nonneg (show 0 ≤ (1 : Rat) by grind) (show 0 ≤ 1 / 4 - (certK i' * certQ i') * (certK j' * certQ j') by grind)
    have hc : certB * ((certK i' * certQ i') * (certK j' * certQ j')) ≤ 1 / 4 := by grind
    have hd := Rat.mul_nonneg (Rat.mul_nonneg hB.1 hkqp.1) (show 0 ≤ 1 - st.z i' * st.z j' by grind)
    grind
  have hu2_pos : 0 < st.u * st.u := by have := hinv.1; exact Rat.mul_pos (by grind) (by grind)
  have hu2_ge : (1 : Rat) / 4 ≤ st.u * st.u := by
    have ha := Rat.mul_nonneg (show 0 ≤ st.u - 1 / 2 by have := hinv.1; grind) (show 0 ≤ st.u by have := hinv.1; grind)
    have hb := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 2 by grind) (show 0 ≤ st.u - 1 / 2 by have := hinv.1; grind)
    grind
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat (certDscale_pos hN)
  have hδ0 : 0 ≤ certDelta st := hinv.2.2.2.2.2.2.2.1
  have hδ4 : certDelta st ≤ 4 / (certDscale N : Rat) := hinv.2.2.2.2.2.2.2.2.1
  have hfrac_nn : 0 ≤ certDelta st / (st.u * st.u) := rat_div_nonneg hδ0 hu2_pos
  have hfrac_le : certDelta st / (st.u * st.u) ≤ 16 / (certDscale N : Rat) := by
    have hmul : certDelta st ≤ (16 / (certDscale N : Rat)) * (st.u * st.u) := by
      have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (16 : Rat) by grind) hDpos)
        (show 0 ≤ st.u * st.u - 1 / 4 by grind)
      grind
    have hd := rat_div_nonneg (show 0 ≤ (16 / (certDscale N : Rat)) * (st.u * st.u) - certDelta st by grind) hu2_pos
    have hu2_ne : st.u * st.u ≠ 0 := by grind
    have heq : ((16 / (certDscale N : Rat)) * (st.u * st.u) - certDelta st) / (st.u * st.u) =
        16 / (certDscale N : Rat) - certDelta st / (st.u * st.u) := by grind
    grind
  have heq : certB * certK i' * certK j' * certQ i' * certQ j' * st.z i' * st.z j' *
      (certDelta st / (st.u * st.u)) =
      (certB * ((certK i' * certQ i') * (certK j' * certQ j')) * (st.z i' * st.z j')) *
      (certDelta st / (st.u * st.u)) := by grind
  rw [heq]
  constructor
  · exact Rat.mul_nonneg hcoef_nn hfrac_nn
  · have ha := Rat.mul_nonneg (show 0 ≤ 1 / 4 - certB * ((certK i' * certQ i') * (certK j' * certQ j')) * (st.z i' * st.z j') by grind) hfrac_nn
    have hb := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 4 by grind) (show 0 ≤ 16 / (certDscale N : Rat) - certDelta st / (st.u * st.u) by grind)
    grind

private theorem Hdiff_ij_posPart_le {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (i' j' : Fin 16) :
    posPart (Hdiff certLam (certSched N) j i'.succ j'.succ) ≤ 4 / (certDscale N : Rat) := by
  rw [Hdiff_certSched_eq hN]
  have h1 := Hcert_ij_bound hN j.castSucc i' j'
  have h2 := Hcert_ij_bound hN j.succ i' j'
  have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat (certDscale_pos hN)
  have h4nn : 0 ≤ 4 / (certDscale N : Rat) := rat_div_nonneg (by grind) hDpos
  unfold posPart; split <;> grind

/-- `(0, 0)` block of `H(certPath N k)` is identically `0` on Phase 0 (`k ≤ N`). -/
private theorem Hcert_00_phase0 {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) (hk : k.val ≤ N) :
    Hcert N k 0 0 = 0 := by
  unfold Hcert certPath certLam
  dsimp only []
  have hinv := certState_inv hN k
  have hk0 := hinv.2.2.2.2.2.2.2.2.2.2.2.1 hk
  rw [Hmat_rank2W_00 certB certK certQ certDclip _ _ _ _ certK_ne_zero]
  rw [hk0.1, hk0.2.1]
  have hz : fsum 16 (fun r => (1 - rmax 1 (certDclip r)) * (1 - rmax 1 (certDclip r)) *
      certQ r * (certState N k).z r * (certState N k).z r) = 0 := by
    rw [fsum_congr 16 _ (fun _ => 0)]
    · exact fsum_zero 16
    · intro r
      have hd1 : certDclip r ≤ 1 := by
        have := (cert_streams_basic.2.2.2.2.1 r).2
        have := certD_lt_T
        unfold certT at this; grind
      have hrm : rmax 1 (certDclip r) = 1 := by unfold rmax; split <;> grind
      rw [hrm]; grind
  rw [hz]; grind

/-- `(0, 0)` block is nonincreasing on Segments `2..18` (`2 * N ≤ j.val`). -/
private theorem Hdiff_00_seg2plus {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (hj : 2 * N ≤ j.val) :
    posPart (Hdiff certLam (certSched N) j 0 0) = 0 := by
  rw [Hdiff_certSched_eq hN]
  unfold Hcert certPath certLam
  dsimp only []
  have h1 := certState_inv hN j.castSucc
  have h2 := certState_inv hN j.succ
  have hs := certState_step_props hN j
  have hw1 : (certState N j.castSucc).w = certA := certState_w_eq_A hN j.castSucc (by simp [Fin.castSucc]; omega)
  have hw2 : (certState N j.succ).w = certA := certState_w_eq_A hN j.succ (by simp [Fin.succ]; omega)
  rw [Hmat_rank2W_00 certB certK certQ certDclip _ _ _ _ certK_ne_zero,
      Hmat_rank2W_00 certB certK certQ certDclip _ _ _ _ certK_ne_zero,
      hw1, hw2]
  have hsum_le :
      fsum 16 (fun r => (1 - rmax (certState N j.castSucc).h (certDclip r)) *
          (1 - rmax (certState N j.castSucc).h (certDclip r)) *
          certQ r * (certState N j.castSucc).z r * (certState N j.castSucc).z r) ≤
      fsum 16 (fun r => (1 - rmax (certState N j.succ).h (certDclip r)) *
          (1 - rmax (certState N j.succ).h (certDclip r)) *
          certQ r * (certState N j.succ).z r * (certState N j.succ).z r) := by
    apply fsum_le; intro r
    have hd1 : certDclip r ≤ 1 := by
      have := (cert_streams_basic.2.2.2.2.1 r).2
      have := certD_lt_T
      unfold certT at this; grind
    have hrm_le : rmax (certState N j.succ).h (certDclip r) ≤ rmax (certState N j.castSucc).h (certDclip r) :=
      rmax_mono_left hs.2.2.1
    have hrm1_le1 : rmax (certState N j.castSucc).h (certDclip r) ≤ 1 := rmax_le_one h1.2.2.2.1 hd1
    have h1r_nn : 0 ≤ 1 - rmax (certState N j.castSucc).h (certDclip r) := by grind
    have h2r_nn : 0 ≤ 1 - rmax (certState N j.succ).h (certDclip r) := by grind
    have hsq_r : (1 - rmax (certState N j.castSucc).h (certDclip r)) * (1 - rmax (certState N j.castSucc).h (certDclip r)) ≤
        (1 - rmax (certState N j.succ).h (certDclip r)) * (1 - rmax (certState N j.succ).h (certDclip r)) := by
      have ha := Rat.mul_nonneg h1r_nn (show 0 ≤ (1 - rmax (certState N j.succ).h (certDclip r)) -
        (1 - rmax (certState N j.castSucc).h (certDclip r)) by grind)
      have hb := Rat.mul_nonneg (show 0 ≤ (1 - rmax (certState N j.succ).h (certDclip r)) -
        (1 - rmax (certState N j.castSucc).h (certDclip r)) by grind) h2r_nn
      grind
    have hz1 := (h1.2.2.2.2.2.2.1 r).1
    have hzs := (hs.2.2.2.2.2.2.1 r).1
    have hsq_z : (certState N j.castSucc).z r * (certState N j.castSucc).z r ≤
        (certState N j.succ).z r * (certState N j.succ).z r := by
      have ha := Rat.mul_nonneg hz1 (show 0 ≤ (certState N j.succ).z r - (certState N j.castSucc).z r by grind)
      have hb := Rat.mul_nonneg (show 0 ≤ (certState N j.succ).z r - (certState N j.castSucc).z r by grind)
        (show 0 ≤ (certState N j.succ).z r by grind)
      grind
    have hq_nn : 0 ≤ certQ r := by have := (cert_streams_basic.1 r).1; grind
    have h1_nn : 0 ≤ (1 - rmax (certState N j.castSucc).h (certDclip r)) *
        (1 - rmax (certState N j.castSucc).h (certDclip r)) := Rat.mul_nonneg h1r_nn h1r_nn
    have hz1_sq_nn : 0 ≤ (certState N j.castSucc).z r * (certState N j.castSucc).z r := Rat.mul_nonneg hz1 hz1
    have ha := Rat.mul_nonneg
      (show 0 ≤ (1 - rmax (certState N j.succ).h (certDclip r)) * (1 - rmax (certState N j.succ).h (certDclip r)) -
        (1 - rmax (certState N j.castSucc).h (certDclip r)) * (1 - rmax (certState N j.castSucc).h (certDclip r)) by grind)
      (Rat.mul_nonneg hq_nn hz1_sq_nn)
    have hb := Rat.mul_nonneg
      (Rat.mul_nonneg h2r_nn h2r_nn)
      (Rat.mul_nonneg hq_nn (show 0 ≤ (certState N j.succ).z r * (certState N j.succ).z r -
        (certState N j.castSucc).z r * (certState N j.castSucc).z r by grind))
    grind
  have hB0 : 0 ≤ certB := by have := cert_params_basic; grind
  let s1 := fsum 16 (fun r => (1 - rmax (certState N j.castSucc).h (certDclip r)) *
      (1 - rmax (certState N j.castSucc).h (certDclip r)) *
      certQ r * (certState N j.castSucc).z r * (certState N j.castSucc).z r)
  let s2 := fsum 16 (fun r => (1 - rmax (certState N j.succ).h (certDclip r)) *
      (1 - rmax (certState N j.succ).h (certDclip r)) *
      certQ r * (certState N j.succ).z r * (certState N j.succ).z r)
  have hle : s1 ≤ s2 := hsum_le
  have hm := Rat.mul_nonneg hB0 (show 0 ≤ s2 - s1 by grind)
  change posPart (certB * (certA * (1 - certA) - s2) - certB * (certA * (1 - certA) - s1)) = 0
  unfold posPart; split <;> grind

/-- `(0, 0)` block on Phase 1 (`N ≤ k ≤ 2*N`) approximates `certB * ((h*u)(1 - h*u) - J_16)`. -/
private theorem Hcert_00_phase1_approx {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1))
    (hlo : N ≤ k.val) (hhi : k.val ≤ 2 * N) :
    let st := certState N k
    rabs (Hcert N k 0 0 - certB * (st.h * st.u * (1 - st.h * st.u) - knotJ ⟨16, by omega⟩)) ≤
      (3 * (N : Rat) + 5) / (certDscale N : Rat) := by
  dsimp only []
  unfold Hcert certPath certLam
  dsimp only []
  have hinv := certState_inv hN k
  have hph1 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hlo hhi
  let st := certState N k
  let D := certDscale N
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat (certDscale_pos hN)
  have hDT := certD_lt_T
  have hrm_eq : ∀ r : Fin 16, rmax st.h (certDclip r) = st.h := by
    intro r
    have := (cert_streams_basic.2.2.2.2.1 r).2
    unfold rmax; split <;> grind
  have hsum_rm : fsum 16 (fun r => (1 - rmax st.h (certDclip r)) * (1 - rmax st.h (certDclip r)) *
      certQ r * st.z r * st.z r) =
      (1 - st.h) * (1 - st.h) * fsum 16 (fun r => certQ r * st.z r * st.z r) := by
    rw [← fsum_mul_left]; apply fsum_congr; intro r; rw [hrm_eq r]; grind
  have hsp_zero : fsum 16 (fun r => posPart (certDclip r - st.h) * certQ r * st.z r * st.z r) = 0 := by
    rw [fsum_congr 16 _ (fun _ => 0)]
    · exact fsum_zero 16
    · intro r
      have := (cert_streams_basic.2.2.2.2.1 r).2
      have hpp : posPart (certDclip r - st.h) = 0 := by unfold posPart; split <;> grind
      rw [hpp]; grind
  have hwerr_eq : certWerr st = (1 - st.h) * st.u - st.w := by
    unfold certWerr; rw [hsp_zero]; grind
  have hSz_eq : fsum 16 (fun r => certQ r * st.z r * st.z r) = st.u * (1 - st.u) - certDelta st := by
    unfold certDelta; grind
  rw [Hmat_rank2W_00 certB certK certQ certDclip st.u st.h st.w st.z certK_ne_zero, hsum_rm, hSz_eq]
  let y := (1 - st.h) * st.u
  have hw_eq : st.w = y - certWerr st := by grind
  have hpoly : st.w * (1 - st.w) - (1 - st.h) * (1 - st.h) * (st.u * (1 - st.u) - certDelta st) -
      (st.h * st.u * (1 - st.h * st.u) - knotJ ⟨16, by omega⟩) =
      (-certWerr st) * (1 - st.w - y) + (1 - st.h) * (1 - st.h) * certDelta st +
      (knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u)) := by
    rw [hw_eq]; dsimp only [y]; grind
  have h1 : rabs ((-certWerr st) * (1 - st.w - y)) ≤ 3 * (N : Rat) / (D : Rat) := by
    have hw0 : 0 ≤ st.w ∧ st.w ≤ 1 := by
      have := hinv.2.2.2.2.1; have := certA_bounds; grind
    have hy0 : 0 ≤ y ∧ y ≤ 1 := by
      have ha := Rat.mul_nonneg (show 0 ≤ 1 - st.h by have := hinv.2.2.2.1; grind)
        (show 0 ≤ st.u by have := hinv.1; grind)
      have hb := Rat.mul_nonneg (show 0 ≤ st.h by have := hinv.2.2.1; grind)
        (show 0 ≤ st.u by have := hinv.1; grind)
      have hc : (1 - st.h) * st.u ≤ st.u := by grind
      have := hinv.2.1
      exact ⟨ha, by grind⟩
    have hbd : rabs (1 - st.w - y) ≤ 1 := by
      unfold rabs; split <;> grind
    have hwe : rabs (-certWerr st) ≤ 3 * (N : Rat) / (D : Rat) := by
      have hlo_w := hinv.2.2.2.2.2.2.2.2.2.1
      have hhi_w := hinv.2.2.2.2.2.2.2.2.2.2.1
      unfold rabs; split <;> grind
    rw [rabs_mul]
    have ha := Rat.mul_nonneg (show 0 ≤ 3 * (N : Rat) / (D : Rat) - rabs (-certWerr st) by grind)
      (rabs_nonneg (1 - st.w - y))
    have hb := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ 3 * (N : Rat) by
      have := natCast_le_rat (Nat.zero_le N); simp at this; grind) hDpos)
      (show 0 ≤ 1 - rabs (1 - st.w - y) by grind)
    grind
  have h2 : rabs ((1 - st.h) * (1 - st.h) * certDelta st) ≤ 4 / (D : Rat) := by
    have h1h : 0 ≤ 1 - st.h ∧ 1 - st.h ≤ 1 := by have := hinv.2.2.1; have := hinv.2.2.2.1; grind
    have hsq : 0 ≤ (1 - st.h) * (1 - st.h) ∧ (1 - st.h) * (1 - st.h) ≤ 1 := by
      have a := Rat.mul_nonneg h1h.1 h1h.1
      have b := Rat.mul_nonneg h1h.1 (show 0 ≤ 1 - (1 - st.h) by grind)
      exact ⟨a, by grind⟩
    have ha := Rat.mul_nonneg hsq.1 hinv.2.2.2.2.2.2.2.1
    have hb := Rat.mul_nonneg (show 0 ≤ 1 - (1 - st.h) * (1 - st.h) by grind) hinv.2.2.2.2.2.2.2.1
    have hc : (1 - st.h) * (1 - st.h) * certDelta st ≤ 4 / (D : Rat) := by
      have := hinv.2.2.2.2.2.2.2.2.1; grind
    rw [rabs_of_nonneg ha]; exact hc
  have h3 : rabs (knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u)) ≤ 1 / (D : Rat) := by
    have hhpos : 0 < st.h := by unfold certT at hph1; grind
    have hh2_pos : 0 < st.h * st.h := Rat.mul_pos hhpos hhpos
    have hh2_ne : st.h * st.h ≠ 0 := by grind
    have hh2_le1 : st.h * st.h ≤ 1 := by
      have := Rat.mul_nonneg (show 0 ≤ st.h by grind) (show 0 ≤ 1 - st.h by have := hinv.2.2.2.1; grind)
      grind
    have ha := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ st.h by grind) (show 0 ≤ st.h by grind)) hph1.2.1
    have hph1_hi : st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) ≤ 1 / (D : Rat) := hph1.2.2
    have hsub : 0 ≤ 1 / (D : Rat) - (st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h)) := by
      generalize st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h) = diff at hph1_hi ⊢
      grind
    have hb := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ st.h by grind) (show 0 ≤ st.h by grind)) hsub
    have hc := Rat.mul_nonneg (show 0 ≤ 1 - st.h * st.h by grind) (rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hDpos)
    have hex1 : st.h * st.h * (st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h)) =
        st.h * st.h * st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ := by grind
    rw [hex1] at ha
    have hnonpos : knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u) ≤ 0 := by grind
    have hex2 : st.h * st.h * (1 / (D : Rat) - (st.u * (1 - st.u) - knotJ ⟨16, by omega⟩ / (st.h * st.h))) =
        st.h * st.h * (1 / (D : Rat)) - (st.h * st.h * st.u * (1 - st.u) - knotJ ⟨16, by omega⟩) := by grind
    rw [hex2] at hb
    have hle1 : st.h * st.h * (1 / (D : Rat)) ≤ 1 / (D : Rat) := by grind
    unfold rabs; split <;> grind
  have hsum_rabs : rabs ((-certWerr st) * (1 - st.w - y) + (1 - st.h) * (1 - st.h) * certDelta st +
      (knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u))) ≤ (3 * (N : Rat) + 5) / (D : Rat) := by
    have t1 := rabs_add ((-certWerr st) * (1 - st.w - y) + (1 - st.h) * (1 - st.h) * certDelta st)
      (knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u))
    have t2 := rabs_add ((-certWerr st) * (1 - st.w - y)) ((1 - st.h) * (1 - st.h) * certDelta st)
    grind
  have hB : 0 ≤ certB ∧ certB ≤ 1 := by have := cert_params_basic; grind
  have hfac : certB * (st.w * (1 - st.w) - (1 - st.h) * (1 - st.h) * (st.u * (1 - st.u) - certDelta st)) -
      certB * (st.h * st.u * (1 - st.h * st.u) - knotJ ⟨16, by omega⟩) =
      certB * (st.w * (1 - st.w) - (1 - st.h) * (1 - st.h) * (st.u * (1 - st.u) - certDelta st) -
      (st.h * st.u * (1 - st.h * st.u) - knotJ ⟨16, by omega⟩)) := by grind
  rw [hfac, hpoly, rabs_mul, rabs_of_nonneg hB.1]
  have hm := Rat.mul_nonneg (show 0 ≤ 1 - certB by grind)
    (rabs_nonneg (-certWerr st * (1 - st.w - y) + (1 - st.h) * (1 - st.h) * certDelta st +
      (knotJ ⟨16, by omega⟩ - st.h * st.h * st.u * (1 - st.u))))
  grind

/-- Diagonal `(0, 0)` positive variation is bounded by `certAplus + 16 / 10^{12}`. -/
private theorem fsum_posPart_00_le {N : Nat} (hN : 0 < N) :
    fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 0)) ≤
      certAplus + (16 : Rat) / (1000000000000 : Rat) := by
  have h19 : 19 * N = 2 * N + 17 * N := by omega
  have hsplit1 := fsum_add_split (2 * N) (17 * N)
    (fun j : Fin (2 * N + 17 * N) => posPart (Hdiff certLam (certSched N) ⟨j.val, by omega⟩ 0 0))
  have hcast1 : fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 0)) =
      fsum (2 * N + 17 * N) (fun j => posPart (Hdiff certLam (certSched N) ⟨j.val, by omega⟩ 0 0)) :=
    fsum_cast h19 _ _ (fun _ _ _ => rfl)
  rw [hcast1, hsplit1]
  have htail_zero : fsum (17 * N) (fun r => posPart (Hdiff certLam (certSched N) ⟨2 * N + r.val, by omega⟩ 0 0)) = 0 := by
    rw [fsum_congr (17 * N) _ (fun _ => 0)]
    · exact fsum_zero (17 * N)
    · intro r; exact Hdiff_00_seg2plus hN ⟨2 * N + r.val, by omega⟩ (by simp)
  have h2N : 2 * N = N + N := by omega
  have hcast2 : fsum (2 * N) (fun j => posPart (Hdiff certLam (certSched N) ⟨j.val, by omega⟩ 0 0)) =
      fsum (N + N) (fun j => posPart (Hdiff certLam (certSched N) ⟨j.val, by omega⟩ 0 0)) :=
    fsum_cast h2N _ _ (fun _ _ _ => rfl)
  have hsplit2 := fsum_add_split N N
    (fun j : Fin (N + N) => posPart (Hdiff certLam (certSched N) ⟨j.val, by omega⟩ 0 0))
  have hhead_zero : fsum N (fun r => posPart (Hdiff certLam (certSched N) ⟨r.val, by omega⟩ 0 0)) = 0 := by
    rw [fsum_congr N _ (fun _ => 0)]
    · exact fsum_zero N
    · intro r
      rw [Hdiff_certSched_eq hN, Hcert_00_phase0 hN _ (by simp [Fin.succ]; omega),
          Hcert_00_phase0 hN _ (by simp [Fin.castSucc])]
      unfold posPart; split <;> grind
  rw [htail_zero, hcast2, hsplit2, hhead_zero]
  let D := certDscale N
  let x : Fin (N + 1) → Rat := fun r =>
    (certState N ⟨N + r.val, by omega⟩).h * (certState N ⟨N + r.val, by omega⟩).u
  have hx_dec : ∀ r : Fin N, x r.succ ≤ x r.castSucc := by
    intro r
    dsimp only [x]
    have h1 := certState_inv hN ⟨N + r.castSucc.val, by omega⟩
    have h2 := certState_inv hN ⟨N + r.succ.val, by omega⟩
    have hs := certState_step_props hN ⟨N + r.val, by omega⟩
    have hs_eq1 : (⟨N + r.val, by omega⟩ : Fin (19 * N)).castSucc = ⟨N + r.castSucc.val, by omega⟩ := by
      apply Fin.ext; simp
    have hs_eq2 : (⟨N + r.val, by omega⟩ : Fin (19 * N)).succ = ⟨N + r.succ.val, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hs_eq1, hs_eq2] at hs
    have ha := Rat.mul_nonneg (show 0 ≤ (certState N ⟨N + r.succ.val, by omega⟩).h by exact h2.2.2.1)
      (show 0 ≤ (certState N ⟨N + r.castSucc.val, by omega⟩).u - (certState N ⟨N + r.succ.val, by omega⟩).u by grind)
    have hb := Rat.mul_nonneg
      (show 0 ≤ (certState N ⟨N + r.castSucc.val, by omega⟩).h - (certState N ⟨N + r.succ.val, by omega⟩).h by grind)
      (show 0 ≤ (certState N ⟨N + r.castSucc.val, by omega⟩).u by have := h1.1; grind)
    grind
  have hB0 : 0 ≤ certB := by have := cert_params_basic; grind
  have hquad_pos : fsum N (fun r => posPart (Hdiff certLam (certSched N) ⟨N + r.val, by omega⟩ 0 0)) ≤
      fsum N (fun r => certB * posPart (x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc)) +
        2 * ((3 * (N : Rat) + 5) / (D : Rat))) := by
    apply fsum_le; intro r
    have hj_eq1 : (⟨N + r.val, by omega⟩ : Fin (19 * N)).castSucc = ⟨N + r.castSucc.val, by omega⟩ := by
      apply Fin.ext; simp
    have hj_eq2 : (⟨N + r.val, by omega⟩ : Fin (19 * N)).succ = ⟨N + r.succ.val, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [Hdiff_certSched_eq hN, hj_eq1, hj_eq2]
    have hlo1 : N ≤ (⟨N + r.castSucc.val, by omega⟩ : Fin (19 * N + 1)).val := by simp
    have hhi1 : (⟨N + r.castSucc.val, by omega⟩ : Fin (19 * N + 1)).val ≤ 2 * N := by
      have := r.isLt; simp; omega
    have hlo2 : N ≤ (⟨N + r.succ.val, by omega⟩ : Fin (19 * N + 1)).val := by simp
    have hhi2 : (⟨N + r.succ.val, by omega⟩ : Fin (19 * N + 1)).val ≤ 2 * N := by
      have := r.isLt; simp [Fin.succ]; omega
    have ha1 := Hcert_00_phase1_approx hN ⟨N + r.castSucc.val, by omega⟩ hlo1 hhi1
    have ha2 := Hcert_00_phase1_approx hN ⟨N + r.succ.val, by omega⟩ hlo2 hhi2
    have hap := posPart_approx_diff _ _ _ _ _ _ ha1 ha2
    have hmul : posPart (certB * (x r.succ * (1 - x r.succ) - knotJ ⟨16, by omega⟩) -
        certB * (x r.castSucc * (1 - x r.castSucc) - knotJ ⟨16, by omega⟩)) =
        certB * posPart (x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc)) := by
      have heq : certB * (x r.succ * (1 - x r.succ) - knotJ ⟨16, by omega⟩) -
          certB * (x r.castSucc * (1 - x r.castSucc) - knotJ ⟨16, by omega⟩) =
          certB * (x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc)) := by grind
      rw [heq]
      unfold posPart
      have hBpos : 0 < certB := by have := cert_params_basic; grind
      split <;> split
      · grind
      · rename_i hc1 hc2
        have := Rat.mul_nonneg hB0 (show 0 ≤ -(x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc)) by grind)
        grind
      · rename_i hc1 hc2
        have hp := Rat.mul_pos hBpos (show 0 < x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc) by grind)
        grind
      · grind
    dsimp only [x] at hmul
    rw [hmul] at hap
    have hD_eq : (D : Rat) = (certDscale N : Rat) := rfl
    rw [← hD_eq] at hap
    have heq2 : (3 * (N : Rat) + 5) / (D : Rat) + (3 * (N : Rat) + 5) / (D : Rat) =
        2 * ((3 * (N : Rat) + 5) / (D : Rat)) := by grind
    dsimp only [x]
    grind
  rw [fsum_add, fsum_mul_left, fsum_const] at hquad_pos
  have hquad_le := fsum_posPart_quad_noninc N x hx_dec
  have hx0_ge : knotJ ⟨16, by omega⟩ ≤ x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩) := by
    have hinv0 := certState_inv hN ⟨N, by omega⟩
    have hh1 := (hinv0.2.2.2.2.2.2.2.2.2.2.2.1 (by simp)).1
    have hph1 := (hinv0.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp) (by simp; omega)).2.1
    dsimp only [x]
    have hk_eq : (⟨N + (⟨0, by omega⟩ : Fin (N + 1)).val, by omega⟩ : Fin (19 * N + 1)) = ⟨N, by omega⟩ := by
      apply Fin.ext; simp
    rw [hh1] at hph1
    rw [hk_eq, hh1]
    grind
  have hmain_le : certB * fsum N (fun r => posPart (x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc))) ≤
      certAplus := by
    unfold certAplus
    have ha := Rat.mul_nonneg hB0 (show 0 ≤ (1 / 4 - x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩)) -
      fsum N (fun r => posPart (x r.succ * (1 - x r.succ) - x r.castSucc * (1 - x r.castSucc))) by grind)
    have hb := Rat.mul_nonneg hB0 (show 0 ≤ x ⟨0, by omega⟩ * (1 - x ⟨0, by omega⟩) - knotJ ⟨16, by omega⟩ by grind)
    grind
  have herr_le : (N : Rat) * (2 * ((3 * (N : Rat) + 5) / (D : Rat))) ≤ (16 : Rat) / (1000000000000 : Rat) := by
    have heq : (N : Rat) * (2 * ((3 * (N : Rat) + 5) / (D : Rat))) =
        (6 * (N : Rat) * (N : Rat) + 10 * (N : Rat)) / (certDscale N : Rat) := by
      grind
    rw [heq]
    have hm := mul_N_div_D_le hN (a := 6) (b := 10) (by grind) (by grind)
    grind
  have hcon : fsum N (fun r : Fin N => posPart (Hdiff certLam (certSched N) ⟨(⟨N + r.val, by omega⟩ : Fin (N + N)).val, by omega⟩ 0 0)) =
      fsum N (fun r => posPart (Hdiff certLam (certSched N) ⟨N + r.val, by omega⟩ 0 0)) :=
    fsum_congr N _ _ (fun _ => rfl)
  rw [hcon]
  grind

/-- Main theorem A: Diagonal positive variation `Apos certLam (certSched N) ≤ certAplus + 10⁻⁶`. -/
theorem Apos_certSched_le {N : Nat} (hN : 0 < N) :
    Apos certLam (certSched N) ≤ certAplus + (1 : Rat) / 1000000 := by
  unfold Apos
  have hswap : fsum (19 * N) (fun j => fsum 17 (fun b => posPart (Hdiff certLam (certSched N) j b b))) =
      fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 0)) +
      fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ i'.succ))) := by
    have hs1 : fsum (19 * N) (fun j => fsum 17 (fun b => posPart (Hdiff certLam (certSched N) j b b))) =
        fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 0) +
          fsum 16 (fun i' => posPart (Hdiff certLam (certSched N) j i'.succ i'.succ))) := by
      apply fsum_congr; intro j; exact fsum_succ_zero 16 _
    rw [hs1, fsum_add, fsum_swap]
  have hii_le : fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ i'.succ))) ≤
      (1216 : Rat) / (1000000000000 : Rat) := by
    have h1 : fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ i'.succ))) ≤
        fsum 16 (fun _ => ((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat))) := by
      apply fsum_le; intro i'
      have h2 : fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ i'.succ)) ≤
          fsum (19 * N) (fun _ => 4 / (certDscale N : Rat)) :=
        fsum_le _ _ _ (fun j => Hdiff_ij_posPart_le hN j i' i')
      rw [fsum_const] at h2; exact h2
    rw [fsum_const] at h1
    have hNnn : (0 : Rat) ≤ (N : Rat) := natCast_le_rat (Nat.zero_le N)
    have hDpos : (0 : Rat) < (certDscale N : Rat) := natCast_pos_rat (certDscale_pos hN)
    have h2 : (16 : Rat) * (((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat))) ≤
        (1216 : Rat) / (1000000000000 : Rat) := by
      have heq : (16 : Rat) * (((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat))) =
          (0 * (N : Rat) * (N : Rat) + 1216 * (N : Rat)) / (certDscale N : Rat) := by
        simp only [Rat.natCast_mul]; grind
      rw [heq]
      have hm := mul_N_div_D_le hN (a := 0) (b := 1216) (by grind) (by grind)
      grind
    grind
  have h00 := fsum_posPart_00_le hN
  rw [hswap]
  grind

/-- Perturbation term in `(0, j'.succ)` and `(i'.succ, 0)` blocks of `Hcert`. -/
private def HcertRowErr (N : Nat) (k : Fin (19 * N + 1)) (i' : Fin 16) : Rat :=
  let st := certState N k
  certB * certK i' * certQ i' * st.z i' * (certWerr st + (1 - st.h) * certDelta st / st.u)

private theorem HcertRowErr_rabs_le {N : Nat} (hN : 0 < N) (k : Fin (19 * N + 1)) (i' : Fin 16) :
    rabs (HcertRowErr N k i') ≤ (3 * (N : Rat) + 8) / (2 * (certDscale N : Rat)) := by
  unfold HcertRowErr
  dsimp only []
  have hinv := certState_inv hN k
  let st := certState N k
  let D := certDscale N
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat (certDscale_pos hN)
  have hNnn : (0 : Rat) ≤ (N : Rat) := natCast_le_rat (Nat.zero_le N)
  have hB : 0 ≤ certB ∧ certB ≤ 1 := by have := cert_params_basic; grind
  have hki := certKQ_bounds i'
  have hzi := hinv.2.2.2.2.2.2.1 i'
  have hcoef : 0 ≤ certB * certK i' * certQ i' * st.z i' ∧
      certB * certK i' * certQ i' * st.z i' ≤ 1 / 2 := by
    have heq : certB * certK i' * certQ i' * st.z i' = certB * (certK i' * certQ i') * st.z i' := by grind
    rw [heq]
    have a := Rat.mul_nonneg (Rat.mul_nonneg hB.1 hki.1) hzi.1
    have b := Rat.mul_nonneg (show 0 ≤ 1 - certB by grind) hki.1
    have c := Rat.mul_nonneg (show 0 ≤ (1 : Rat) by grind) (show 0 ≤ 1 / 2 - certK i' * certQ i' by grind)
    have d : certB * (certK i' * certQ i') ≤ 1 / 2 := by grind
    have e := Rat.mul_nonneg (Rat.mul_nonneg hB.1 hki.1) (show 0 ≤ 1 - st.z i' by grind)
    exact ⟨a, by grind⟩
  have hwe : rabs (certWerr st) ≤ 3 * (N : Rat) / (D : Rat) := by
    have hlo := hinv.2.2.2.2.2.2.2.2.2.1
    have hhi := hinv.2.2.2.2.2.2.2.2.2.2.1
    unfold rabs; split <;> grind
  have hd_u : 0 ≤ (1 - st.h) * certDelta st / st.u ∧ (1 - st.h) * certDelta st / st.u ≤ 8 / (D : Rat) := by
    have hu_pos : 0 < st.u := by have := hinv.1; grind
    have h1h : 0 ≤ 1 - st.h ∧ 1 - st.h ≤ 1 := by have := hinv.2.2.1; have := hinv.2.2.2.1; grind
    have hδ0 := hinv.2.2.2.2.2.2.2.1
    have hδ4 := hinv.2.2.2.2.2.2.2.2.1
    have hnum_nn : 0 ≤ (1 - st.h) * certDelta st := Rat.mul_nonneg h1h.1 hδ0
    have hnum_le : (1 - st.h) * certDelta st ≤ 4 / (D : Rat) := by
      have := Rat.mul_nonneg (show 0 ≤ 1 - (1 - st.h) by grind) hδ0; grind
    have hmul : (1 - st.h) * certDelta st ≤ (8 / (D : Rat)) * st.u := by
      have := Rat.mul_nonneg (rat_div_nonneg (show 0 ≤ (8 : Rat) by grind) hDpos)
        (show 0 ≤ st.u - 1 / 2 by have := hinv.1; grind)
      grind
    have hu_ne : st.u ≠ 0 := by grind
    have hd := rat_div_nonneg (show 0 ≤ (8 / (D : Rat)) * st.u - (1 - st.h) * certDelta st by grind) hu_pos
    have heq : ((8 / (D : Rat)) * st.u - (1 - st.h) * certDelta st) / st.u =
        8 / (D : Rat) - (1 - st.h) * certDelta st / st.u := by grind
    exact ⟨rat_div_nonneg hnum_nn hu_pos, by grind⟩
  have hsum : rabs (certWerr st + (1 - st.h) * certDelta st / st.u) ≤ (3 * (N : Rat) + 8) / (D : Rat) := by
    have ht := rabs_add (certWerr st) ((1 - st.h) * certDelta st / st.u)
    rw [rabs_of_nonneg hd_u.1] at ht
    grind
  rw [rabs_mul, rabs_of_nonneg hcoef.1]
  have ha := Rat.mul_nonneg (show 0 ≤ 1 / 2 - certB * certK i' * certQ i' * st.z i' by grind)
    (rabs_nonneg (certWerr st + (1 - st.h) * certDelta st / st.u))
  have hb := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 2 by grind)
    (show 0 ≤ (3 * (N : Rat) + 8) / (D : Rat) - rabs (certWerr st + (1 - st.h) * certDelta st / st.u) by grind)
  have heq2 : (1 / 2 : Rat) * ((3 * (N : Rat) + 8) / (D : Rat)) = (3 * (N : Rat) + 8) / (2 * (D : Rat)) := by grind
  grind

/-- Off-diagonal `(i'.succ, 0)` step positive variation is `O(N / D)`. -/
private theorem Hdiff_i0_posPart_le {N : Nat} (hN : 0 < N) (j : Fin (19 * N)) (i' : Fin 16) :
    posPart (Hdiff certLam (certSched N) j i'.succ 0) ≤ (3 * (N : Rat) + 8) / (certDscale N : Rat) := by
  rw [Hdiff_certSched_eq hN]
  have h1 := certState_inv hN j.castSucc
  have h2 := certState_inv hN j.succ
  have hs := certState_step_props hN j
  have hu1_ne : (certState N j.castSucc).u ≠ 0 := by have := h1.1; grind
  have hu2_ne : (certState N j.succ).u ≠ 0 := by have := h2.1; grind
  let M : Fin (19 * N + 1) → Rat := fun k =>
    -(certB * certK i' * certQ i' * (certState N k).z i' * posPart (certDclip i' - (certState N k).h))
  have hsplit : ∀ k : Fin (19 * N + 1), Hcert N k i'.succ 0 = M k + HcertRowErr N k i' := by
    intro k
    unfold Hcert certPath certLam M HcertRowErr
    dsimp only []
    have hk := certState_inv hN k
    have hune : (certState N k).u ≠ 0 := by have := hk.1; grind
    rw [Hmat_rank2W_i0 certB certK certQ certDclip _ _ _ _ hune certK_ne_zero i']
    have hδ : certDelta (certState N k) = (certState N k).u * (1 - (certState N k).u) -
        fsum 16 (fun r => certQ r * (certState N k).z r * (certState N k).z r) := rfl
    have hw : certWerr (certState N k) = (1 - (certState N k).h) * (certState N k).u +
        fsum 16 (fun r => posPart (certDclip r - (certState N k).h) * certQ r *
          (certState N k).z r * (certState N k).z r) / (certState N k).u - (certState N k).w := rfl
    rw [← hδ, ← hw]; grind
  have hM_dec : M j.succ ≤ M j.castSucc := by
    dsimp only [M]
    by_cases hi13 : i'.val < 13
    · have hdi : certDclip i' = 0 := by unfold certDclip; simp [show ¬ (13 ≤ i'.val) by omega]
      have hp1 : posPart (certDclip i' - (certState N j.castSucc).h) = 0 := by
        rw [hdi]; have := h1.2.2.1; unfold posPart; split <;> grind
      have hp2 : posPart (certDclip i' - (certState N j.succ).h) = 0 := by
        rw [hdi]; have := h2.2.2.1; unfold posPart; split <;> grind
      rw [hp1, hp2]; grind
    · have hi_ge : 13 ≤ i'.val := by omega
      have hdi : certDclip i' = certD := by unfold certDclip; simp [hi_ge]
      by_cases hj8 : j.val < 8 * N
      · have hh1 := certState_h_ge_D hN j.castSucc (by simp only [Fin.val_castSucc]; omega)
        have hh2 := certState_h_ge_D hN j.succ (by simp only [Fin.val_succ]; omega)
        have hp1 : posPart (certDclip i' - (certState N j.castSucc).h) = 0 := by
          rw [hdi]; unfold posPart; split <;> grind
        have hp2 : posPart (certDclip i' - (certState N j.succ).h) = 0 := by
          rw [hdi]; unfold posPart; split <;> grind
        rw [hp1, hp2]; grind
      · have hz1 : (certState N j.castSucc).z i' = 1 :=
          (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp only [Fin.val_castSucc]; omega)).2.2.2 i' hi_ge
        have hz2 : (certState N j.succ).z i' = 1 :=
          (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp only [Fin.val_succ]; omega)).2.2.2 i' hi_ge
        rw [hz1, hz2]
        have hp_le : posPart (certDclip i' - (certState N j.castSucc).h) ≤
            posPart (certDclip i' - (certState N j.succ).h) := by
          have := hs.2.2.1
          unfold posPart; split <;> split <;> grind
        have hB0 : 0 ≤ certB := by have := cert_params_basic; grind
        have hki := (certKQ_bounds i').1
        have hm := Rat.mul_nonneg (Rat.mul_nonneg hB0 hki)
          (show 0 ≤ posPart (certDclip i' - (certState N j.succ).h) -
            posPart (certDclip i' - (certState N j.castSucc).h) by grind)
        grind
  have he1 : rabs (Hcert N j.castSucc i'.succ 0 - M j.castSucc) ≤
      (3 * (N : Rat) + 8) / (2 * (certDscale N : Rat)) := by
    have heq : Hcert N j.castSucc i'.succ 0 - M j.castSucc = HcertRowErr N j.castSucc i' := by
      rw [hsplit j.castSucc]; grind
    rw [heq]; exact HcertRowErr_rabs_le hN j.castSucc i'
  have he2 : rabs (Hcert N j.succ i'.succ 0 - M j.succ) ≤
      (3 * (N : Rat) + 8) / (2 * (certDscale N : Rat)) := by
    have heq : Hcert N j.succ i'.succ 0 - M j.succ = HcertRowErr N j.succ i' := by
      rw [hsplit j.succ]; grind
    rw [heq]; exact HcertRowErr_rabs_le hN j.succ i'
  have hap := posPart_approx_diff _ _ _ _ _ _ he1 he2
  have hpp0 : posPart (M j.succ - M j.castSucc) = 0 := by unfold posPart; split <;> grind
  rw [hpp0] at hap
  grind

/-- Main `(0, j'.succ)` column variation bound over all `16` streams. -/
private theorem fsum_posPart_0j_le {N : Nat} (hN : 0 < N) :
    fsum 16 (fun j' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 j'.succ))) ≤
      certBplusHi + (3632 : Rat) / (1000000000000 : Rat) := by
  let D := certDscale N
  let M : Fin 16 → Fin (19 * N + 1) → Rat := fun j' k =>
    let st := certState N k
    certB * certK j' * certQ j' * (st.h * st.z j')
  have hsplit : ∀ j' (k : Fin (19 * N + 1)), Hcert N k 0 j'.succ = M j' k + HcertRowErr N k j' := by
    intro j' k
    unfold Hcert certPath certLam M HcertRowErr
    dsimp only []
    have hk := certState_inv hN k
    have hune : (certState N k).u ≠ 0 := by have := hk.1; grind
    rw [Hmat_rank2W_0j certB certK certQ certDclip _ _ _ _ hune certK_ne_zero j']
    have hδ : certDelta (certState N k) = (certState N k).u * (1 - (certState N k).u) -
        fsum 16 (fun r => certQ r * (certState N k).z r * (certState N k).z r) := rfl
    have hw : certWerr (certState N k) = (1 - (certState N k).h) * (certState N k).u +
        fsum 16 (fun r => posPart (certDclip r - (certState N k).h) * certQ r *
          (certState N k).z r * (certState N k).z r) / (certState N k).u - (certState N k).w := rfl
    rw [← hδ, ← hw]; grind
  have hmain_j' : ∀ j' : Fin 16,
      fsum (19 * N) (fun j => posPart (M j' j.succ - M j' j.castSucc)) ≤
      certB * certK j' * (((certR j' + 1 : Nat) : Rat) / (certNscale : Rat)) +
        18 * (N : Rat) / (D : Rat) := by
    intro j'
    have h19 : 19 * N = N + 18 * N := by omega
    have hcast := fsum_cast h19 (fun j => posPart (M j' j.succ - M j' j.castSucc))
      (fun j => posPart (M j' ⟨j.val + 1, by omega⟩ - M j' ⟨j.val, by omega⟩))
      (fun i hm hn => by
        have hs : (⟨i, hm⟩ : Fin (19 * N)).succ = ⟨i + 1, by omega⟩ := by apply Fin.ext; rfl
        have hc : (⟨i, hm⟩ : Fin (19 * N)).castSucc = ⟨i, by omega⟩ := by apply Fin.ext; rfl
        rw [hs, hc])
    rw [hcast, fsum_add_split N (18 * N)]
    have hB0 : 0 ≤ certB := by have := cert_params_basic; grind
    have hkqj := certKQ_bounds j'
    have hbkq : 0 ≤ certB * certK j' * certQ j' ∧ certB * certK j' * certQ j' ≤ 1 / 2 := by
      have heq : certB * certK j' * certQ j' = certB * (certK j' * certQ j') := by grind
      rw [heq]
      have ha := Rat.mul_nonneg hB0 hkqj.1
      have hb := Rat.mul_nonneg (show 0 ≤ 1 - certB by have := cert_params_basic; grind) hkqj.1
      have hc := Rat.mul_nonneg (show 0 ≤ (1 : Rat) by grind) (show 0 ≤ 1 / 2 - certK j' * certQ j' by grind)
      exact ⟨ha, by grind⟩
    have hph0 :
        fsum N (fun r => posPart (M j' ⟨r.val + 1, by omega⟩ - M j' ⟨r.val, by omega⟩)) =
        M j' ⟨N, by omega⟩ - M j' ⟨0, by omega⟩ := by
      have hcon : fsum N (fun r => posPart (M j' ⟨r.val + 1, by omega⟩ - M j' ⟨r.val, by omega⟩)) =
          fsum N (fun r => posPart (M j' ⟨r.succ.val, by omega⟩ - M j' ⟨r.castSucc.val, by omega⟩)) := by
        apply fsum_congr; intro r; rfl
      rw [hcon]
      exact fsum_posPart_nondecreasing (fun k : Fin (N + 1) => M j' ⟨k.val, by omega⟩) (fun r => by
        dsimp only [M]
        have h1 := (certState_inv hN ⟨r.castSucc.val, by omega⟩).2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
        have h2 := (certState_inv hN ⟨r.succ.val, by omega⟩).2.2.2.2.2.2.2.2.2.2.2.1 (by dsimp; omega)
        have hs := (certState_step_props hN ⟨r.val, by omega⟩).2.2.2.2.2.2.1 j'
        have hcs : (⟨r.val, by omega⟩ : Fin (19 * N)).castSucc = ⟨r.castSucc.val, by omega⟩ := by
          apply Fin.ext; simp
        have hsc : (⟨r.val, by omega⟩ : Fin (19 * N)).succ = ⟨r.succ.val, by omega⟩ := by
          apply Fin.ext; simp
        rw [hcs, hsc] at hs
        rw [h1.1, h2.1]
        have hm := Rat.mul_nonneg hbkq.1 (show 0 ≤ (certState N ⟨r.succ.val, by omega⟩).z j' -
          (certState N ⟨r.castSucc.val, by omega⟩).z j' by grind)
        grind)
    have hM0_zero : M j' ⟨0, by omega⟩ = 0 := by
      dsimp only [M]
      have hz0 : (certState N ⟨0, by omega⟩).z j' = 0 := by
        unfold certState
        have hne : ¬ (0 = 19 * N) := by omega
        simp only [hne, ite_false, Nat.zero_div, Nat.zero_mod, segState, phase0State]
        grind
      rw [hz0]; grind
    have hMN_le : M j' ⟨N, by omega⟩ ≤ certB * certK j' * (((certR j' + 1 : Nat) : Rat) / (certNscale : Rat)) := by
      dsimp only [M]
      rw [certState_N_eq_phase0N hN]
      have hNpos : (0 : Rat) < (N : Rat) := natCast_pos_rat hN
      have hNne : (N : Rat) ≠ 0 := by grind
      have hhN : (phase0State N N).h = 1 := rfl
      have hzN : (phase0State N N).z j' = zInit D j' := by
        unfold phase0State; dsimp only []; have : (N : Rat) / (N : Rat) = 1 := by grind
        rw [this]; grind
      rw [hhN, hzN]
      have hD : 0 < D := certDscale_pos hN
      have hqi := cert_streams_basic.1 j'
      have hsi := cert_streams_basic.2.1 j'
      have hsq_z : zInit D j' * zInit D j' ≤ certS j' / certQ j' := by
        unfold zInit; exact sqrtRat_sq_le (rat_div_nonneg (by grind) hqi.1) hD
      have hsq_qz : (certQ j' * zInit D j') * (certQ j' * zInit D j') ≤ certQ j' * certS j' := by
        have hm := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ certQ j') (by grind : 0 ≤ certQ j'))
          (show 0 ≤ certS j' / certQ j' - zInit D j' * zInit D j' by grind)
        have hqne : certQ j' ≠ 0 := by grind
        have heq : certQ j' * certQ j' * (certS j' / certQ j') = certQ j' * certS j' := by grind
        grind
      have hbr := (certR_bracket j').2
      have hr0 : (0 : Rat) ≤ ((certR j' + 1 : Nat) : Rat) / (certNscale : Rat) := by
        unfold certNscale; exact rat_div_nonneg (by grind) (by grind)
      have hqz_nn : 0 ≤ certQ j' * zInit D j' :=
        Rat.mul_nonneg (by grind) (sqrtRat_nonneg _ _)
      have hqz_le : certQ j' * zInit D j' ≤ ((certR j' + 1 : Nat) : Rat) / (certNscale : Rat) :=
        rat_le_of_sq_le hqz_nn hr0 (by grind)
      have hbk0 : 0 ≤ certB * certK j' :=
        Rat.mul_nonneg hB0 (by have := (cert_streams_basic.2.2.1 j').1; grind)
      have hm := Rat.mul_nonneg hbk0 (show 0 ≤ ((certR j' + 1 : Nat) : Rat) / (certNscale : Rat) -
        certQ j' * zInit D j' by grind)
      grind
    have htail_le : fsum (18 * N) (fun r => posPart (M j' ⟨N + r.val + 1, by omega⟩ -
          M j' ⟨N + r.val, by omega⟩)) ≤ 18 * (N : Rat) / (D : Rat) := by
      have h1 : fsum (18 * N) (fun r => posPart (M j' ⟨N + r.val + 1, by omega⟩ -
            M j' ⟨N + r.val, by omega⟩)) ≤ fsum (18 * N) (fun _ => 1 / (D : Rat)) := by
        apply fsum_le; intro r
        dsimp only [M]
        have hs := (certState_step_props hN ⟨N + r.val, by omega⟩).2.2.2.2.2.2.2 (by dsimp; omega) j'
        have hcs : (⟨N + r.val, by omega⟩ : Fin (19 * N)).castSucc = ⟨N + r.val, by omega⟩ := by
          apply Fin.ext; rfl
        have hsc : (⟨N + r.val, by omega⟩ : Fin (19 * N)).succ = ⟨N + r.val + 1, by omega⟩ := by
          apply Fin.ext; rfl
        rw [hcs, hsc] at hs
        have hDpos : (0 : Rat) < (D : Rat) := natCast_pos_rat (certDscale_pos hN)
        have h1D : (0 : Rat) ≤ 1 / (D : Rat) := rat_div_nonneg (by grind) hDpos
        have ha := Rat.mul_nonneg hbkq.1 (show 0 ≤ 1 / (D : Rat) -
          ((certState N ⟨N + r.val + 1, by omega⟩).h * (certState N ⟨N + r.val + 1, by omega⟩).z j' -
           (certState N ⟨N + r.val, by omega⟩).h * (certState N ⟨N + r.val, by omega⟩).z j') by grind)
        have hb := Rat.mul_nonneg (show 0 ≤ 1 - certB * certK j' * certQ j' by grind) h1D
        have hc : certB * certK j' * certQ j' * (certState N ⟨N + r.val + 1, by omega⟩).h *
            (certState N ⟨N + r.val + 1, by omega⟩).z j' -
            certB * certK j' * certQ j' * (certState N ⟨N + r.val, by omega⟩).h *
            (certState N ⟨N + r.val, by omega⟩).z j' ≤ 1 / (D : Rat) := by grind
        unfold posPart; split <;> grind
      rw [fsum_const] at h1
      have heq : ((18 * N : Nat) : Rat) * (1 / (D : Rat)) = 18 * (N : Rat) / (D : Rat) := by
        simp only [Rat.natCast_mul]; grind
      rw [heq] at h1; exact h1
    rw [hph0, hM0_zero]; grind
  have hstep_le : ∀ j' : Fin 16,
      fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 j'.succ)) ≤
      certB * certK j' * (((certR j' + 1 : Nat) : Rat) / (certNscale : Rat)) +
        18 * (N : Rat) / (D : Rat) +
        ((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (D : Rat)) := by
    intro j'
    have h1 : fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 j'.succ)) ≤
        fsum (19 * N) (fun j => posPart (M j' j.succ - M j' j.castSucc) + (3 * (N : Rat) + 8) / (D : Rat)) := by
      apply fsum_le; intro j
      rw [Hdiff_certSched_eq hN]
      have ha := HcertRowErr_rabs_le hN j.castSucc j'
      have hb := HcertRowErr_rabs_le hN j.succ j'
      have he1 : rabs (Hcert N j.castSucc 0 j'.succ - M j' j.castSucc) ≤
          (3 * (N : Rat) + 8) / (2 * (D : Rat)) := by
        have heq : Hcert N j.castSucc 0 j'.succ - M j' j.castSucc = HcertRowErr N j.castSucc j' := by
          rw [hsplit j' j.castSucc]; grind
        rw [heq]; exact ha
      have he2 : rabs (Hcert N j.succ 0 j'.succ - M j' j.succ) ≤
          (3 * (N : Rat) + 8) / (2 * (D : Rat)) := by
        have heq : Hcert N j.succ 0 j'.succ - M j' j.succ = HcertRowErr N j.succ j' := by
          rw [hsplit j' j.succ]; grind
        rw [heq]; exact hb
      have hap := posPart_approx_diff _ _ _ _ _ _ he1 he2
      have hDne : (D : Rat) ≠ 0 := by have := natCast_pos_rat (certDscale_pos hN); grind
      grind
    rw [fsum_add, fsum_const] at h1
    have := hmain_j' j'
    grind
  have hsum_all := fsum_le 16 _ _ hstep_le
  rw [fsum_add, fsum_add, fsum_const, fsum_const] at hsum_all
  have hBsum : fsum 16 (fun j' => certB * certK j' * (((certR j' + 1 : Nat) : Rat) / (certNscale : Rat))) =
      certBplusHi := by
    unfold certBplusHi
    have hcon : fsum 16 (fun j' => certB * certK j' * (((certR j' + 1 : Nat) : Rat) / (certNscale : Rat))) =
        fsum 16 (fun j' => (certB * (certK j' * ((certR j' + 1 : Nat) : Rat))) * (1 / (certNscale : Rat))) := by
      apply fsum_congr; intro j'; grind
    rw [hcon, fsum_mul_right, fsum_mul_left]
    grind
  rw [hBsum] at hsum_all
  have herr_tot : (16 : Rat) * (18 * (N : Rat) / (D : Rat)) +
      (16 : Rat) * (((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (D : Rat))) ≤
      (3632 : Rat) / (1000000000000 : Rat) := by
    have heq : (16 : Rat) * (18 * (N : Rat) / (D : Rat)) +
        (16 : Rat) * (((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (D : Rat))) =
        (912 * (N : Rat) * (N : Rat) + 2720 * (N : Rat)) / (certDscale N : Rat) := by
      simp only [Rat.natCast_mul]; grind
    rw [heq]
    have hm := mul_N_div_D_le hN (a := 912) (b := 2720) (by grind) (by grind)
    grind
  grind

/-- Main theorem B: Off-diagonal positive variation `Bpos certLam (certSched N) ≤ certBplusHi + 10⁻⁶`. -/
theorem Bpos_certSched_le {N : Nat} (hN : 0 < N) :
    Bpos certLam (certSched N) ≤ certBplusHi + (1 : Rat) / 1000000 := by
  unfold Bpos
  have hdecomp :
      fsum (19 * N) (fun j => fsum 17 (fun b => fsum 17 (fun c =>
        if b = c then 0 else posPart (Hdiff certLam (certSched N) j b c)))) =
      fsum 16 (fun j' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j 0 j'.succ))) +
      fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ 0))) +
      fsum 16 (fun i' => fsum 16 (fun j' => fsum (19 * N) (fun j =>
        if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) := by
    have hinner : ∀ j : Fin (19 * N),
        fsum 17 (fun b => fsum 17 (fun c =>
          if b = c then 0 else posPart (Hdiff certLam (certSched N) j b c))) =
        fsum 16 (fun j' => posPart (Hdiff certLam (certSched N) j 0 j'.succ)) +
        (fsum 16 (fun i' => posPart (Hdiff certLam (certSched N) j i'.succ 0)) +
         fsum 16 (fun i' => fsum 16 (fun j' =>
           if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) := by
      intro j
      rw [fsum_succ_zero]
      have hb0 : fsum 17 (fun c => if (0 : Fin 17) = c then 0 else
            posPart (Hdiff certLam (certSched N) j 0 c)) =
          fsum 16 (fun j' => posPart (Hdiff certLam (certSched N) j 0 j'.succ)) := by
        rw [fsum_succ_zero]; simp only [ite_true]
        have hcon : fsum 16 (fun j' : Fin 16 => if (0 : Fin 17) = j'.succ then 0 else
              posPart (Hdiff certLam (certSched N) j 0 j'.succ)) =
            fsum 16 (fun j' : Fin 16 => posPart (Hdiff certLam (certSched N) j 0 j'.succ)) := by
          apply fsum_congr; intro j'
          have hne : (0 : Fin 17) ≠ j'.succ := by
            intro heq; have := congrArg Fin.val heq; simp at this
          simp [hne]
        rw [hcon]; grind
      have hbi : fsum 16 (fun i' : Fin 16 => fsum 17 (fun c =>
            if i'.succ = c then 0 else posPart (Hdiff certLam (certSched N) j i'.succ c))) =
          fsum 16 (fun i' => posPart (Hdiff certLam (certSched N) j i'.succ 0)) +
          fsum 16 (fun i' => fsum 16 (fun j' =>
            if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ))) := by
        have hcon : fsum 16 (fun i' : Fin 16 => fsum 17 (fun c =>
              if i'.succ = c then 0 else posPart (Hdiff certLam (certSched N) j i'.succ c))) =
            fsum 16 (fun i' : Fin 16 => posPart (Hdiff certLam (certSched N) j i'.succ 0) +
              fsum 16 (fun j' =>
                if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ))) := by
          apply fsum_congr; intro i'
          rw [fsum_succ_zero]
          have hne : i'.succ ≠ 0 := by
            intro heq; have := congrArg Fin.val heq; simp at this
          simp only [hne, ite_false]
          congr 1; apply fsum_congr; intro j'
          by_cases hij : i' = j'
          · subst hij; simp
          · have hne2 : i'.succ ≠ j'.succ := by
              intro heq; apply hij; exact Fin.ext (by simpa using congrArg Fin.val heq)
            simp [hij, hne2]
        rw [hcon, fsum_add]
      rw [hb0, hbi]
    rw [fsum_congr (19 * N) _ _ hinner, fsum_add, fsum_add, fsum_swap]
    have hsw2 : fsum (19 * N) (fun j => fsum 16 (fun i' => posPart (Hdiff certLam (certSched N) j i'.succ 0))) =
        fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ 0))) := by
      rw [fsum_swap]
    have hsw3 : fsum (19 * N) (fun j => fsum 16 (fun i' => fsum 16 (fun j' =>
          if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) =
        fsum 16 (fun i' => fsum 16 (fun j' => fsum (19 * N) (fun j =>
          if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) := by
      rw [fsum_swap]
      apply fsum_congr; intro i'; rw [fsum_swap]
    rw [hsw2, hsw3]; grind
  rw [hdecomp]
  have h0j := fsum_posPart_0j_le hN
  have hi0 : fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ 0))) ≤
      (3344 : Rat) / (1000000000000 : Rat) := by
    have h1 : fsum 16 (fun i' => fsum (19 * N) (fun j => posPart (Hdiff certLam (certSched N) j i'.succ 0))) ≤
        fsum 16 (fun _ => ((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (certDscale N : Rat))) := by
      apply fsum_le; intro i'
      have h2 := fsum_le (19 * N) _ (fun _ => (3 * (N : Rat) + 8) / (certDscale N : Rat))
        (fun j => Hdiff_i0_posPart_le hN j i')
      rw [fsum_const] at h2; exact h2
    rw [fsum_const] at h1
    have h2 : (16 : Rat) * (((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (certDscale N : Rat))) ≤
        (3344 : Rat) / (1000000000000 : Rat) := by
      have heq : (16 : Rat) * (((19 * N : Nat) : Rat) * ((3 * (N : Rat) + 8) / (certDscale N : Rat))) =
          (912 * (N : Rat) * (N : Rat) + 2432 * (N : Rat)) / (certDscale N : Rat) := by
        simp only [Rat.natCast_mul]; grind
      rw [heq]
      have hm := mul_N_div_D_le hN (a := 912) (b := 2432) (by grind) (by grind)
      grind
    grind
  have hij : fsum 16 (fun i' => fsum 16 (fun j' => fsum (19 * N) (fun j =>
        if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) ≤
      (19456 : Rat) / (1000000000000 : Rat) := by
    have h1 : fsum 16 (fun i' => fsum 16 (fun j' => fsum (19 * N) (fun j =>
          if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)))) ≤
        fsum 16 (fun _ => fsum 16 (fun _ => ((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat)))) := by
      apply fsum_le; intro i'; apply fsum_le; intro j'
      have h2 : fsum (19 * N) (fun j =>
            if i' = j' then 0 else posPart (Hdiff certLam (certSched N) j i'.succ j'.succ)) ≤
          fsum (19 * N) (fun _ => 4 / (certDscale N : Rat)) := by
        apply fsum_le; intro j
        split
        · exact rat_div_nonneg (by grind) (natCast_pos_rat (certDscale_pos hN))
        · exact Hdiff_ij_posPart_le hN j i' j'
      rw [fsum_const] at h2; exact h2
    rw [fsum_const, fsum_const] at h1
    have h2 : (16 : Rat) * ((16 : Rat) * (((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat)))) ≤
        (19456 : Rat) / (1000000000000 : Rat) := by
      have heq : (16 : Rat) * ((16 : Rat) * (((19 * N : Nat) : Rat) * (4 / (certDscale N : Rat)))) =
          (0 * (N : Rat) * (N : Rat) + 19456 * (N : Rat)) / (certDscale N : Rat) := by
        simp only [Rat.natCast_mul]; grind
      rw [heq]
      have hm := mul_N_div_D_le hN (a := 0) (b := 19456) (by grind) (by grind)
      grind
    grind
  grind

/-! ### Chunk 4: Unconditional Main `< 1/6` Theorem -/

/-- Deterministic initial strategy `e_0 ∈ Δ_n` used to bootstrap the causal forecasts. -/
def certInitDist (n : Nat) (hn : 0 < n) : Fin n → Rat :=
  fun a => if a = ⟨0, hn⟩ then 1 else 0

theorem certInitDist_isDist (n : Nat) (hn : 0 < n) : isDist n (certInitDist n hn) := by
  constructor
  · intro a; unfold certInitDist; split <;> grind
  · exact fsum_single n ⟨0, hn⟩ 1

/-- Explicit polynomial-time schedule refinement parameter `N(n) = 10^{14} (1 + ⌈log₂ n⌉)`. -/
def certScheduleN (n : Nat) : Nat :=
  100000000000000 * (1 + dlog2Nat n)

theorem certScheduleN_pos (n : Nat) : 0 < certScheduleN n := by
  unfold certScheduleN
  omega

/-- Explicit deterministic causal multiscale `< 1/6` solver for arbitrary symmetric games
    `G : SymGame n` (`n > 0`) using the 17-stream rank-two rational certificate schedule. -/
def solveMultiscaleSixth {n : Nat} (G : SymGame n) (hn : 0 < n) : Fin n → Rat :=
  runMultiscale G hn (by decide : 0 < 17) (certSched (certScheduleN n)) (certInitDist n hn)

theorem err_certScheduleN_le (n : Nat) :
    ((7000 : Rat) / (certScheduleN n : Rat)) * (17 : Rat) * (562 + 320 * (dlog2Nat n : Rat)) ≤
    (1 : Rat) / 1000000 := by
  have hNpos : (0 : Rat) < (certScheduleN n : Rat) := natCast_pos_rat (certScheduleN_pos n)
  have hd0 : (0 : Rat) ≤ (dlog2Nat n : Rat) := natCast_le_rat (Nat.zero_le _)
  have hLne : (1 : Rat) + (dlog2Nat n : Rat) ≠ 0 := by grind
  have hNcast : (certScheduleN n : Rat) = (100000000000000 : Rat) * (1 + (dlog2Nat n : Rat)) := by
    unfold certScheduleN
    simp only [Rat.natCast_mul, Rat.natCast_add]
    grind
  have hMBpos : (0 : Rat) ≤ (7000 : Rat) / (certScheduleN n : Rat) :=
    rat_div_nonneg (by grind) hNpos
  have hlin : 562 + 320 * (dlog2Nat n : Rat) ≤ 562 * (1 + (dlog2Nat n : Rat)) := by grind
  have h1 : ((7000 : Rat) / (certScheduleN n : Rat)) * (17 : Rat) * (562 + 320 * (dlog2Nat n : Rat)) ≤
      ((7000 : Rat) / (certScheduleN n : Rat)) * (17 : Rat) * (562 * (1 + (dlog2Nat n : Rat))) := by
    have hm := Rat.mul_nonneg hMBpos
      (show 0 ≤ (17 : Rat) * (562 * (1 + (dlog2Nat n : Rat)) - (562 + 320 * (dlog2Nat n : Rat))) by grind)
    grind
  have h2 : ((7000 : Rat) / (certScheduleN n : Rat)) * (17 : Rat) * (562 * (1 + (dlog2Nat n : Rat))) =
      (66878000 : Rat) / 100000000000000 := by
    rw [hNcast]
    grind
  grind

private theorem transfer_ratio_mono (A Ahi B Bhi : Rat)
    (hA0 : 0 ≤ A) (hAA : A ≤ Ahi) (hBB : B ≤ Bhi) (hBhi1 : Bhi ≤ 1) :
    (A + B) / (1 + A) ≤ (Ahi + Bhi) / (1 + Ahi) := by
  have h1A_pos : 0 < 1 + A := by grind
  have h1Ap_pos : 0 < 1 + Ahi := by grind
  have h1A_ne : 1 + A ≠ 0 := by grind
  have h1Ap_ne : 1 + Ahi ≠ 0 := by grind
  have hnum : 0 ≤ (Ahi + Bhi) * (1 + A) - (A + B) * (1 + Ahi) := by
    have h1 := Rat.mul_nonneg (show 0 ≤ Ahi - A by grind) (show 0 ≤ 1 - Bhi by grind)
    have h2 := Rat.mul_nonneg (show 0 ≤ Bhi - B by grind) (show 0 ≤ 1 + Ahi by grind)
    grind
  have hden_pos : 0 < (1 + A) * (1 + Ahi) := Rat.mul_pos h1A_pos h1Ap_pos
  have hd := rat_div_nonneg hnum hden_pos
  have heq : ((Ahi + Bhi) * (1 + A) - (A + B) * (1 + Ahi)) / ((1 + A) * (1 + Ahi)) =
      (Ahi + Bhi) / (1 + Ahi) - (A + B) / (1 + A) := by grind
  grind

/-- **Main unconditional `< 1/6` theorem**: for EVERY finite two-player symmetric game
    `G : SymGame n` (`n > 0`) with payoffs in `[0, 1]`, the explicit deterministic
    strategy `solveMultiscaleSixth G hn` is a valid probability distribution on `Fin n`
    with symmetric unilateral regret strictly below `16656 / 100000 = 0.16656 < 1 / 6`. -/
theorem multiscale_one_sixth_theorem {n : Nat} (G : SymGame n) (hn : 0 < n) :
    let x := solveMultiscaleSixth G hn
    isDist n x ∧
    regret G hn x < (16656 : Rat) / 100000 ∧
    regret G hn x < (1 : Rat) / 6 := by
  dsimp only []
  unfold solveMultiscaleSixth
  let N := certScheduleN n
  have hN : 0 < N := certScheduleN_pos n
  let MB : Rat := (7000 : Rat) / (N : Rat)
  have hMB0 : 0 ≤ MB := rat_div_nonneg (by grind) (natCast_pos_rat hN)
  have htr := discrete_transfer_theorem G hn (by decide : 0 < 17)
    certLam certLam_isDist (certSched N)
    (certSched_nonneg hN) (certSched_row_stochastic N hN)
    MB hMB0 (certSched_entry_bound hN)
    (certInitDist n hn) (certInitDist_isDist n hn)
  dsimp only [] at htr
  have h16656 : regret G hn (runMultiscale G hn (by decide : 0 < 17) (certSched N) (certInitDist n hn)) <
      (16656 : Rat) / 100000 := by
    have hA0 : 0 ≤ Apos certLam (certSched N) := Apos_nonneg certLam (certSched N)
    have hAhi : Apos certLam (certSched N) ≤ certAplus + (1 : Rat) / 1000000 :=
      Apos_certSched_le hN
    have hBhi : Bpos certLam (certSched N) ≤ certBplusHi + (1 : Rat) / 1000000 :=
      Bpos_certSched_le hN
    have herr : MB * (17 : Rat) * (562 + 320 * (dlog2Nat n : Rat)) ≤ (1 : Rat) / 1000000 :=
      err_certScheduleN_le n
    have hnum := cert_score_numeric
    have hBhi1 : certBplusHi + (2 : Rat) / 1000000 ≤ 1 := by
      have := hnum.2.2.2.1; grind
    have hmono := transfer_ratio_mono
      (Apos certLam (certSched N)) (certAplus + (1 : Rat) / 1000000)
      (Bpos certLam (certSched N) + MB * (17 : Rat) * (562 + 320 * (dlog2Nat n : Rat)))
      (certBplusHi + (2 : Rat) / 1000000)
      hA0 hAhi (by grind) hBhi1
    have hgap := hnum.2.2.2.2.2.2.1
    grind
  have hsixth : regret G hn (runMultiscale G hn (by decide : 0 < 17) (certSched N) (certInitDist n hn)) <
      (1 : Rat) / 6 := by
    have := cert_score_numeric.2.2.2.2.2.2.2
    grind
  exact ⟨htr.1, h16656, hsixth⟩

end MultiscaleEquilibrium
