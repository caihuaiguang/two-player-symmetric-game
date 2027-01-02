/-
SymmetricNash/ClosedFormCert.lean — Theorem 3.3 (Closed-Form < 1/5 Bound).

Kernel-verified proof of the closed-form three-piece survival profile certificate
(`γ = 20/17`, `t₁ = 7/8`) over ANY `OrderedField R` (e.g., `ℝ`) containing positive 17th roots
  `r₂¹⁷ = 2`, `r₇¹⁷ = 7`, `r_u¹⁷ = (20/17) / (β + 20/17)`.

Why `OrderedField R` instead of quantifying over `Rat`?
Because `2^(1/17) ∉ ℚ`; quantifying over `(r2 : Rat) (h : r2^17 = 2)` would be vacuously true.
Working over an axiom-free `OrderedField R` typeclass makes the theorem genuinely non-vacuous
for `R = ℝ` while requiring zero external dependencies (zero Mathlib, zero custom axioms,
zero `sorry`, zero `native_decide`).

All 17th-power root brackets and rational interval inclusions are checked directly by Lean's
kernel via `decide` on exact `Int`/`Nat` arithmetic.
-/
import Std.Tactic

namespace SymmetricNash

/-- Axiom-free typeclass for an ordered field (satisfied by `ℝ` and `ℚ`). -/
class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_ge : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)

section OrderedFieldTheory

variable {R : Type} [F : OrderedField R]

local notation "fzero" => OrderedField.zero
local notation "fone" => OrderedField.one
local notation "fneg" => OrderedField.neg
local notation "finv" => OrderedField.inv
local infixl:65 " ⊞ " => OrderedField.add
local notation:65 a:65 " ⊟ " b:66 => OrderedField.add a (OrderedField.neg b)
local infixl:70 " ⊠ " => OrderedField.mul
local notation:70 a:70 " ⊘ " b:71 => OrderedField.mul a (OrderedField.inv b)
local infix:50 " ≼ " => OrderedField.le
local infix:50 " ≺ " => OrderedField.lt

def fpow (x : R) : Nat → R
  | 0 => fone
  | n + 1 => fpow x n ⊠ x

def fofNat : Nat → R
  | 0 => fzero
  | n + 1 => fofNat n ⊞ fone

def fofInt : Int → R
  | Int.ofNat n => fofNat n
  | Int.negSucc n => fneg (fofNat (n + 1))

private theorem fadd_zero (a : R) : a ⊞ fzero = a := by
  rw [OrderedField.add_comm]; exact OrderedField.zero_add a

private theorem fneg_add_cancel (a : R) : fneg a ⊞ a = fzero := by
  rw [OrderedField.add_comm]; exact OrderedField.add_neg_cancel a

private theorem fmul_one (a : R) : a ⊠ fone = a := by
  rw [OrderedField.mul_comm]; exact OrderedField.one_mul a

private theorem fright_distrib (a b c : R) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  change OrderedField.mul (OrderedField.add a b) c = _
  rw [OrderedField.mul_comm, OrderedField.left_distrib]
  simp only [OrderedField.mul_comm]

private theorem fmul_zero (a : R) : a ⊠ fzero = fzero := by
  have h1 : a ⊠ fzero = (a ⊠ fzero) ⊞ (a ⊠ fzero) := by
    calc a ⊠ fzero = a ⊠ (fzero ⊞ fzero) := by rw [OrderedField.zero_add]
      _ = (a ⊠ fzero) ⊞ (a ⊠ fzero) := OrderedField.left_distrib _ _ _
  have h2 : (a ⊠ fzero) ⊞ fneg (a ⊠ fzero) =
            ((a ⊠ fzero) ⊞ (a ⊠ fzero)) ⊞ fneg (a ⊠ fzero) :=
    congrArg (fun z => z ⊞ fneg (a ⊠ fzero)) h1
  rw [OrderedField.add_neg_cancel, OrderedField.add_assoc, OrderedField.add_neg_cancel, fadd_zero] at h2
  exact h2.symm

private theorem fzero_mul (a : R) : fzero ⊠ a = fzero := by
  rw [OrderedField.mul_comm]; exact fmul_zero a

private theorem fneg_unique {a b : R} (h : a ⊞ b = fzero) : b = fneg a := by
  calc b = fzero ⊞ b := (OrderedField.zero_add b).symm
    _ = (fneg a ⊞ a) ⊞ b := by rw [fneg_add_cancel]
    _ = fneg a ⊞ (a ⊞ b) := OrderedField.add_assoc _ _ _
    _ = fneg a ⊞ fzero := by rw [h]
    _ = fneg a := fadd_zero _

private theorem fneg_zero : fneg (fzero : R) = fzero :=
  (fneg_unique (fadd_zero fzero)).symm

private theorem fneg_neg (a : R) : fneg (fneg a) = a :=
  (fneg_unique (fneg_add_cancel a)).symm

private theorem fneg_add (a b : R) : fneg (a ⊞ b) = fneg a ⊞ fneg b := by
  symm; apply fneg_unique
  calc (a ⊞ b) ⊞ (fneg a ⊞ fneg b)
      = (a ⊞ fneg a) ⊞ (b ⊞ fneg b) := by
        rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (fneg a),
            OrderedField.add_comm b (fneg a), OrderedField.add_assoc (fneg a) b,
            ← OrderedField.add_assoc a]
    _ = fzero ⊞ fzero := by rw [OrderedField.add_neg_cancel, OrderedField.add_neg_cancel]
    _ = fzero := OrderedField.zero_add _

private theorem fmul_neg (a b : R) : a ⊠ fneg b = fneg (a ⊠ b) := by
  apply fneg_unique
  rw [← OrderedField.left_distrib, OrderedField.add_neg_cancel, fmul_zero]

private theorem fneg_mul (a b : R) : fneg a ⊠ b = fneg (a ⊠ b) := by
  rw [OrderedField.mul_comm]; change b ⊠ fneg a = _
  rw [fmul_neg, OrderedField.mul_comm]

private theorem fadd_le_add_right {a b : R} (h : a ≼ b) (c : R) : (a ⊞ c) ≼ (b ⊞ c) := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left h c

private theorem fadd_le_add {a b c d : R} (h1 : a ≼ b) (h2 : c ≼ d) : (a ⊞ c) ≼ (b ⊞ d) :=
  OrderedField.le_trans (fadd_le_add_right h1 c) (OrderedField.add_le_add_left h2 b)

private theorem fneg_le_neg {a b : R} (h : a ≼ b) : fneg b ≼ fneg a := by
  have h1 := OrderedField.add_le_add_left h (fneg a ⊞ fneg b)
  have hl : (fneg a ⊞ fneg b) ⊞ a = fneg b := by
    rw [OrderedField.add_comm (fneg a), OrderedField.add_assoc, fneg_add_cancel, fadd_zero]
  have hr : (fneg a ⊞ fneg b) ⊞ b = fneg a := by
    rw [OrderedField.add_assoc, fneg_add_cancel, fadd_zero]
  change OrderedField.le ((fneg a ⊞ fneg b) ⊞ a) ((fneg a ⊞ fneg b) ⊞ b) at h1
  rw [hl, hr] at h1
  exact h1

private theorem fsub_nonneg_of_le {a b : R} (h : a ≼ b) : fzero ≼ (b ⊟ a) := by
  have h1 := fadd_le_add_right h (fneg a)
  change OrderedField.le (a ⊞ fneg a) (b ⊟ a) at h1
  rw [OrderedField.add_neg_cancel] at h1
  exact h1

private theorem fle_of_sub_nonneg {a b : R} (h : fzero ≼ (b ⊟ a)) : a ≼ b := by
  have h1 := fadd_le_add_right h a
  change OrderedField.le (fzero ⊞ a) ((b ⊞ fneg a) ⊞ a) at h1
  rw [OrderedField.zero_add, OrderedField.add_assoc, fneg_add_cancel, fadd_zero] at h1
  exact h1

private theorem flt_irrefl (a : R) : ¬ (a ≺ a) := by
  intro h; exact ((OrderedField.lt_iff_le_not_ge a a).mp h).2 (OrderedField.le_refl a)

private theorem fle_of_lt {a b : R} (h : a ≺ b) : a ≼ b :=
  ((OrderedField.lt_iff_le_not_ge a b).mp h).1

private theorem fne_of_lt {a b : R} (h : a ≺ b) : a ≠ b := by
  intro heq; subst heq; exact flt_irrefl a h

private theorem flt_trans {a b c : R} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨OrderedField.le_trans (fle_of_lt h1) (fle_of_lt h2), ?_⟩
  intro hca
  exact ((OrderedField.lt_iff_le_not_ge a b).mp h1).2 (OrderedField.le_trans (fle_of_lt h2) hca)

private theorem flt_of_le_of_lt {a b c : R} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨OrderedField.le_trans h1 (fle_of_lt h2), ?_⟩
  intro hca
  exact ((OrderedField.lt_iff_le_not_ge b c).mp h2).2 (OrderedField.le_trans hca h1)

private theorem flt_of_lt_of_le {a b c : R} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨OrderedField.le_trans (fle_of_lt h1) h2, ?_⟩
  intro hca
  exact ((OrderedField.lt_iff_le_not_ge a b).mp h1).2 (OrderedField.le_trans h2 hca)

private theorem fadd_lt_add_left {a b : R} (h : a ≺ b) (c : R) : (c ⊞ a) ≺ (c ⊞ b) := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨OrderedField.add_le_add_left (fle_of_lt h) c, ?_⟩
  intro hge
  have hba := OrderedField.add_le_add_left hge (fneg c)
  have hl : fneg c ⊞ (c ⊞ b) = b := by
    rw [← OrderedField.add_assoc, fneg_add_cancel, OrderedField.zero_add]
  have hr : fneg c ⊞ (c ⊞ a) = a := by
    rw [← OrderedField.add_assoc, fneg_add_cancel, OrderedField.zero_add]
  change OrderedField.le (fneg c ⊞ (c ⊞ b)) (fneg c ⊞ (c ⊞ a)) at hba
  rw [hl, hr] at hba
  exact ((OrderedField.lt_iff_le_not_ge a b).mp h).2 hba

private theorem fmul_le_mul_of_nonneg_left {a b c : R} (hc : fzero ≼ c) (hab : a ≼ b) :
    (c ⊠ a) ≼ (c ⊠ b) := by
  apply fle_of_sub_nonneg
  have h1 : (c ⊠ b) ⊟ (c ⊠ a) = c ⊠ (b ⊟ a) := by
    rw [OrderedField.left_distrib, fmul_neg]
  rw [h1]
  exact OrderedField.mul_nonneg hc (fsub_nonneg_of_le hab)

private theorem fmul_le_mul_of_nonneg_right {a b c : R} (hc : fzero ≼ c) (hab : a ≼ b) :
    (a ⊠ c) ≼ (b ⊠ c) := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact fmul_le_mul_of_nonneg_left hc hab

private theorem fmul_pos {a b : R} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ (a ⊠ b) := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨OrderedField.mul_nonneg (fle_of_lt ha) (fle_of_lt hb), ?_⟩
  intro hle
  have hzero : a ⊠ b = fzero :=
    OrderedField.le_antisymm hle (OrderedField.mul_nonneg (fle_of_lt ha) (fle_of_lt hb))
  have ha_ne : a ≠ fzero := (fne_of_lt ha).symm
  have hb_ne : b ≠ fzero := (fne_of_lt hb).symm
  have h1 : fone = (fzero : R) := by
    calc fone = (a ⊠ finv a) ⊠ (b ⊠ finv b) := by
          rw [OrderedField.mul_inv_cancel a ha_ne, OrderedField.mul_inv_cancel b hb_ne, fmul_one]
      _ = (a ⊠ b) ⊠ (finv a ⊠ finv b) := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv a) b,
              OrderedField.mul_comm (finv a) b, OrderedField.mul_assoc b (finv a),
              ← OrderedField.mul_assoc a]
      _ = fzero ⊠ (finv a ⊠ finv b) := by rw [hzero]
      _ = fzero := fzero_mul _
  exact (fne_of_lt OrderedField.zero_lt_one) h1.symm

private theorem finv_pos {a : R} (ha : fzero ≺ a) : fzero ≺ finv a := by
  rcases OrderedField.le_total fzero (finv a) with hge | hle
  · rw [OrderedField.lt_iff_le_not_ge]
    refine ⟨hge, ?_⟩
    intro hle0
    have h0 : finv a = fzero := OrderedField.le_antisymm hle0 hge
    have h1 : (fone : R) = fzero := by
      rw [← OrderedField.mul_inv_cancel a (fne_of_lt ha).symm, h0, fmul_zero]
    exact (fne_of_lt OrderedField.zero_lt_one) h1.symm
  · exfalso
    have hneg : fzero ≼ fneg (finv a) := by
      have := fneg_le_neg hle; rw [fneg_zero] at this; exact this
    have hprod := OrderedField.mul_nonneg (fle_of_lt ha) hneg
    rw [fmul_neg, OrderedField.mul_inv_cancel a (fne_of_lt ha).symm] at hprod
    have h1 := fneg_le_neg hprod
    rw [fneg_zero, fneg_neg] at h1
    exact ((OrderedField.lt_iff_le_not_ge fzero fone).mp OrderedField.zero_lt_one).2 h1

private theorem finv_le_inv {a b : R} (ha : fzero ≺ a) (hab : a ≼ b) : finv b ≼ finv a := by
  have hb : fzero ≺ b := flt_of_lt_of_le ha hab
  have h1 := fmul_le_mul_of_nonneg_left (fle_of_lt (finv_pos ha)) hab
  have h2 := fmul_le_mul_of_nonneg_right (fle_of_lt (finv_pos hb)) h1
  have hl : (finv a ⊠ a) ⊠ finv b = finv b := by
    rw [OrderedField.mul_comm (finv a) a]
    change (a ⊠ finv a) ⊠ finv b = finv b
    rw [OrderedField.mul_inv_cancel a (fne_of_lt ha).symm, OrderedField.one_mul]
  have hr : (finv a ⊠ b) ⊠ finv b = finv a := by
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b (fne_of_lt hb).symm, fmul_one]
  rw [hl, hr] at h2
  exact h2

private theorem fpow_nonneg {x : R} (hx : fzero ≼ x) (k : Nat) : fzero ≼ fpow x k := by
  induction k with
  | zero => exact fle_of_lt OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_nonneg ih hx

private theorem fpow_pos {x : R} (hx : fzero ≺ x) (k : Nat) : fzero ≺ fpow x k := by
  induction k with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => exact fmul_pos ih hx

private theorem fpow_mono {x y : R} (hx : fzero ≼ x) (hxy : x ≼ y) (k : Nat) :
    fpow x k ≼ fpow y k := by
  induction k with
  | zero => exact OrderedField.le_refl _
  | succ k ih =>
    have hy : fzero ≼ y := OrderedField.le_trans hx hxy
    exact OrderedField.le_trans
      (fmul_le_mul_of_nonneg_right hx ih)
      (fmul_le_mul_of_nonneg_left (fpow_nonneg hy k) hxy)

private theorem fpow_strict_mono {x y : R} (hx : fzero ≼ x) (hxy : x ≺ y) (k : Nat) :
    fpow x (k + 1) ≺ fpow y (k + 1) := by
  induction k with
  | zero =>
    simp only [fpow, OrderedField.one_mul]; exact hxy
  | succ k ih =>
    have hy : fzero ≺ y := flt_of_le_of_lt hx hxy
    have hdiff : fzero ≺ (fpow y (k + 2) ⊟ fpow x (k + 2)) := by
      have hid : fpow y (k + 2) ⊟ fpow x (k + 2) =
          (fpow y (k + 1) ⊠ (y ⊟ x)) ⊞ ((fpow y (k + 1) ⊟ fpow x (k + 1)) ⊠ x) := by
        change fpow y (k + 1) ⊠ y ⊞ fneg (fpow x (k + 1) ⊠ x) =
            (fpow y (k + 1) ⊠ (y ⊞ fneg x)) ⊞ ((fpow y (k + 1) ⊞ fneg (fpow x (k + 1))) ⊠ x)
        rw [OrderedField.left_distrib, fright_distrib, fmul_neg, fneg_mul]
        rw [OrderedField.add_assoc, ← OrderedField.add_assoc (fneg (fpow y (k + 1) ⊠ x)),
            fneg_add_cancel, OrderedField.zero_add]
      rw [hid]
      have ht1 : fzero ≺ (fpow y (k + 1) ⊠ (y ⊟ x)) := by
        apply fmul_pos (fpow_pos hy (k + 1))
        have h := fadd_lt_add_left hxy (fneg x)
        have h0 : fneg x ⊞ x = fzero := fneg_add_cancel x
        have h1 : fneg x ⊞ y = y ⊟ x := OrderedField.add_comm _ _
        rw [h0, h1] at h; exact h
      have ht2 : fzero ≼ ((fpow y (k + 1) ⊟ fpow x (k + 1)) ⊠ x) :=
        OrderedField.mul_nonneg (fsub_nonneg_of_le (fle_of_lt ih)) hx
      have hsum := fadd_lt_add_left ht1 ((fpow y (k + 1) ⊟ fpow x (k + 1)) ⊠ x)
      rw [fadd_zero] at hsum
      have hsum' := flt_of_le_of_lt ht2 hsum
      rw [OrderedField.add_comm] at hsum'
      exact hsum'
    have hres := fadd_lt_add_left hdiff (fpow x (k + 2))
    rw [fadd_zero] at hres
    have hr : fpow x (k + 2) ⊞ (fpow y (k + 2) ⊟ fpow x (k + 2)) = fpow y (k + 2) := by
      rw [OrderedField.add_comm (fpow y (k + 2)),
        ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]
    rw [hr] at hres
    exact hres

private theorem fle_of_fpow_le {x y : R} (_hx : fzero ≼ x) (hy : fzero ≼ y) (k : Nat)
    (h : fpow x (k + 1) ≼ fpow y (k + 1)) : x ≼ y := by
  rcases OrderedField.le_total x y with hxy | hyx
  · exact hxy
  · by_cases heq : x = y
    · rw [heq]; exact OrderedField.le_refl _
    · exfalso
      have hlt : y ≺ x := by
        rw [OrderedField.lt_iff_le_not_ge]
        exact ⟨hyx, fun hxy => heq (OrderedField.le_antisymm hxy hyx)⟩
      have hplt := fpow_strict_mono hy hlt k
      exact ((OrderedField.lt_iff_le_not_ge _ _).mp hplt).2 h

-- Homomorphism lemmas for fofNat and fofInt
private theorem fofNat_add (m n : Nat) : fofNat (m + n) = (fofNat m ⊞ fofNat n : R) := by
  induction n with
  | zero => simp only [Nat.add_zero, fofNat]; rw [fadd_zero]
  | succ n ih =>
    rw [← Nat.add_assoc]; simp only [fofNat, ih, OrderedField.add_assoc]

private theorem fofNat_mul (m n : Nat) : fofNat (m * n) = (fofNat m ⊠ fofNat n : R) := by
  induction n with
  | zero => simp only [Nat.mul_zero, fofNat]; rw [fmul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, fofNat_add, ih]
    simp only [fofNat]
    rw [OrderedField.left_distrib, fmul_one]

private theorem fofNat_pow (m k : Nat) : fofNat (m ^ k) = fpow (fofNat m : R) k := by
  induction k with
  | zero => simp only [Nat.pow_zero, fofNat, fpow, OrderedField.zero_add]
  | succ k ih => rw [Nat.pow_succ, fofNat_mul, ih]; rfl

private theorem fofNat_pos {n : Nat} (hn : 0 < n) : (fzero : R) ≺ fofNat n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [fofNat, OrderedField.zero_add]; exact OrderedField.zero_lt_one
    | succ m =>
      have hprev := ih (Nat.succ_pos m)
      have h1 := fadd_lt_add_left (OrderedField.zero_lt_one (R := R)) (fofNat (m + 1))
      rw [fadd_zero] at h1
      exact flt_trans hprev h1

private theorem fofNat_nonneg (n : Nat) : (fzero : R) ≼ fofNat n := by
  cases n with
  | zero => exact OrderedField.le_refl _
  | succ n => exact fle_of_lt (fofNat_pos (Nat.succ_pos n))

private theorem fofInt_neg (a : Int) : fofInt (-a) = fneg (fofInt a : R) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => change fofNat 0 = fneg (fofNat 0); exact fneg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change fofNat (n + 1) = fneg (fneg (fofNat (n + 1)))
    exact (fneg_neg _).symm

private theorem fofInt_ofNat (n : Nat) : (fofInt (n : Int) : R) = fofNat n := rfl

private theorem fofInt_add (a b : Int) : fofInt (a + b) = (fofInt a ⊞ fofInt b : R) := by
  -- Helper: fofInt (m - n) = fofNat m ⊟ fofNat n
  have hsub : ∀ m n : Nat, fofInt ((m : Int) - (n : Int)) = (fofNat m ⊟ fofNat n : R) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have hi : (m : Int) - (n : Int) = (k : Int) := by omega
      rw [hi, fofInt_ofNat, hk, fofNat_add]
      rw [OrderedField.add_comm (fofNat n), OrderedField.add_assoc,
          OrderedField.add_neg_cancel, fadd_zero]
    · have hlt : m < n := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hi : (m : Int) - (n : Int) = Int.negSucc k := by omega
      rw [hi]
      change fneg (fofNat (k + 1)) = fofNat m ⊟ fofNat n
      have hn : n = m + (k + 1) := by omega
      rw [hn, fofNat_add m (k + 1), fneg_add, ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
      rw [this]; exact fofNat_add m n
    | negSucc n =>
      have : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by grind
      rw [this]; exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by grind
      rw [this, hsub n (m + 1)]
      exact OrderedField.add_comm _ _
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]
      change fneg (fofNat (m + n + 2)) = fneg (fofNat (m + 1)) ⊞ fneg (fofNat (n + 1))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [heq, fofNat_add, fneg_add]

private theorem fofInt_sub (a b : Int) : fofInt (a - b) = (fofInt a ⊟ fofInt b : R) := by
  have : a - b = a + (-b) := by omega
  rw [this, fofInt_add, fofInt_neg]

private theorem fofInt_mul (a b : Int) : fofInt (a * b) = (fofInt a ⊠ fofInt b : R) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [this]; exact fofNat_mul m n
    | negSucc n =>
      have : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by grind
      rw [this, fofInt_neg]; change fneg (fofNat (m * (n + 1))) = fofNat m ⊠ fneg (fofNat (n + 1))
      rw [fofNat_mul, ← fmul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by grind
      rw [this, fofInt_neg]; change fneg (fofNat ((m + 1) * n)) = fneg (fofNat (m + 1)) ⊠ fofNat n
      rw [fofNat_mul, ← fneg_mul]
    | negSucc n =>
      have : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by grind
      rw [this]; change fofNat ((m + 1) * (n + 1)) = fneg (fofNat (m + 1)) ⊠ fneg (fofNat (n + 1))
      rw [fofNat_mul]
      rw [fneg_mul, fmul_neg, fneg_neg]

private theorem fofInt_pow (a : Int) (k : Nat) : fofInt (a ^ k) = fpow (fofInt a : R) k := by
  induction k with
  | zero =>
    simp only [Int.pow_zero]; change (fofNat 1 : R) = fone
    simp only [fofNat, OrderedField.zero_add]
  | succ k ih =>
    rw [Int.pow_succ, fofInt_mul, ih]; rfl

private theorem fofInt_nonneg {a : Int} (ha : 0 ≤ a) : (fzero : R) ≼ fofInt a := by
  cases a with
  | ofNat n => exact fofNat_nonneg n
  | negSucc n => omega

private theorem fofInt_pos {a : Int} (ha : 0 < a) : (fzero : R) ≺ fofInt a := by
  cases a with
  | ofNat n => exact fofNat_pos (by grind)
  | negSucc n => omega

private theorem fofInt_le {a b : Int} (hab : a ≤ b) : (fofInt a : R) ≼ fofInt b := by
  apply fle_of_sub_nonneg
  rw [← fofInt_sub]
  exact fofInt_nonneg (by omega)

private theorem fofInt_lt {a b : Int} (hab : a < b) : (fofInt a : R) ≺ fofInt b := by
  have hpos : (fzero : R) ≺ fofInt (b - a) := fofInt_pos (by omega)
  rw [fofInt_sub] at hpos
  have h1 := fadd_lt_add_left hpos (fofInt a)
  rw [fadd_zero] at h1
  have hr : (fofInt a : R) ⊞ (fofInt b ⊟ fofInt a) = fofInt b := by
    rw [OrderedField.add_comm (fofInt b),
      ← OrderedField.add_assoc, OrderedField.add_neg_cancel, OrderedField.zero_add]
  rw [hr] at h1; exact h1

private theorem finv_mul {b c : R} (hb : b ≠ fzero) (hc : c ≠ fzero) :
    finv (b ⊠ c) = finv b ⊠ finv c := by
  have hbc : b ⊠ c ≠ fzero := by
    intro h0
    have : fone = (fzero : R) := by
      calc fone = (b ⊠ finv b) ⊠ (c ⊠ finv c) := by
            rw [OrderedField.mul_inv_cancel b hb, OrderedField.mul_inv_cancel c hc, fmul_one]
        _ = (b ⊠ c) ⊠ (finv b ⊠ finv c) := by
              rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv b) c,
                OrderedField.mul_comm (finv b) c, OrderedField.mul_assoc c (finv b),
                ← OrderedField.mul_assoc b]
        _ = fzero := by rw [h0, fzero_mul]
    exact (fne_of_lt OrderedField.zero_lt_one) this.symm
  calc finv (b ⊠ c)
      = fone ⊠ finv (b ⊠ c) := (OrderedField.one_mul _).symm
    _ = ((finv b ⊠ finv c) ⊠ (b ⊠ c)) ⊠ finv (b ⊠ c) := by
        have h1 : (finv b ⊠ finv c) ⊠ (b ⊠ c) = fone := by
          calc (finv b ⊠ finv c) ⊠ (b ⊠ c)
              = (b ⊠ finv b) ⊠ (c ⊠ finv c) := by
                      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv c) b,
                    OrderedField.mul_comm (finv c) b, OrderedField.mul_assoc b (finv c),
                    ← OrderedField.mul_assoc (finv b), OrderedField.mul_comm (finv b) b,
                    OrderedField.mul_comm (finv c) c]
            _ = fone := by
                rw [OrderedField.mul_inv_cancel b hb, OrderedField.mul_inv_cancel c hc, fmul_one]
        rw [h1]
    _ = (finv b ⊠ finv c) ⊠ ((b ⊠ c) ⊠ finv (b ⊠ c)) := OrderedField.mul_assoc _ _ _
    _ = finv b ⊠ finv c := by rw [OrderedField.mul_inv_cancel _ hbc, fmul_one]

private theorem fdiv_cancel_right {a b c : R} (hb : b ≠ fzero) (hc : c ≠ fzero) :
    (a ⊠ c) ⊘ (b ⊠ c) = a ⊘ b := by
  rw [finv_mul hb hc]
  calc (a ⊠ c) ⊠ (finv b ⊠ finv c)
      = (a ⊠ finv b) ⊠ (c ⊠ finv c) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc c (finv b),
            OrderedField.mul_comm c (finv b), OrderedField.mul_assoc (finv b) c,
            ← OrderedField.mul_assoc a]
    _ = a ⊠ finv b := by rw [OrderedField.mul_inv_cancel c hc, fmul_one]

private theorem fdiv_mul_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a ⊘ b) ⊠ (c ⊘ d) = (a ⊠ c) ⊘ (b ⊠ d) := by
  rw [finv_mul hb hd]
  rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv b) c,
      OrderedField.mul_comm (finv b) c, OrderedField.mul_assoc c (finv b),
      ← OrderedField.mul_assoc a]

private theorem fdiv_add_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a ⊘ b) ⊞ (c ⊘ d) = ((a ⊠ d) ⊞ (c ⊠ b)) ⊘ (b ⊠ d) := by
  have h1 : (a ⊘ b) = (a ⊠ d) ⊘ (b ⊠ d) := (fdiv_cancel_right hb hd).symm
  have h2 : (c ⊘ d) = (c ⊠ b) ⊘ (b ⊠ d) := by
    rw [OrderedField.mul_comm b d]; exact (fdiv_cancel_right hd hb).symm
  rw [h1, h2]
  exact (fright_distrib _ _ _).symm

private theorem fdiv_sub_div {a b c d : R} (hb : b ≠ fzero) (hd : d ≠ fzero) :
    (a ⊘ b) ⊟ (c ⊘ d) = ((a ⊠ d) ⊟ (c ⊠ b)) ⊘ (b ⊠ d) := by
  have h1 : fneg (c ⊘ d) = (fneg c) ⊘ d := by
    exact (fneg_mul c (finv d)).symm
  change (a ⊘ b) ⊞ fneg (c ⊘ d) = _
  rw [h1, fdiv_add_div hb hd, fneg_mul]

private theorem fpow_ne_zero {b : R} (hb : b ≠ fzero) (k : Nat) : fpow b k ≠ fzero := by
  induction k with
  | zero => exact (fne_of_lt OrderedField.zero_lt_one).symm
  | succ m ihm =>
    intro h0
    have h0' : fpow b m ⊠ b = fzero := h0
    have h1 : (fpow b m ⊠ b) ⊠ finv b = fzero := by rw [h0', fzero_mul]
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, fmul_one] at h1
    exact ihm h1

private theorem fdiv_pow {a b : R} (hb : b ≠ fzero) (k : Nat) :
    fpow (a ⊘ b) k = fpow a k ⊘ fpow b k := by
  induction k with
  | zero =>
    change fone = fone ⊘ fone
    rw [OrderedField.mul_inv_cancel fone (fne_of_lt OrderedField.zero_lt_one).symm]
  | succ k ih =>
    change fpow (a ⊘ b) k ⊠ (a ⊘ b) = (fpow a k ⊠ a) ⊘ (fpow b k ⊠ b)
    rw [ih, fdiv_mul_div (fpow_ne_zero hb k) hb]

private theorem fdiv_le_div_of_mul {a b c d : R} (hb : fzero ≺ b) (hd : fzero ≺ d)
    (h : (a ⊠ d) ≼ (c ⊠ b)) : (a ⊘ b) ≼ (c ⊘ d) := by
  have h1 := fmul_le_mul_of_nonneg_right (fle_of_lt (finv_pos (fmul_pos hb hd))) h
  have hbd : finv (b ⊠ d) = finv b ⊠ finv d :=
    finv_mul (fne_of_lt hb).symm (fne_of_lt hd).symm
  have hl : (a ⊠ d) ⊠ finv (b ⊠ d) = a ⊘ b := by
    change (a ⊠ d) ⊘ (b ⊠ d) = a ⊘ b
    exact fdiv_cancel_right (fne_of_lt hb).symm (fne_of_lt hd).symm
  have hr : (c ⊠ b) ⊠ finv (b ⊠ d) = c ⊘ d := by
    change (c ⊠ b) ⊘ (b ⊠ d) = c ⊘ d
    rw [OrderedField.mul_comm b d]
    exact fdiv_cancel_right (fne_of_lt hd).symm (fne_of_lt hb).symm
  rw [hl, hr] at h1; exact h1

private theorem fdiv_lt_div_of_mul {a b c d : R} (hb : fzero ≺ b) (hd : fzero ≺ d)
    (h : (a ⊠ d) ≺ (c ⊠ b)) : (a ⊘ b) ≺ (c ⊘ d) := by
  rw [OrderedField.lt_iff_le_not_ge]
  refine ⟨fdiv_le_div_of_mul hb hd (fle_of_lt h), ?_⟩
  intro hge
  have hmul := fmul_le_mul_of_nonneg_right (fle_of_lt (fmul_pos hb hd)) hge
  have hl : (c ⊘ d) ⊠ (b ⊠ d) = c ⊠ b := by
    calc (c ⊠ finv d) ⊠ (b ⊠ d)
        = (c ⊠ b) ⊠ (d ⊠ finv d) := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv d) b,
              OrderedField.mul_comm (finv d) b, OrderedField.mul_assoc b (finv d),
              OrderedField.mul_comm (finv d) d, ← OrderedField.mul_assoc c]
      _ = c ⊠ b := by rw [OrderedField.mul_inv_cancel d (fne_of_lt hd).symm, fmul_one]
  have hr : (a ⊘ b) ⊠ (b ⊠ d) = a ⊠ d := by
    calc (a ⊠ finv b) ⊠ (b ⊠ d)
        = (a ⊠ d) ⊠ (b ⊠ finv b) := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (finv b) b,
              OrderedField.mul_comm (finv b) b,
              OrderedField.mul_comm (b ⊠ finv b) d, ← OrderedField.mul_assoc a]
      _ = a ⊠ d := by rw [OrderedField.mul_inv_cancel b (fne_of_lt hb).symm, fmul_one]
  rw [hl, hr] at hmul
  exact ((OrderedField.lt_iff_le_not_ge _ _).mp h).2 hmul

private theorem fdiv_le_div_monotone {x y a b : R}
    (hx : fzero ≼ x) (hxy : x ≼ y) (ha : fzero ≺ a) (hab : a ≼ b) :
    (x ⊘ b) ≼ (y ⊘ a) := by
  have hb : fzero ≺ b := flt_of_lt_of_le ha hab
  exact OrderedField.le_trans
    (fmul_le_mul_of_nonneg_left hx (finv_le_inv ha hab))
    (fmul_le_mul_of_nonneg_right (fle_of_lt (finv_pos ha)) hxy)

private theorem fmul_le_mul_nonneg {x₁ x₂ y₁ y₂ : R}
    (hx₁ : fzero ≼ x₁) (hy₁ : fzero ≼ y₁) (hx : x₁ ≼ x₂) (hy : y₁ ≼ y₂) :
    (x₁ ⊠ y₁) ≼ (x₂ ⊠ y₂) :=
  OrderedField.le_trans
    (fmul_le_mul_of_nonneg_right hy₁ hx)
    (fmul_le_mul_of_nonneg_left (OrderedField.le_trans hx₁ hx) hy)

private theorem fsub_le_sub {x₁ x₂ y₁ y₂ : R} (hx : x₁ ≼ x₂) (hy : y₁ ≼ y₂) :
    (x₁ ⊟ y₂) ≼ (x₂ ⊟ y₁) :=
  fadd_le_add hx (fneg_le_neg hy)

/-! ### Exact Unnormalized Rational Fractions & Interval Arithmetic -/

/-- Exact rational fraction with positive denominator (no normalization needed). -/
structure QFrac where
  num : Int
  den : Nat
  den_pos : 0 < den

def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : QFrac := ⟨n, d, hd⟩

def QFrac.eval (q : QFrac) : R := fofInt q.num ⊘ fofNat q.den

def QFrac.add (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QFrac.sub (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QFrac.mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QFrac.pow (a : QFrac) (k : Nat) : QFrac :=
  ⟨a.num ^ k, a.den ^ k, Nat.pow_pos a.den_pos⟩

def QFrac.qle (a b : QFrac) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def QFrac.qlt (a b : QFrac) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

private theorem QFrac.eval_le_of_qle {a b : QFrac} (h : a.qle b = true) :
    (a.eval : R) ≼ b.eval := by
  have hi : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := of_decide_eq_true h
  apply fdiv_le_div_of_mul (fofNat_pos a.den_pos) (fofNat_pos b.den_pos)
  have hf := fofInt_le (R := R) hi
  rw [fofInt_mul, fofInt_mul, fofInt_ofNat, fofInt_ofNat] at hf
  exact hf

private theorem QFrac.eval_lt_of_qlt {a b : QFrac} (h : a.qlt b = true) :
    (a.eval : R) ≺ b.eval := by
  have hi : a.num * (b.den : Int) < b.num * (a.den : Int) := of_decide_eq_true h
  apply fdiv_lt_div_of_mul (fofNat_pos a.den_pos) (fofNat_pos b.den_pos)
  have hf := fofInt_lt (R := R) hi
  rw [fofInt_mul, fofInt_mul, fofInt_ofNat, fofInt_ofNat] at hf
  exact hf

private theorem QFrac.eval_nonneg {a : QFrac} (h : decide (0 ≤ a.num) = true) :
    (fzero : R) ≼ a.eval := by
  have hi : 0 ≤ a.num := of_decide_eq_true h
  exact OrderedField.mul_nonneg (fofInt_nonneg hi) (fle_of_lt (finv_pos (fofNat_pos a.den_pos)))

private theorem QFrac.eval_pos {a : QFrac} (h : decide (0 < a.num) = true) :
    (fzero : R) ≺ a.eval := by
  have hi : 0 < a.num := of_decide_eq_true h
  exact fmul_pos (fofInt_pos hi) (finv_pos (fofNat_pos a.den_pos))

private theorem QFrac.eval_add (a b : QFrac) :
    ((a.add b).eval : R) = a.eval ⊞ b.eval := by
  unfold QFrac.eval QFrac.add
  rw [fdiv_add_div (fne_of_lt (fofNat_pos a.den_pos)).symm (fne_of_lt (fofNat_pos b.den_pos)).symm]
  rw [fofInt_add, fofInt_mul, fofInt_mul, fofInt_ofNat, fofInt_ofNat, fofNat_mul]

private theorem QFrac.eval_sub (a b : QFrac) :
    ((a.sub b).eval : R) = a.eval ⊟ b.eval := by
  unfold QFrac.eval QFrac.sub
  rw [fdiv_sub_div (fne_of_lt (fofNat_pos a.den_pos)).symm (fne_of_lt (fofNat_pos b.den_pos)).symm]
  rw [fofInt_sub, fofInt_mul, fofInt_mul, fofInt_ofNat, fofInt_ofNat, fofNat_mul]

private theorem QFrac.eval_mul (a b : QFrac) :
    ((a.mul b).eval : R) = a.eval ⊠ b.eval := by
  unfold QFrac.eval QFrac.mul
  rw [fdiv_mul_div (fne_of_lt (fofNat_pos a.den_pos)).symm (fne_of_lt (fofNat_pos b.den_pos)).symm]
  rw [fofInt_mul, fofNat_mul]

private theorem QFrac.eval_pow (a : QFrac) (k : Nat) :
    ((a.pow k).eval : R) = fpow a.eval k := by
  unfold QFrac.eval QFrac.pow
  rw [fdiv_pow (fne_of_lt (fofNat_pos a.den_pos)).symm k, fofInt_pow, fofNat_pow]

/-- Closed rational interval `[lo, hi]`. -/
structure QIV where
  lo : QFrac
  hi : QFrac

def InIV (x : R) (I : QIV) : Prop := (I.lo.eval : R) ≼ x ∧ x ≼ I.hi.eval

private theorem inIV_const (q : QFrac) : InIV (q.eval : R) ⟨q, q⟩ :=
  ⟨OrderedField.le_refl _, OrderedField.le_refl _⟩

private theorem inIV_add {x y : R} {I J K : QIV}
    (hx : InIV x I) (hy : InIV y J)
    (hlo : K.lo.qle (I.lo.add J.lo) = true)
    (hhi : (I.hi.add J.hi).qle K.hi = true) :
    InIV (x ⊞ y) K := by
  refine ⟨?_, ?_⟩
  · have h1 := QFrac.eval_le_of_qle (R := R) hlo
    rw [QFrac.eval_add] at h1
    exact OrderedField.le_trans h1 (fadd_le_add hx.1 hy.1)
  · have h2 := QFrac.eval_le_of_qle (R := R) hhi
    rw [QFrac.eval_add] at h2
    exact OrderedField.le_trans (fadd_le_add hx.2 hy.2) h2

private theorem inIV_sub {x y : R} {I J K : QIV}
    (hx : InIV x I) (hy : InIV y J)
    (hlo : K.lo.qle (I.lo.sub J.hi) = true)
    (hhi : (I.hi.sub J.lo).qle K.hi = true) :
    InIV (x ⊟ y) K := by
  refine ⟨?_, ?_⟩
  · have h1 := QFrac.eval_le_of_qle (R := R) hlo
    rw [QFrac.eval_sub] at h1
    exact OrderedField.le_trans h1 (fsub_le_sub hx.1 hy.2)
  · have h2 := QFrac.eval_le_of_qle (R := R) hhi
    rw [QFrac.eval_sub] at h2
    exact OrderedField.le_trans (fsub_le_sub hx.2 hy.1) h2

private theorem inIV_mul_nonneg {x y : R} {I J K : QIV}
    (hx : InIV x I) (hy : InIV y J)
    (hI : decide (0 ≤ I.lo.num) = true) (hJ : decide (0 ≤ J.lo.num) = true)
    (hlo : K.lo.qle (I.lo.mul J.lo) = true)
    (hhi : (I.hi.mul J.hi).qle K.hi = true) :
    InIV (x ⊠ y) K := by
  have hI0 : (fzero : R) ≼ I.lo.eval := QFrac.eval_nonneg hI
  have hJ0 : (fzero : R) ≼ J.lo.eval := QFrac.eval_nonneg hJ
  refine ⟨?_, ?_⟩
  · have h1 := QFrac.eval_le_of_qle (R := R) hlo
    rw [QFrac.eval_mul] at h1
    exact OrderedField.le_trans h1 (fmul_le_mul_nonneg hI0 hJ0 hx.1 hy.1)
  · have h2 := QFrac.eval_le_of_qle (R := R) hhi
    rw [QFrac.eval_mul] at h2
    exact OrderedField.le_trans
      (fmul_le_mul_nonneg (OrderedField.le_trans hI0 hx.1) (OrderedField.le_trans hJ0 hy.1) hx.2 hy.2)
      h2

private theorem inIV_div_pos {x y : R} {I J K : QIV}
    (hx : InIV x I) (hy : InIV y J)
    (hI : decide (0 ≤ I.lo.num) = true)
    (hJl : decide (0 < J.lo.num) = true)
    (hJh : decide (0 < J.hi.num) = true)
    (hlo : (K.lo.mul J.hi).qle I.lo = true)
    (hhi : I.hi.qle (K.hi.mul J.lo) = true) :
    InIV (x ⊘ y) K := by
  have hI0 : (fzero : R) ≼ I.lo.eval := QFrac.eval_nonneg hI
  have hJlp : (fzero : R) ≺ J.lo.eval := QFrac.eval_pos hJl
  have hJhp : (fzero : R) ≺ J.hi.eval := QFrac.eval_pos hJh
  have hyp : (fzero : R) ≺ y := flt_of_lt_of_le hJlp hy.1
  refine ⟨?_, ?_⟩
  · have h1 := QFrac.eval_le_of_qle (R := R) hlo
    rw [QFrac.eval_mul] at h1
    have h1' : (K.lo.eval : R) ≼ I.lo.eval ⊘ J.hi.eval := by
      have hm := fmul_le_mul_of_nonneg_right (fle_of_lt (finv_pos hJhp)) h1
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel _ (fne_of_lt hJhp).symm, fmul_one] at hm
      exact hm
    exact OrderedField.le_trans h1' (fdiv_le_div_monotone hI0 hx.1 hyp hy.2)
  · have h2 := QFrac.eval_le_of_qle (R := R) hhi
    rw [QFrac.eval_mul] at h2
    have h2' : (I.hi.eval : R) ⊘ J.lo.eval ≼ K.hi.eval := by
      have hm := fmul_le_mul_of_nonneg_right (fle_of_lt (finv_pos hJlp)) h2
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel _ (fne_of_lt hJlp).symm, fmul_one] at hm
      exact hm
    exact OrderedField.le_trans
      (fdiv_le_div_monotone (OrderedField.le_trans hI0 hx.1) hx.2 hJlp hy.1) h2'

private theorem inIV_pow_nonneg {x : R} {I K : QIV} (k : Nat)
    (hx : InIV x I) (hI : decide (0 ≤ I.lo.num) = true)
    (hlo : K.lo.qle (I.lo.pow k) = true)
    (hhi : (I.hi.pow k).qle K.hi = true) :
    InIV (fpow x k) K := by
  have hI0 : (fzero : R) ≼ I.lo.eval := QFrac.eval_nonneg hI
  refine ⟨?_, ?_⟩
  · have h1 := QFrac.eval_le_of_qle (R := R) hlo
    rw [QFrac.eval_pow] at h1
    exact OrderedField.le_trans h1 (fpow_mono hI0 hx.1 k)
  · have h2 := QFrac.eval_le_of_qle (R := R) hhi
    rw [QFrac.eval_pow] at h2
    exact OrderedField.le_trans (fpow_mono (OrderedField.le_trans hI0 hx.1) hx.2 k) h2

private theorem inIV_root17 {r a : R} {Ia Ir : QIV}
    (hr0 : fzero ≼ r) (hpow : fpow r 17 = a) (ha : InIV a Ia)
    (hIr0 : decide (0 ≤ Ir.lo.num) = true)
    (hIr1 : decide (0 ≤ Ir.hi.num) = true)
    (hlo : (Ir.lo.pow 17).qle Ia.lo = true)
    (hhi : Ia.hi.qle (Ir.hi.pow 17) = true) :
    InIV r Ir := by
  have hlo0 : (fzero : R) ≼ Ir.lo.eval := QFrac.eval_nonneg hIr0
  have hhi0 : (fzero : R) ≼ Ir.hi.eval := QFrac.eval_nonneg hIr1
  have h1 : fpow (Ir.lo.eval : R) 17 ≼ fpow r 17 := by
    rw [hpow, ← QFrac.eval_pow]
    exact OrderedField.le_trans (QFrac.eval_le_of_qle hlo) ha.1
  have h2 : fpow r 17 ≼ fpow (Ir.hi.eval : R) 17 := by
    rw [hpow, ← QFrac.eval_pow]
    exact OrderedField.le_trans ha.2 (QFrac.eval_le_of_qle hhi)
  exact ⟨fle_of_fpow_le hlo0 hr0 16 h1, fle_of_fpow_le hr0 hhi0 16 h2⟩

private theorem inIV_lt_const {x : R} {I : QIV} {q : QFrac}
    (hx : InIV x I) (hlt : I.hi.qlt q = true) : x ≺ q.eval :=
  flt_of_le_of_lt hx.2 (QFrac.eval_lt_of_qlt hlt)

private theorem inIV_const_lt {x : R} {I : QIV} {q : QFrac}
    (hx : InIV x I) (hlt : q.qlt I.lo = true) : (q.eval : R) ≺ x :=
  flt_of_lt_of_le (QFrac.eval_lt_of_qlt hlt) hx.1

private theorem inIV_pos {x : R} {I : QIV}
    (hx : InIV x I) (hpos : decide (0 < I.lo.num) = true) : (fzero : R) ≺ x :=
  flt_of_lt_of_le (QFrac.eval_pos hpos) hx.1

private theorem fdiv_one (a : R) : a ⊘ fone = a := by
  have h1 : finv (fone : R) = fone := by
    calc finv (fone : R) = fone ⊠ finv fone := (OrderedField.one_mul _).symm
      _ = fone := OrderedField.mul_inv_cancel fone (fne_of_lt OrderedField.zero_lt_one).symm
  rw [h1, fmul_one]

private theorem eval_mkQ_one (n : Int) : ((mkQ n 1).eval : R) = fofInt n := by
  unfold QFrac.eval mkQ
  change fofInt n ⊘ fofNat 1 = fofInt n
  have h1 : (fofNat 1 : R) = fone := by simp only [fofNat, OrderedField.zero_add]
  rw [h1, fdiv_one]

/-! ### Theorem 3.3 & Appendix A Closed-Form Certificate (`γ = 20/17`, `t₁ = 7/8`) -/

private theorem eval_mkQ_nat (n : Nat) : ((mkQ (n : Int) 1).eval : R) = fofNat n :=
  eval_mkQ_one (n : Int)

private theorem eval_mkQ_1 : ((mkQ 1 1).eval : R) = fone := by
  rw [eval_mkQ_one 1]; change (fofNat 1 : R) = fone; simp only [fofNat, OrderedField.zero_add]

private def iv_r2 : QIV := ⟨mkQ 104161601 100000000, mkQ 1041616011 1000000000⟩
private def iv_r7 : QIV := ⟨mkQ 224254747 200000000, mkQ 140159217 125000000⟩
private def iv_r2_3 : QIV := ⟨mkQ 1130115781 1000000000, mkQ 226023157 200000000⟩
private def iv_r2_9 : QIV := ⟨mkQ 180417571 125000000, mkQ 721670291 500000000⟩
private def iv_r7_3 : QIV := ⟨mkQ 352431693 250000000, mkQ 1409726777 1000000000⟩
private def iv_pow2_g : QIV := ⟨mkQ 1130115781 500000000, mkQ 226023157 100000000⟩
private def iv_pow2_mg : QIV := ⟨mkQ 221216271 500000000, mkQ 13826017 31250000⟩
private def iv_pow4_mg : QIV := ⟨mkQ 97873277 500000000, mkQ 48936639 250000000⟩
private def iv_pow4t1_den : QIV := ⟨mkQ 2467021851 250000000, mkQ 9868087439 1000000000⟩
private def iv_pow4t1_mg : QIV := ⟨mkQ 229044541 1000000000, mkQ 3578821 15625000⟩
private def iv_pow_t1_1mg : QIV := ⟨mkQ 255961047 250000000, mkQ 1023844203 1000000000⟩
private def iv_pow_t1_mg : QIV := ⟨mkQ 1170107643 1000000000, mkQ 1170107661 1000000000⟩
private def iv_half_pow2_mg : QIV := ⟨mkQ 221216271 1000000000, mkQ 13826017 62500000⟩
private def iv_one_m_half_pow2_mg : QIV := ⟨mkQ 48673983 62500000, mkQ 778783729 1000000000⟩
private def iv_I1 : QIV := ⟨mkQ 7156391 20000000, mkQ 11181861 31250000⟩
private def iv_half_pow2_g : QIV := ⟨mkQ 1130115781 1000000000, mkQ 226023157 200000000⟩
private def iv_I2_num_inner : QIV := ⟨mkQ 53135789 500000000, mkQ 106271597 1000000000⟩
private def iv_I2_num : QIV := ⟨mkQ 4160459 200000000, mkQ 208023 10000000⟩
private def iv_I2 : QIV := ⟨mkQ 117879671 1000000000, mkQ 1178797 10000000⟩
private def iv_I1p2 : QIV := ⟨mkQ 475699221 1000000000, mkQ 118924813 250000000⟩
private def iv_I3 : QIV := ⟨mkQ 6075187 250000000, mkQ 24300779 1000000000⟩
private def iv_beta_num : QIV := ⟨mkQ 28630567 1000000000, mkQ 3578821 125000000⟩
private def iv_beta_quot : QIV := ⟨mkQ 73635929 62500000, mkQ 1178176409 1000000000⟩
private def iv_beta : QIV := ⟨mkQ 11135929 62500000, mkQ 178176409 1000000000⟩
private def iv_Y_t1_sq : QIV := ⟨mkQ 303252047 500000000, mkQ 606504097 1000000000⟩
private def iv_Y_t1 : QIV := ⟨mkQ 278664043 1000000000, mkQ 55732809 200000000⟩
private def iv_one_m_pow2_mg : QIV := ⟨mkQ 17423983 31250000, mkQ 278783729 500000000⟩
private def iv_Y_t2 : QIV := ⟨mkQ 473932337 1000000000, mkQ 23696617 50000000⟩
private def iv_half_pow4_mg : QIV := ⟨mkQ 97873277 1000000000, mkQ 48936639 500000000⟩
private def iv_one_m_half_pow4_mg : QIV := ⟨mkQ 451063361 500000000, mkQ 902126723 1000000000⟩
private def iv_Y_t3 : QIV := ⟨mkQ 134527669 500000000, mkQ 269055339 1000000000⟩
private def iv_Y_t1m2 : QIV := ⟨mkQ (-195268297) 1000000000, mkQ (-48817073) 250000000⟩
private def iv_Y_br : QIV := ⟨mkQ 73787041 1000000000, mkQ 73787047 1000000000⟩
private def iv_Y : QIV := ⟨mkQ 39884887 250000000, mkQ 79769781 500000000⟩
private def iv_I_tri_br : QIV := ⟨mkQ 23919533 500000000, mkQ 11959767 250000000⟩
private def iv_I_tri : QIV := ⟨mkQ 21980111 500000000, mkQ 1758409 40000000⟩
private def iv_Fmid_t1_a : QIV := ⟨mkQ 1232879043 250000000, mkQ 986303249 200000000⟩
private def iv_Fmid_t1_c : QIV := ⟨mkQ 456974471 1000000000, mkQ 456974479 1000000000⟩
private def iv_Fmid_t1_ac : QIV := ⟨mkQ 4474541693 1000000000, mkQ 2237270887 500000000⟩
private def iv_Fmid_t1 : QIV := ⟨mkQ 963252933 200000000, mkQ 4816264747 1000000000⟩
private def iv_Fmid_h_a : QIV := ⟨mkQ 5443391011 1000000000, mkQ 680423879 125000000⟩
private def iv_Fmid_h_c : QIV := ⟨mkQ 176542411 200000000, mkQ 44135603 50000000⟩
private def iv_Fmid_h_ac : QIV := ⟨mkQ 4560678951 1000000000, mkQ 4560678977 1000000000⟩
private def iv_Fmid_h : QIV := ⟨mkQ 4755949221 1000000000, mkQ 74311707 15625000⟩
private def iv_Fmid_diff : QIV := ⟨mkQ 60315417 1000000000, mkQ 30157763 500000000⟩
private def iv_I_mid_pref : QIV := ⟨mkQ 460580127 1000000000, mkQ 115145033 250000000⟩
private def iv_I_mid : QIV := ⟨mkQ 13890041 500000000, mkQ 27780133 1000000000⟩
private def iv_beta_p_g : QIV := ⟨mkQ 338661363 250000000, mkQ 677323499 500000000⟩
private def iv_u_c : QIV := ⟨mkQ 217117557 250000000, mkQ 43423561 50000000⟩
private def iv_ru : QIV := ⟨mkQ 991738901 1000000000, mkQ 991738969 1000000000⟩
private def iv_ru_3 : QIV := ⟨mkQ 243855219 250000000, mkQ 487710539 500000000⟩
private def iv_u_c_g : QIV := ⟨mkQ 84712399 100000000, mkQ 423562567 500000000⟩
private def iv_beta_m1 : QIV := ⟨mkQ (-51364071) 62500000, mkQ (-821823591) 1000000000⟩
private def iv_tail_br : QIV := ⟨mkQ 12649427 500000000, mkQ 25301543 1000000000⟩
private def iv_I_tail_pref : QIV := ⟨mkQ 22330417 1000000000, mkQ 11165223 500000000⟩
private def iv_I_tail : QIV := ⟨mkQ 564933 1000000000, mkQ 112999 200000000⟩
private def iv_I_tri_mid : QIV := ⟨mkQ 4483769 62500000, mkQ 35870179 500000000⟩
private def iv_I_plus : QIV := ⟨mkQ 72305237 1000000000, mkQ 72305353 1000000000⟩
private def iv_c_num : QIV := ⟨mkQ 46368957 200000000, mkQ 46368983 200000000⟩
private def iv_c_den : QIV := ⟨mkQ 289884887 250000000, mkQ 579769781 500000000⟩
private def iv_c_cf : QIV := ⟨mkQ 99972779 500000000, mkQ 199945673 1000000000⟩

/-- Closed-form expressions from Theorem 3.3 and Appendix A at `γ = 20/17, t₁ = 7/8`,
    expressed purely in terms of positive 17th roots `r2¹⁷ = 2`, `r7¹⁷ = 7`, `ru¹⁷ = u_c`. -/
def cfPow2G (r2 : R) : R := fofNat 2 ⊠ fpow r2 3
def cfPow2MG (r2 : R) : R := fone ⊘ cfPow2G r2
def cfPow4MG (r2 : R) : R := fpow (cfPow2MG r2) 2
def cfPow4t1MG (r2 r7 : R) : R := cfPow2G r2 ⊘ (fofNat 7 ⊠ fpow r7 3)
def cfPowT1_1MG (r2 r7 : R) : R := fpow r2 9 ⊘ fpow r7 3
def cfPowT1_MG (r2 r7 : R) : R := (mkQ 8 7).eval ⊠ cfPowT1_1MG r2 r7

/-- Area of piece 1: `I₁ = (1 - 2^{-γ-1}) / (γ + 1)`. -/
def cfI1 (r2 : R) : R :=
  (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2)) ⊘ (mkQ 37 17).eval

/-- Area of piece 2: `I₂ = 4^{-γ} (2^{γ-1} - t₁^{1-γ}) / (γ - 1)`. -/
def cfI2 (r2 r7 : R) : R :=
  (cfPow4MG r2 ⊠ (((mkQ 1 2).eval ⊠ cfPow2G r2) ⊟ cfPowT1_1MG r2 r7)) ⊘ (mkQ 3 17).eval

/-- Area of piece 3: `I₃ = 1/2 - (I₁ + I₂)`. -/
def cfI3 (r2 r7 : R) : R := (mkQ 1 2).eval ⊟ (cfI1 r2 ⊞ cfI2 r2 r7)

/-- Tail exponent: `β = (4 t₁)^{-γ} (1 - t₁) / I₃ - 1`. -/
def cfBeta (r2 r7 : R) : R :=
  (((mkQ 1 8).eval ⊠ cfPow4t1MG r2 r7) ⊘ cfI3 r2 r7) ⊟ fone

/-- Total continuous prefix-hedging mass `Y` (Appendix A.1). -/
def cfY (r2 : R) : R :=
  let t1 := fpow (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2)) 2 ⊘ (mkQ 37 17).eval
  let t2 := (fone ⊟ cfPow2MG r2) ⊘ (mkQ 20 17).eval
  let t3 := (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow4MG r2)) ⊘ (mkQ 57 17).eval
  (mkQ 80 37).eval ⊠ ((t1 ⊟ t2) ⊞ t3)

/-- Triangle residual mass `I_tri` (Appendix A.2). -/
def cfItri (r2 : R) : R :=
  let t3 := (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow4MG r2)) ⊘ (mkQ 57 17).eval
  (mkQ 34 37).eval ⊠ (t3 ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2))

/-- Middle-strip antiderivative difference `I_mid` (Appendix A.3). -/
def cfImid (r2 r7 : R) : R :=
  let fT1 := ((cfPowT1_1MG r2 r7 ⊘ (mkQ 60 289).eval) ⊟
              (cfPowT1_MG r2 r7 ⊘ (mkQ 740 289).eval)) ⊞ (mkQ 2023 5920).eval
  let fH  := ((((mkQ 1 2).eval ⊠ cfPow2G r2) ⊘ (mkQ 60 289).eval) ⊟
              (cfPow2G r2 ⊘ (mkQ 740 289).eval)) ⊞ (mkQ 289 1480).eval
  ((mkQ 40 17).eval ⊠ cfPow4MG r2) ⊠ (fT1 ⊟ fH)

/-- Tail cutoff `u_c = 1 - t_c = γ / (β + γ)`. -/
def cfUc (r2 r7 : R) : R :=
  (mkQ 20 17).eval ⊘ (cfBeta r2 r7 ⊞ (mkQ 20 17).eval)

/-- Tail residual mass `I_tail` (Appendix A.4). -/
def cfItail (r2 r7 ru : R) : R :=
  let ucG := cfUc r2 r7 ⊠ fpow ru 3
  ((mkQ 34 37).eval ⊠ cfI3 r2 r7) ⊠ ((cfBeta r2 r7 ⊟ fone) ⊞ ucG)

/-- Total positive residual kernel mass `I₊ = I_tri + I_mid + I_tail`. -/
def cfIplus (r2 r7 ru : R) : R :=
  (cfItri r2 ⊞ cfImid r2 r7) ⊞ cfItail r2 r7 ru

/-- Closed-form regret bound `c_cf = (Y + I₊) / (1 + Y)`. -/
def cfC (r2 r7 ru : R) : R :=
  (cfY r2 ⊞ cfIplus r2 r7 ru) ⊘ (fone ⊞ cfY r2)

/--
**Theorem 3.3 (Closed-Form `< 1/5` Bound, Kernel-Verified Certificate).**
In any ordered field `R` (e.g., `ℝ`) containing nonnegative 17th roots
`r2¹⁷ = 2`, `r7¹⁷ = 7`, and `ru¹⁷ = γ / (β + γ)`:
1. The third piece has strictly positive area `I₃ > 0`;
2. The tail exponent satisfies `0 < β < 20/17 < 7 β` (ensuring `K_P(s, t) ≤ 0` on `t ≥ 1/2`);
3. The closed-form bound satisfies `c_cf < 1/5` (with `c_cf ≤ 199945673 / 1000000000`).
-/
theorem closed_form_lt_fifth (r2 r7 ru : R)
    (hr2_nn : fzero ≼ r2) (hr2_pow : fpow r2 17 = fofNat 2)
    (hr7_nn : fzero ≼ r7) (hr7_pow : fpow r7 17 = fofNat 7)
    (hru_nn : fzero ≼ ru) (hru_pow : fpow ru 17 = cfUc r2 r7) :
    (fzero ≺ cfI3 r2 r7) ∧
    (fzero ≺ cfBeta r2 r7) ∧
    (cfBeta r2 r7 ≺ (mkQ 20 17).eval) ∧
    ((mkQ 20 17).eval ≺ fofNat 7 ⊠ cfBeta r2 r7) ∧
    (cfC r2 r7 ru ≺ (mkQ 1 5).eval) := by
  have h1 : InIV (fone : R) ⟨mkQ 1 1, mkQ 1 1⟩ := by
    rw [← eval_mkQ_1]; exact inIV_const _
  have h2 : InIV (fofNat 2 : R) ⟨mkQ 2 1, mkQ 2 1⟩ := by
    rw [← eval_mkQ_nat 2]; exact inIV_const _
  have h7 : InIV (fofNat 7 : R) ⟨mkQ 7 1, mkQ 7 1⟩ := by
    rw [← eval_mkQ_nat 7]; exact inIV_const _
  have hr2 : InIV r2 iv_r2 :=
    inIV_root17 hr2_nn hr2_pow h2 (by decide) (by decide) (by decide) (by decide)
  have hr7 : InIV r7 iv_r7 :=
    inIV_root17 hr7_nn hr7_pow h7 (by decide) (by decide) (by decide) (by decide)
  have hr2_3 : InIV (fpow r2 3) iv_r2_3 :=
    inIV_pow_nonneg 3 hr2 (by decide) (by decide) (by decide)
  have hr2_9 : InIV (fpow r2 9) iv_r2_9 :=
    inIV_pow_nonneg 9 hr2 (by decide) (by decide) (by decide)
  have hr7_3 : InIV (fpow r7 3) iv_r7_3 :=
    inIV_pow_nonneg 3 hr7 (by decide) (by decide) (by decide)
  have hpow2_g : InIV (cfPow2G r2) iv_pow2_g :=
    inIV_mul_nonneg h2 hr2_3 (by decide) (by decide) (by decide) (by decide)
  have hpow2_mg : InIV (cfPow2MG r2) iv_pow2_mg :=
    inIV_div_pos h1 hpow2_g (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpow4_mg : InIV (cfPow4MG r2) iv_pow4_mg :=
    inIV_pow_nonneg 2 hpow2_mg (by decide) (by decide) (by decide)
  have hpow4t1_den : InIV (fofNat 7 ⊠ fpow r7 3) iv_pow4t1_den :=
    inIV_mul_nonneg h7 hr7_3 (by decide) (by decide) (by decide) (by decide)
  have hpow4t1_mg : InIV (cfPow4t1MG r2 r7) iv_pow4t1_mg :=
    inIV_div_pos hpow2_g hpow4t1_den (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpow_t1_1mg : InIV (cfPowT1_1MG r2 r7) iv_pow_t1_1mg :=
    inIV_div_pos hr2_9 hr7_3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpow_t1_mg : InIV (cfPowT1_MG r2 r7) iv_pow_t1_mg :=
    inIV_mul_nonneg (inIV_const (mkQ 8 7)) hpow_t1_1mg (by decide) (by decide) (by decide) (by decide)
  -- Piece areas I₁, I₂, I₃
  have hhalf_pow2_mg : InIV ((mkQ 1 2).eval ⊠ cfPow2MG r2) iv_half_pow2_mg :=
    inIV_mul_nonneg (inIV_const (mkQ 1 2)) hpow2_mg (by decide) (by decide) (by decide) (by decide)
  have hone_m_half_pow2_mg : InIV (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2)) iv_one_m_half_pow2_mg :=
    inIV_sub h1 hhalf_pow2_mg (by decide) (by decide)
  have hI1 : InIV (cfI1 r2) iv_I1 :=
    inIV_div_pos hone_m_half_pow2_mg (inIV_const (mkQ 37 17)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hhalf_pow2_g : InIV ((mkQ 1 2).eval ⊠ cfPow2G r2) iv_half_pow2_g :=
    inIV_mul_nonneg (inIV_const (mkQ 1 2)) hpow2_g (by decide) (by decide) (by decide) (by decide)
  have hI2_inner : InIV (((mkQ 1 2).eval ⊠ cfPow2G r2) ⊟ cfPowT1_1MG r2 r7) iv_I2_num_inner :=
    inIV_sub hhalf_pow2_g hpow_t1_1mg (by decide) (by decide)
  have hI2_num : InIV (cfPow4MG r2 ⊠ (((mkQ 1 2).eval ⊠ cfPow2G r2) ⊟ cfPowT1_1MG r2 r7)) iv_I2_num :=
    inIV_mul_nonneg hpow4_mg hI2_inner (by decide) (by decide) (by decide) (by decide)
  have hI2 : InIV (cfI2 r2 r7) iv_I2 :=
    inIV_div_pos hI2_num (inIV_const (mkQ 3 17)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hI1p2 : InIV (cfI1 r2 ⊞ cfI2 r2 r7) iv_I1p2 :=
    inIV_add hI1 hI2 (by decide) (by decide)
  have hI3 : InIV (cfI3 r2 r7) iv_I3 :=
    inIV_sub (inIV_const (mkQ 1 2)) hI1p2 (by decide) (by decide)
  -- Tail exponent β
  have hbeta_num : InIV ((mkQ 1 8).eval ⊠ cfPow4t1MG r2 r7) iv_beta_num :=
    inIV_mul_nonneg (inIV_const (mkQ 1 8)) hpow4t1_mg (by decide) (by decide) (by decide) (by decide)
  have hbeta_quot : InIV (((mkQ 1 8).eval ⊠ cfPow4t1MG r2 r7) ⊘ cfI3 r2 r7) iv_beta_quot :=
    inIV_div_pos hbeta_num hI3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbeta : InIV (cfBeta r2 r7) iv_beta :=
    inIV_sub hbeta_quot h1 (by decide) (by decide)
  -- Hedging mass Y
  have hY_t1_sq : InIV (fpow (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2)) 2) iv_Y_t1_sq :=
    inIV_pow_nonneg 2 hone_m_half_pow2_mg (by decide) (by decide) (by decide)
  have hY_t1 : InIV (fpow (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow2MG r2)) 2 ⊘ (mkQ 37 17).eval) iv_Y_t1 :=
    inIV_div_pos hY_t1_sq (inIV_const (mkQ 37 17)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hone_m_pow2_mg : InIV (fone ⊟ cfPow2MG r2) iv_one_m_pow2_mg :=
    inIV_sub h1 hpow2_mg (by decide) (by decide)
  have hY_t2 : InIV ((fone ⊟ cfPow2MG r2) ⊘ (mkQ 20 17).eval) iv_Y_t2 :=
    inIV_div_pos hone_m_pow2_mg (inIV_const (mkQ 20 17)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hhalf_pow4_mg : InIV ((mkQ 1 2).eval ⊠ cfPow4MG r2) iv_half_pow4_mg :=
    inIV_mul_nonneg (inIV_const (mkQ 1 2)) hpow4_mg (by decide) (by decide) (by decide) (by decide)
  have hone_m_half_pow4_mg : InIV (fone ⊟ ((mkQ 1 2).eval ⊠ cfPow4MG r2)) iv_one_m_half_pow4_mg :=
    inIV_sub h1 hhalf_pow4_mg (by decide) (by decide)
  have hY_t3 : InIV ((fone ⊟ ((mkQ 1 2).eval ⊠ cfPow4MG r2)) ⊘ (mkQ 57 17).eval) iv_Y_t3 :=
    inIV_div_pos hone_m_half_pow4_mg (inIV_const (mkQ 57 17)) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hY_t1m2 := inIV_sub hY_t1 hY_t2 (K := iv_Y_t1m2) (by decide) (by decide)
  have hY_br := inIV_add hY_t1m2 hY_t3 (K := iv_Y_br) (by decide) (by decide)
  have hY : InIV (cfY r2) iv_Y :=
    inIV_mul_nonneg (inIV_const (mkQ 80 37)) hY_br (by decide) (by decide) (by decide) (by decide)
  -- Triangle integral I_tri
  have hI_tri_br := inIV_sub hY_t3 hhalf_pow2_mg (K := iv_I_tri_br) (by decide) (by decide)
  have hI_tri : InIV (cfItri r2) iv_I_tri :=
    inIV_mul_nonneg (inIV_const (mkQ 34 37)) hI_tri_br (by decide) (by decide) (by decide) (by decide)
  -- Middle strip I_mid
  have hFt1_a := inIV_div_pos hpow_t1_1mg (inIV_const (mkQ 60 289)) (K := iv_Fmid_t1_a) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFt1_c := inIV_div_pos hpow_t1_mg (inIV_const (mkQ 740 289)) (K := iv_Fmid_t1_c) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFt1_ac := inIV_sub hFt1_a hFt1_c (K := iv_Fmid_t1_ac) (by decide) (by decide)
  have hFt1 := inIV_add hFt1_ac (inIV_const (mkQ 2023 5920)) (K := iv_Fmid_t1) (by decide) (by decide)
  have hFh_a := inIV_div_pos hhalf_pow2_g (inIV_const (mkQ 60 289)) (K := iv_Fmid_h_a) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFh_c := inIV_div_pos hpow2_g (inIV_const (mkQ 740 289)) (K := iv_Fmid_h_c) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFh_ac := inIV_sub hFh_a hFh_c (K := iv_Fmid_h_ac) (by decide) (by decide)
  have hFh := inIV_add hFh_ac (inIV_const (mkQ 289 1480)) (K := iv_Fmid_h) (by decide) (by decide)
  have hFdiff := inIV_sub hFt1 hFh (K := iv_Fmid_diff) (by decide) (by decide)
  have hImid_pref := inIV_mul_nonneg (inIV_const (mkQ 40 17)) hpow4_mg (K := iv_I_mid_pref) (by decide) (by decide) (by decide) (by decide)
  have hI_mid : InIV (cfImid r2 r7) iv_I_mid :=
    inIV_mul_nonneg hImid_pref hFdiff (by decide) (by decide) (by decide) (by decide)
  -- Tail strip I_tail
  have hbeta_pg := inIV_add hbeta (inIV_const (mkQ 20 17)) (K := iv_beta_p_g) (by decide) (by decide)
  have hu_c : InIV (cfUc r2 r7) iv_u_c :=
    inIV_div_pos (inIV_const (mkQ 20 17)) hbeta_pg (by decide) (by decide) (by decide) (by decide) (by decide)
  have hru : InIV ru iv_ru :=
    inIV_root17 hru_nn hru_pow hu_c (by decide) (by decide) (by decide) (by decide)
  have hru_3 : InIV (fpow ru 3) iv_ru_3 :=
    inIV_pow_nonneg 3 hru (by decide) (by decide) (by decide)
  have hu_c_g : InIV (cfUc r2 r7 ⊠ fpow ru 3) iv_u_c_g :=
    inIV_mul_nonneg hu_c hru_3 (by decide) (by decide) (by decide) (by decide)
  have hbeta_m1 := inIV_sub hbeta h1 (K := iv_beta_m1) (by decide) (by decide)
  have htail_br := inIV_add hbeta_m1 hu_c_g (K := iv_tail_br) (by decide) (by decide)
  have hItail_pref := inIV_mul_nonneg (inIV_const (mkQ 34 37)) hI3 (K := iv_I_tail_pref) (by decide) (by decide) (by decide) (by decide)
  have hI_tail : InIV (cfItail r2 r7 ru) iv_I_tail :=
    inIV_mul_nonneg hItail_pref htail_br (by decide) (by decide) (by decide) (by decide)
  -- Total I₊ and c_cf
  have hI_tm := inIV_add hI_tri hI_mid (K := iv_I_tri_mid) (by decide) (by decide)
  have hI_plus : InIV (cfIplus r2 r7 ru) iv_I_plus :=
    inIV_add hI_tm hI_tail (by decide) (by decide)
  have hc_num := inIV_add hY hI_plus (K := iv_c_num) (by decide) (by decide)
  have hc_den := inIV_add h1 hY (K := iv_c_den) (by decide) (by decide)
  have hc_cf : InIV (cfC r2 r7 ru) iv_c_cf :=
    inIV_div_pos hc_num hc_den (by decide) (by decide) (by decide) (by decide) (by decide)
  -- 7 * β > 20/17
  have h7beta : InIV (fofNat 7 ⊠ cfBeta r2 r7)
      ⟨mkQ 77951503 62500000, mkQ 1247234863 1000000000⟩ :=
    inIV_mul_nonneg h7 hbeta (by decide) (by decide) (by decide) (by decide)
  exact ⟨
    inIV_pos hI3 (by decide),
    inIV_pos hbeta (by decide),
    inIV_lt_const hbeta (by decide),
    inIV_const_lt h7beta (by decide),
    inIV_lt_const hc_cf (by decide)
  ⟩

end OrderedFieldTheory

/-- Sanity check: `Rat` implements `OrderedField`, confirming the typeclass is consistent. -/
instance : OrderedField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  le := (· ≤ ·)
  lt := (· < ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := fun a => by rw [Rat.add_comm]; exact Rat.neg_add_cancel a
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  zero_lt_one := by decide
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  le_antisymm := Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_ge := fun a b => by
    constructor
    · intro h
      refine ⟨Rat.le_of_lt h, ?_⟩
      intro hba
      exact Rat.not_le.mpr h hba
    · intro ⟨hab, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun hab c => by rw [Rat.add_comm c, Rat.add_comm c]; exact Rat.add_le_add_right.mpr hab
  mul_nonneg := Rat.mul_nonneg

end SymmetricNash

