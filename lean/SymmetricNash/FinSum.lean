/-
SymmetricNash/FinSum.lean — Finite sums over `Fin n → Rat` with zero Mathlib dependencies.
Provides linearity, monotonicity, double-sum exchange, Cauchy–Schwarz, and weighted-average bounds.
-/
import Std.Tactic

namespace SymmetricNash

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` over `Fin n → Rat`. -/
def fsum : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_const (n : Nat) (c : Rat) : fsum n (fun _ => c) = (n : Rat) * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    grind

theorem fsum_add (n : Nat) (f g : Fin n → Rat) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fsum_sub (n : Nat) (f g : Fin n → Rat) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fsum_neg (n : Nat) (f : Fin n → Rat) :
    fsum n (fun i => -f i) = -fsum n f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc)]
    grind

theorem fsum_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc)]
    grind

theorem fsum_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum, ih (fun i => f i.castSucc)]
    grind

theorem fsum_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last n)]

theorem fsum_le (n : Nat) (f g : Fin n → Rat) (h : ∀ i, f i ≤ g i) :
    fsum n f ≤ fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    grind

theorem fsum_nonneg (n : Nat) (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ fsum n f := by
  have := fsum_le n (fun _ => 0) f h
  simpa only [fsum_zero] using this

theorem fsum_lt_of_le_of_exists_lt (n : Nat) (f g : Fin n → Rat)
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    fsum n f < fsum n g := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := hlt
    exact Fin.elim0 i
  | succ n ih =>
    simp only [fsum]
    obtain ⟨i, hi⟩ := hlt
    by_cases hlast : i = Fin.last n
    · subst hlast
      have h1 := fsum_le n (fun j => f j.castSucc) (fun j => g j.castSucc) (fun j => hle j.castSucc)
      grind
    · have hlt_val : i.val < n := by
        have h1 := i.isLt
        have h2 : i.val ≠ n := fun hv => hlast (Fin.ext hv)
        omega
      let j : Fin n := ⟨i.val, hlt_val⟩
      have hj : j.castSucc = i := Fin.ext rfl
      have h1 := ih (fun k => f k.castSucc) (fun k => g k.castSucc)
        (fun k => hle k.castSucc) ⟨j, by simpa [hj] using hi⟩
      have h2 := hle (Fin.last n)
      grind

theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → Rat) :
    fsum m (fun i => fsum n (fun j => f i j)) = fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum, fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← fsum_add]

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < (1 : Rat) / a := by
  apply Classical.byContradiction
  intro h
  have hle : 0 ≤ -((1 : Rat) / a) := by grind
  have hmul := Rat.mul_nonneg (show 0 ≤ a by grind) hle
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv := rat_inv_pos hb
  have := Rat.mul_nonneg ha (show 0 ≤ (1 : Rat) / b by grind)
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hinv := rat_inv_pos hb
  have := Rat.mul_pos ha hinv
  grind

theorem rat_div_le_div_of_le {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  have := rat_div_nonneg (show 0 ≤ b - a by grind) hc
  grind

/-- Exact algebraic Cauchy–Schwarz inequality over `Rat`:
`(∑ a_i b_i)^2 ≤ (∑ a_i^2) (∑ b_i^2)`. -/
theorem cauchy_schwarz (n : Nat) (a b : Fin n → Rat) :
    (fsum n (fun i => a i * b i)) * (fsum n (fun i => a i * b i)) ≤
      (fsum n (fun i => a i * a i)) * (fsum n (fun i => b i * b i)) := by
  -- Prove via Lagrange's identity: 2 * ((∑ a^2)(∑ b^2) - (∑ ab)^2) = ∑_i ∑_j (a_i b_j - a_j b_i)^2 ≥ 0.
  have hnonneg :
      0 ≤ fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
    apply fsum_nonneg; intro i
    apply fsum_nonneg; intro j
    exact sq_nonneg _
  have hid :
      fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * ((fsum n (fun i => a i * a i)) * (fsum n (fun i => b i * b i)) -
           (fsum n (fun i => a i * b i)) * (fsum n (fun i => a i * b i))) := by
    have hexp : ∀ i j,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        (a i * a i) * (b j * b j) + (b i * b i) * (a j * a j) - 2 * ((a i * b i) * (a j * b j)) := by
      intro i j; grind
    calc
      fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i)))
        = fsum n (fun i => fsum n (fun j =>
            ((a i * a i) * (b j * b j) + (b i * b i) * (a j * a j)) -
            2 * ((a i * b i) * (a j * b j)))) := by
          apply fsum_congr; intro i; apply fsum_congr; intro j; exact hexp i j
      _ = fsum n (fun i =>
            fsum n (fun j => (a i * a i) * (b j * b j)) +
            fsum n (fun j => (b i * b i) * (a j * a j)) -
            fsum n (fun j => 2 * ((a i * b i) * (a j * b j)))) := by
          apply fsum_congr; intro i
          rw [fsum_sub, fsum_add]
      _ = fsum n (fun i =>
            (a i * a i) * fsum n (fun j => b j * b j) +
            (b i * b i) * fsum n (fun j => a j * a j) -
            (2 * (a i * b i)) * fsum n (fun j => a j * b j)) := by
          apply fsum_congr; intro i
          rw [fsum_mul_left, fsum_mul_left]
          have h3 : fsum n (fun j => 2 * ((a i * b i) * (a j * b j))) =
                    (2 * (a i * b i)) * fsum n (fun j => a j * b j) := by
            rw [← fsum_mul_left]
            apply fsum_congr; intro j; grind
          rw [h3]
      _ = fsum n (fun i => (a i * a i) * fsum n (fun j => b j * b j)) +
          fsum n (fun i => (b i * b i) * fsum n (fun j => a j * a j)) -
          fsum n (fun i => (2 * (a i * b i)) * fsum n (fun j => a j * b j)) := by
          rw [fsum_sub, fsum_add]
      _ = (fsum n (fun i => a i * a i)) * (fsum n (fun j => b j * b j)) +
          (fsum n (fun i => b i * b i)) * (fsum n (fun j => a j * a j)) -
          (2 * fsum n (fun i => a i * b i)) * (fsum n (fun j => a j * b j)) := by
          rw [fsum_mul_right, fsum_mul_right, fsum_mul_right, fsum_mul_left]
      _ = 2 * ((fsum n (fun i => a i * a i)) * (fsum n (fun i => b i * b i)) -
               (fsum n (fun i => a i * b i)) * (fsum n (fun i => a i * b i))) := by
          grind
  grind

/-- Special case of Cauchy–Schwarz: `(∑ x_i)^2 ≤ n * ∑ x_i^2`. -/
theorem sq_fsum_le_mul_fsum_sq (n : Nat) (x : Fin n → Rat) :
    (fsum n x) * (fsum n x) ≤ (n : Rat) * fsum n (fun i => x i * x i) := by
  have h := cauchy_schwarz n (fun _ => (1 : Rat)) x
  have h1 : fsum n (fun i => (1 : Rat) * x i) = fsum n x := by
    apply fsum_congr; intro i; grind
  have h2 : fsum n (fun _ => (1 : Rat) * (1 : Rat)) = (n : Rat) := by
    have := fsum_const n (1 : Rat)
    grind
  rw [h1, h2] at h
  exact h

/-- Weighted-average lower bound: if `w_i ≥ 0`, `∑ w_i = W`, and `m ≤ x_i` for all `i`,
then `W * m ≤ ∑ w_i x_i`. -/
theorem weighted_sum_ge_mul_min (n : Nat) (w x : Fin n → Rat) (m : Rat)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, m ≤ x i) :
    (fsum n w) * m ≤ fsum n (fun i => w i * x i) := by
  rw [← fsum_mul_right]
  apply fsum_le
  intro i
  have hwi := hw i
  have hmi := hm i
  have := Rat.mul_nonneg hwi (show 0 ≤ x i - m by grind)
  grind

/-- Discrete probability simplex `Δ_n` over `Rat`. -/
structure Simplex (n : Nat) where
  val : Fin n → Rat
  nonneg : ∀ i, 0 ≤ val i
  sum_eq_one : fsum n val = 1

end SymmetricNash
