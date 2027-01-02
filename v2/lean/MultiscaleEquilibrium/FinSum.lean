/-
MultiscaleEquilibrium/FinSum.lean — Finite sums, Cauchy–Schwarz, positive parts,
and basic rational inequalities with zero Mathlib dependencies.
-/
import Std.Tactic

namespace MultiscaleEquilibrium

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
  rw [fsum_zero] at this
  exact this

theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → Rat) :
    fsum m (fun i => fsum n (fun j => f i j)) =
    fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← fsum_add]

theorem fsum_single (n : Nat) (k : Fin n) (c : Rat) :
    fsum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [fsum]
    cases k using Fin.lastCases with
    | last =>
      have h0 : fsum n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [fsum_congr n _ (fun _ => 0)]
        · exact fsum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at this
            omega
          simp [hne]
      rw [h0]
      simp only [ite_true]
      grind
    | cast j =>
      have hlast : Fin.last n ≠ j.castSucc := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hstep : fsum n (fun i : Fin n => if i.castSucc = j.castSucc then c else 0) = c := by
        rw [fsum_congr n _ (fun i => if i = j then c else 0)]
        · exact ih j
        · intro i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.castSucc ≠ j.castSucc := by
              intro heq; apply hij; exact Fin.ext (by simpa using congrArg Fin.val heq)
            simp [hij, hne]
      rw [hstep, ite_eq_right (fun h => absurd h hlast)]
      grind

/-- Reindexing a finite sum along a bijection on `Fin n`. -/
theorem fsum_reindex (n : Nat) (σ σInv : Fin n → Fin n)
    (hL : ∀ i, σInv (σ i) = i) (hR : ∀ j, σ (σInv j) = j)
    (f : Fin n → Rat) :
    fsum n (fun i => f (σ i)) = fsum n f := by
  have h1 : fsum n (fun i => f (σ i)) =
      fsum n (fun i => fsum n (fun j => if j = σ i then f j else 0)) := by
    apply fsum_congr
    intro i
    symm
    refine Eq.trans ?_ (fsum_single n (σ i) (f (σ i)))
    apply fsum_congr
    intro j
    by_cases h : j = σ i
    · subst h; simp
    · simp [h]
  rw [h1, fsum_swap]
  apply fsum_congr
  intro j
  refine Eq.trans ?_ (fsum_single n (σInv j) (f j))
  apply fsum_congr
  intro i
  split <;> split
  · rfl
  · rename_i h1 h2; exact absurd (by rw [h1, hL]) h2
  · rename_i h1 h2; exact absurd (by rw [h2, hR]) h1
  · rfl

/-- Congruence of `fsum` across equal lengths `m = n`. -/
theorem fsum_cast {m n : Nat} (h : m = n) (f : Fin m → Rat) (g : Fin n → Rat)
    (hfg : ∀ (i : Nat) (hm : i < m) (hn : i < n), f ⟨i, hm⟩ = g ⟨i, hn⟩) :
    fsum m f = fsum n g := by
  subst h
  apply fsum_congr
  intro i
  exact hfg i.val i.isLt i.isLt

/-- Splitting `fsum (m + k)` into `fsum m` + `fsum k`. -/
theorem fsum_add_split (m k : Nat) (g : Fin (m + k) → Rat) :
    fsum (m + k) g =
    fsum m (fun i => g ⟨i.val, by omega⟩) +
    fsum k (fun r => g ⟨m + r.val, by omega⟩) := by
  induction k with
  | zero =>
    have h0 : fsum (m + 0) g = fsum m (fun i => g ⟨i.val, by omega⟩) :=
      fsum_cast (Nat.add_zero m) g _ (fun i hm hn => by rfl)
    rw [h0]
    simp only [fsum]
    grind
  | succ k ih =>
    change fsum (m + k) (fun i => g i.castSucc) + g (Fin.last (m + k)) =
      fsum m (fun i => g ⟨i.val, by omega⟩) +
      (fsum k (fun r => g ⟨m + r.val, by omega⟩) + g ⟨m + k, by omega⟩)
    rw [ih (fun i => g i.castSucc)]
    exact Rat.add_assoc _ _ _

/-- Splitting a sum over `Fin (a * b)` into a double sum over `Fin a` and `Fin b`. -/
theorem fsum_mul_split (a b : Nat) (f : Fin (a * b) → Rat) :
    fsum (a * b) f =
    fsum a (fun q => fsum b (fun r => f ⟨q.val * b + r.val, by
      have h1 : (q.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b q.isLt
      have h2 : (q.val + 1) * b = q.val * b + b := Nat.succ_mul q.val b
      have hr := r.isLt
      omega⟩)) := by
  induction a with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    rw [fsum_cast h0 f (fun _ => 0) (fun i hm hn => absurd hn (Nat.not_lt_zero i))]
    rfl
  | succ a ih =>
    rw [fsum_cast (Nat.succ_mul a b) f
      (fun i : Fin (a * b + b) => f ⟨i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩)
      (fun _ _ _ => rfl)]
    rw [fsum_add_split (a * b) b]
    simp only [fsum]
    rw [ih (fun i => f ⟨i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩)]
    rfl

/-- Absolute value on `Rat`. -/
def rabs (x : Rat) : Rat := if x < 0 then -x else x

theorem rabs_nonneg (x : Rat) : 0 ≤ rabs x := by
  unfold rabs; split <;> grind

theorem rabs_neg (x : Rat) : rabs (-x) = rabs x := by
  unfold rabs; split <;> split <;> grind

theorem le_rabs (x : Rat) : x ≤ rabs x := by
  unfold rabs; split <;> grind

theorem neg_le_rabs (x : Rat) : -x ≤ rabs x := by
  unfold rabs; split <;> grind

theorem rabs_of_nonneg {x : Rat} (h : 0 ≤ x) : rabs x = x := by
  unfold rabs; split <;> grind

theorem rabs_add (x y : Rat) : rabs (x + y) ≤ rabs x + rabs y := by
  unfold rabs; split <;> split <;> split <;> grind

theorem rabs_mul (x y : Rat) : rabs (x * y) = rabs x * rabs y := by
  unfold rabs
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · have hxy : ¬ (x * y < 0) := by
      have h1 : 0 < -x := by grind
      have h2 : 0 < -y := by grind
      have h3 : 0 ≤ (-x) * (-y) := Rat.mul_nonneg (by grind) (by grind)
      have h4 : (-x) * (-y) = x * y := by grind
      grind
    simp [hx, hy, hxy]; grind
  · by_cases hy0 : y = 0
    · subst hy0; simp [hx]
    · have hxy : x * y < 0 := by
        have h1 : 0 < -x := by grind
        have h2 : 0 < y := by grind
        have h3 : 0 < (-x) * y := Rat.mul_pos h1 h2
        have h4 : (-x) * y = -(x * y) := by grind
        grind
      simp [hx, hy, hxy]; grind
  · by_cases hx0 : x = 0
    · subst hx0; simp [hy]
    · have hxy : x * y < 0 := by
        have h1 : 0 < x := by grind
        have h2 : 0 < -y := by grind
        have h3 : 0 < x * (-y) := Rat.mul_pos h1 h2
        have h4 : x * (-y) = -(x * y) := by grind
        grind
      simp [hx, hy, hxy]; grind
  · have hxy : ¬ (x * y < 0) := by
      have h3 : 0 ≤ x * y := Rat.mul_nonneg (by grind) (by grind)
      grind
    simp [hx, hy, hxy]

theorem rabs_sq (x : Rat) : rabs x * rabs x = x * x := by
  unfold rabs; split <;> grind

theorem rabs_fsum_le (n : Nat) (f : Fin n → Rat) :
    rabs (fsum n f) ≤ fsum n (fun i => rabs (f i)) := by
  induction n with
  | zero => simp [fsum, rabs]
  | succ n ih =>
    simp only [fsum]
    have h1 := rabs_add (fsum n (fun i => f i.castSucc)) (f (Fin.last n))
    have h2 := ih (fun i => f i.castSucc)
    grind

/-- Positive part `max(x, 0)`. -/
def posPart (x : Rat) : Rat := if 0 < x then x else 0

theorem posPart_nonneg (x : Rat) : 0 ≤ posPart x := by
  unfold posPart; split <;> grind

theorem le_posPart (x : Rat) : x ≤ posPart x := by
  unfold posPart; split <;> grind

theorem posPart_le_rabs (x : Rat) : posPart x ≤ rabs x := by
  unfold posPart rabs; split <;> split <;> grind

theorem mul_le_posPart_mul {x y M : Rat} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    x * y ≤ posPart x * M := by
  unfold posPart
  split
  · rename_i hx
    have h1 : 0 ≤ x * (M - y) := Rat.mul_nonneg (by grind) (by grind)
    grind
  · rename_i hx
    have h1 : 0 ≤ (-x) * y := Rat.mul_nonneg (by grind) hy0
    grind

/-- Nonnegativity of square over `Rat`. -/
theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h1 : 0 ≤ (-x) * (-x) := Rat.mul_nonneg (by grind) (by grind)
    grind

/-- Elementary AM-GM / quadratic inequality `2 * a * b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Rat) : 2 * a * b ≤ a * a + b * b := by
  have h := sq_nonneg (a - b)
  grind

/-- `(a - b)^2 ≤ 2 * (a^2 + b^2)`. -/
theorem sub_sq_le_two_sum_sq (a b : Rat) : (a - b) * (a - b) ≤ 2 * (a * a + b * b) := by
  have h := sq_nonneg (a + b)
  grind

/-- Finite Cauchy–Schwarz inequality over `Rat`:
    `(∑ a_i b_i)^2 ≤ (∑ a_i^2) * (∑ b_i^2)`. -/
theorem fsum_cauchy_schwarz (n : Nat) (a b : Fin n → Rat) :
    (fsum n (fun i => a i * b i)) * (fsum n (fun i => a i * b i)) ≤
    (fsum n (fun i => a i * a i)) * (fsum n (fun i => b i * b i)) := by
  have hnonneg :
      0 ≤ fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
    apply fsum_nonneg
    intro i
    apply fsum_nonneg
    intro j
    exact sq_nonneg _
  have hexpand :
      fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * ((fsum n (fun i => a i * a i)) * (fsum n (fun j => b j * b j)) -
           (fsum n (fun i => a i * b i)) * (fsum n (fun j => a j * b j))) := by
    have hpt : ∀ i j,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
        2 * ((a i * b i) * (a j * b j)) := by
      intro i j; grind
    have h0 : fsum n (fun i => fsum n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        fsum n (fun i => fsum n (fun j =>
          ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
          2 * ((a i * b i) * (a j * b j)))) := by
      apply fsum_congr; intro i; apply fsum_congr; intro j; exact hpt i j
    rw [h0]
    have h1 : ∀ i,
        fsum n (fun j =>
          ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
          2 * ((a i * b i) * (a j * b j))) =
        (a i * a i) * fsum n (fun j => b j * b j) +
        (b i * b i) * fsum n (fun j => a j * a j) -
        2 * ((a i * b i) * fsum n (fun j => a j * b j)) := by
      intro i
      rw [fsum_sub, fsum_add, fsum_mul_left, fsum_mul_right, fsum_mul_left, fsum_mul_left]
      grind
    rw [fsum_congr n _ _ h1]
    rw [fsum_sub, fsum_add, fsum_mul_right, fsum_mul_right, fsum_mul_left, fsum_mul_right]
    grind
  grind

/-- Telescoping sum `∑_{j=0}^{K-1} (h (j+1) - h j) = h K - h 0`. -/
theorem fsum_telescope (K : Nat) (h : Nat → Rat) :
    fsum K (fun j => h (j.val + 1) - h j.val) = h K - h 0 := by
  induction K with
  | zero => simp only [fsum]; grind
  | succ K ih =>
    simp only [fsum, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    grind

/-- Weighted average bound: if `w_i ≥ 0`, `∑ w_i = 1`, and `r ≤ x_i`, then `r ≤ ∑ w_i x_i`. -/
theorem le_weighted_fsum (n : Nat) (w x : Fin n → Rat) (r : Rat)
    (hw : ∀ i, 0 ≤ w i) (hsum : fsum n w = 1) (hr : ∀ i, r ≤ x i) :
    r ≤ fsum n (fun i => w i * x i) := by
  have h1 : fsum n (fun i => w i * r) ≤ fsum n (fun i => w i * x i) := by
    apply fsum_le
    intro i
    have := Rat.mul_nonneg (hw i) (show 0 ≤ x i - r by grind)
    grind
  rw [fsum_mul_right, hsum] at h1
  grind

/-- Minimum element of a nonempty `Fin n → Rat`. -/
def fmin : (n : Nat) → (0 < n) → (Fin n → Rat) → Rat
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, f => f ⟨0, by omega⟩
  | n + 2, _, f => min (fmin (n + 1) (by omega) (fun i => f i.castSucc)) (f (Fin.last (n + 1)))

/-- Index achieving `fmin` on a nonempty `Fin n → Rat`. -/
def fargmin : (n : Nat) → (0 < n) → (Fin n → Rat) → Fin n
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, by omega⟩
  | n + 2, _, f =>
    let idx := fargmin (n + 1) (by omega) (fun i => f i.castSucc)
    if f idx.castSucc ≤ f (Fin.last (n + 1)) then idx.castSucc else Fin.last (n + 1)

theorem fargmin_le (n : Nat) (hn : 0 < n) (f : Fin n → Rat) :
    ∀ i : Fin n, f (fargmin n hn f) ≤ f i := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      intro i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp only [fargmin]
      grind
    | succ k =>
      intro i
      simp only [fargmin]
      have hih := ih (by omega) (fun j => f j.castSucc)
      split
      · rename_i hle
        cases i using Fin.lastCases with
        | last => exact hle
        | cast j => exact hih j
      · rename_i hgt
        cases i using Fin.lastCases with
        | last => grind
        | cast j =>
          have h1 := hih j
          grind

/-- Maximum value of a nonempty `Fin n → Rat`. -/
def fmax : (n : Nat) → (0 < n) → (Fin n → Rat) → Rat
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, f => f ⟨0, by omega⟩
  | n + 2, _, f => max (fmax (n + 1) (by omega) (fun i => f i.castSucc)) (f (Fin.last (n + 1)))

/-- Index achieving `fmax` (first maximizer, matching deterministic tie-breaking). -/
def fargmax : (n : Nat) → (0 < n) → (Fin n → Rat) → Fin n
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, by omega⟩
  | n + 2, _, f =>
    let idx := fargmax (n + 1) (by omega) (fun i => f i.castSucc)
    if f idx.castSucc < f (Fin.last (n + 1)) then Fin.last (n + 1) else idx.castSucc

theorem le_fargmax (n : Nat) (hn : 0 < n) (f : Fin n → Rat) :
    ∀ i : Fin n, f i ≤ f (fargmax n hn f) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      intro i
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp only [fargmax]
      grind
    | succ k =>
      intro i
      simp only [fargmax]
      have hih := ih (by omega) (fun j => f j.castSucc)
      split
      · rename_i hlt
        cases i using Fin.lastCases with
        | last => grind
        | cast j =>
          have h1 := hih j
          grind
      · rename_i hge
        cases i using Fin.lastCases with
        | last => grind
        | cast j => exact hih j

end MultiscaleEquilibrium
