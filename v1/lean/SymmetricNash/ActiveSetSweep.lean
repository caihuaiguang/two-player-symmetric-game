/-
SymmetricNash/ActiveSetSweep.lean — Exact-Rational Parametric Active-Set Sweep.

Constructively computes the exact piecewise-affine optimal smoothed trajectory
  u(t) = argmax_{w ∈ Δ_n} (⟨α - t β, w⟩ - (1/2) ‖w‖_2^2)
       = Proj_{Δ_n}(α - t β)
for t ∈ [0, 1] over `Rat`, with:
  1. Unified exact rational 1D piecewise-linear root solver (`solvePL`) handling
     both initial simplex projection at t = 0 (`projectSimplex`) and right-derivative
     KKT computation at arbitrary degenerate breakpoints (`solveRightDeriv`).
  2. Strict slope increase `σ_next > σ` and strict 3-state potential decrease
     `Ψ_next < Ψ` at every interior breakpoint `t_next < 1`, certifying termination
     in at most `2 * n - 1` affine segments under arbitrary simultaneous leaves,
     entries, boundary bounces, and slope ties.
  3. Exact partition refinement utilities (`clipSegs`, `mergeSegs`) preserving
     `Covers`, `SegValid`, and all segment-additive integrals.

Pure Lean 4 stdlib only (no Mathlib, no `sorry`, no `native_decide`).
-/
import SymmetricNash.FinSum
import SymmetricNash.PolyProfileCert

namespace SymmetricNash
open PolyProfileCert

/-! ## Section 1: Finite Helpers, Sorting, and Unified 1D Piecewise-Linear Root Solver -/

/-- Exact `Nat` sum over `Fin n`. -/
def natFinSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => natFinSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem natFinSum_le (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    natFinSum n f ≤ natFinSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [natFinSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem natFinSum_lt (n : Nat) (f g : Fin n → Nat)
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    natFinSum n f < natFinSum n g := by
  induction n with
  | zero => rcases hlt with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [natFinSum]
    rcases hlt with ⟨i, hi⟩
    by_cases him : i.val < m
    · have h1 := ih (fun j => f j.castSucc) (fun j => g j.castSucc)
        (fun j => hle j.castSucc) ⟨⟨i.val, him⟩, by simpa using hi⟩
      have h2 := hle ⟨m, Nat.lt_succ_self m⟩
      omega
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp; omega
      subst hieq
      have h1 := natFinSum_le m (fun j => f j.castSucc) (fun j => g j.castSucc)
        (fun j => hle j.castSucc)
      omega

theorem natFinSum_pos_of_exists (n : Nat) (f : Fin n → Nat) (h : ∃ i, 0 < f i) :
    0 < natFinSum n f := by
  have h0 : ∀ m, natFinSum m (fun _ => 0) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp [natFinSum, ih]
  rw [← h0 n]
  exact natFinSum_lt n (fun _ => 0) f (fun _ => Nat.zero_le _) h

theorem natFinSum_le_two_mul_sub_one (n : Nat) (f : Fin n → Nat)
    (h2 : ∀ i, f i ≤ 2) (h1 : ∃ i, f i ≤ 1) :
    natFinSum n f ≤ 2 * n - 1 := by
  have hle_const : ∀ m (g : Fin m → Nat), (∀ j, g j ≤ 2) → natFinSum m g ≤ 2 * m := by
    intro m g hg
    induction m with
    | zero => simp [natFinSum]
    | succ k ih =>
      simp only [natFinSum]
      have h1' := ih (fun j => g j.castSucc) (fun j => hg j.castSucc)
      have h2' := hg ⟨k, Nat.lt_succ_self k⟩
      omega
  induction n with
  | zero => rcases h1 with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    simp only [natFinSum]
    rcases h1 with ⟨i, hi⟩
    by_cases him : i.val < m
    · have hm_pos : 0 < m := by omega
      have hleft := ih (fun j => f j.castSucc) (fun j => h2 j.castSucc)
        ⟨⟨i.val, him⟩, by simpa using hi⟩
      have hright := h2 ⟨m, Nat.lt_succ_self m⟩
      omega
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp; omega
      subst hieq
      have hleft := hle_const m (fun j => f j.castSucc) (fun j => h2 j.castSucc)
      omega

/-- Minimum of `init` and all `f i` for `i : Fin n`. -/
def minFinVal : (n : Nat) → (Fin n → Rat) → Rat → Rat
  | 0, _, init => init
  | n + 1, f, init => min (minFinVal n (fun i => f i.castSucc) init) (f ⟨n, Nat.lt_succ_self n⟩)

theorem minFinVal_le_init (n : Nat) (f : Fin n → Rat) (init : Rat) :
    minFinVal n f init ≤ init := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [minFinVal]
    have h1 := ih (fun i => f i.castSucc)
    grind

theorem minFinVal_le (n : Nat) (f : Fin n → Rat) (init : Rat) (i : Fin n) :
    minFinVal n f init ≤ f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [minFinVal]
    by_cases him : i.val < m
    · have h1 := ih (fun j => f j.castSucc) ⟨i.val, him⟩
      have heq : (⟨i.val, him⟩ : Fin m).castSucc = i := by apply Fin.ext; rfl
      rw [heq] at h1
      grind
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; dsimp; omega
      subst hieq
      grind

theorem lt_minFinVal (n : Nat) (f : Fin n → Rat) (init a : Rat)
    (hinit : a < init) (hf : ∀ i, a < f i) :
    a < minFinVal n f init := by
  induction n with
  | zero => exact hinit
  | succ m ih =>
    simp only [minFinVal]
    have h1 := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    have h2 := hf ⟨m, Nat.lt_succ_self m⟩
    grind

theorem minFinVal_eq_or_exists (n : Nat) (f : Fin n → Rat) (init : Rat) :
    minFinVal n f init = init ∨ ∃ i : Fin n, minFinVal n f init = f i := by
  induction n with
  | zero => exact Or.inl rfl
  | succ m ih =>
    simp only [minFinVal]
    by_cases hcmp : minFinVal m (fun j => f j.castSucc) init ≤ f ⟨m, Nat.lt_succ_self m⟩
    · have hmin : min (minFinVal m (fun j => f j.castSucc) init) (f ⟨m, Nat.lt_succ_self m⟩) =
          minFinVal m (fun j => f j.castSucc) init := by grind
      rw [hmin]
      rcases ih (fun j => f j.castSucc) with h0 | ⟨j, hj⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j.castSucc, hj⟩
    · have hmin : min (minFinVal m (fun j => f j.castSucc) init) (f ⟨m, Nat.lt_succ_self m⟩) =
          f ⟨m, Nat.lt_succ_self m⟩ := by grind
      rw [hmin]
      exact Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, rfl⟩

/-- Maximum of `init` and all `f i` for `i : Fin n`. -/
def maxFinVal : (n : Nat) → (Fin n → Rat) → Rat → Rat
  | 0, _, init => init
  | n + 1, f, init => max (maxFinVal n (fun i => f i.castSucc) init) (f ⟨n, Nat.lt_succ_self n⟩)

theorem init_le_maxFinVal (n : Nat) (f : Fin n → Rat) (init : Rat) :
    init ≤ maxFinVal n f init := by
  induction n with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [maxFinVal]
    have h1 := ih (fun i => f i.castSucc)
    grind

theorem le_maxFinVal (n : Nat) (f : Fin n → Rat) (init : Rat) (i : Fin n) :
    f i ≤ maxFinVal n f init := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [maxFinVal]
    by_cases him : i.val < m
    · have h1 := ih (fun j => f j.castSucc) ⟨i.val, him⟩
      have heq : (⟨i.val, him⟩ : Fin m).castSucc = i := by apply Fin.ext; rfl
      rw [heq] at h1
      grind
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; dsimp; omega
      subst hieq
      grind

/-- Collect all values of `f : Fin n → Rat` into a `List Rat`. -/
def finList : (n : Nat) → (Fin n → Rat) → List Rat
  | 0, _ => []
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ :: finList n (fun i => f i.castSucc)

theorem mem_finList (n : Nat) (f : Fin n → Rat) (i : Fin n) :
    f i ∈ finList n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [finList]
    by_cases him : i.val < m
    · have h1 := ih (fun j => f j.castSucc) ⟨i.val, him⟩
      have heq : (⟨i.val, him⟩ : Fin m).castSucc = i := by apply Fin.ext; rfl
      rw [heq] at h1
      exact List.mem_cons_of_mem _ h1
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := by apply Fin.ext; dsimp; omega
      subst hieq
      exact List.mem_cons_self ..

/-- Ascending sortedness predicate on `List Rat`. -/
inductive SortedAsc : List Rat → Prop
  | nil : SortedAsc []
  | single (x : Rat) : SortedAsc [x]
  | cons {x y : Rat} {xs : List Rat} : x ≤ y → SortedAsc (y :: xs) → SortedAsc (x :: y :: xs)

theorem SortedAsc.head_le_mem {x : Rat} {xs : List Rat} (hs : SortedAsc (x :: xs)) :
    ∀ z ∈ x :: xs, x ≤ z := by
  induction xs generalizing x with
  | nil =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz; exact Rat.le_refl
  | cons y ys ih =>
    cases hs with
    | cons hxy hrest =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact Rat.le_refl
      · have hyz := ih hrest z hmem
        grind

/-- Insertion into an ascending sorted list of rationals. -/
def insertSorted (x : Rat) : List Rat → List Rat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Insertion sort into ascending order. -/
def sortAsc : List Rat → List Rat
  | [] => []
  | x :: xs => insertSorted x (sortAsc xs)

theorem mem_insertSorted (x z : Rat) (xs : List Rat) :
    z ∈ insertSorted x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte, List.mem_cons]
    · simp only [hxy, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_sortAsc (z : Rat) (xs : List Rat) :
    z ∈ sortAsc xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortAsc]
  | cons x rest ih =>
    simp only [sortAsc, mem_insertSorted, List.mem_cons, ih]

theorem sortedAsc_insertSorted (x : Rat) (xs : List Rat) (hs : SortedAsc xs) :
    SortedAsc (insertSorted x xs) := by
  induction xs with
  | nil => exact SortedAsc.single x
  | cons y ys ih =>
    simp only [insertSorted]
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte]
      exact SortedAsc.cons hxy hs
    · simp only [hxy, ↓reduceIte]
      cases hs with
      | single _ =>
        simp only [insertSorted]
        exact SortedAsc.cons (by grind) (SortedAsc.single x)
      | @cons _ z zs hyz hrest =>
        have hsub := ih hrest
        simp only [insertSorted] at hsub ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hsub ⊢
          exact SortedAsc.cons (by grind) hsub
        · simp only [hxz, ↓reduceIte] at hsub ⊢
          exact SortedAsc.cons hyz hsub

theorem sortedAsc_sortAsc (xs : List Rat) : SortedAsc (sortAsc xs) := by
  induction xs with
  | nil => exact SortedAsc.nil
  | cons x rest ih => exact sortedAsc_insertSorted x (sortAsc rest) ih

/-- Unified piecewise-linear objective:
  `plEval n a inS inT C x = ∑_{i ∈ S} (a_i - x) + ∑_{j ∈ T} max(0, a_j - x) - C`. -/
def plEval (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C x : Rat) : Rat :=
  fsum n (fun i =>
    (if inS i then a i - x else 0) + (if inT i then max 0 (a i - x) else 0)) - C

theorem plEval_antitone (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C x y : Rat)
    (hxy : x ≤ y) :
    plEval n a inS inT C y ≤ plEval n a inS inT C x := by
  unfold plEval
  have hsum : fsum n (fun i =>
      (if inS i then a i - y else 0) + (if inT i then max 0 (a i - y) else 0)) ≤
      fsum n (fun i =>
      (if inS i then a i - x else 0) + (if inT i then max 0 (a i - x) else 0)) := by
    apply fsum_le; intro i
    cases inS i <;> cases inT i <;> dsimp <;> grind
  grind

/-- If no kink `a i` (for `inT i = true`) lies strictly inside `(u, v)`, then `plEval`
is exact affine on `[u, v]`: `plEval x = c0 - c1 * x`. -/
theorem plEval_affine_on_gap (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool)
    (C u v : Rat) (hgap : ∀ i, inT i = true → a i ≤ u ∨ v ≤ a i) :
    ∃ c0 c1 : Rat, ∀ x, u ≤ x → x ≤ v → plEval n a inS inT C x = c0 - c1 * x := by
  refine ⟨fsum n (fun i =>
      (if inS i then a i else 0) + (if inT i && decide (v ≤ a i) then a i else 0)) - C,
    fsum n (fun i =>
      (if inS i then (1 : Rat) else 0) + (if inT i && decide (v ≤ a i) then (1 : Rat) else 0)), ?_⟩
  intro x hux hxv
  unfold plEval
  have hscale : fsum n (fun i =>
      (if inS i then (1 : Rat) else 0) + (if inT i && decide (v ≤ a i) then (1 : Rat) else 0)) * x =
      fsum n (fun i =>
        ((if inS i then (1 : Rat) else 0) + (if inT i && decide (v ≤ a i) then (1 : Rat) else 0)) * x) :=
    (fsum_mul_right n _ x).symm
  have hdiff : fsum n (fun i =>
      (if inS i then a i - x else 0) + (if inT i then max 0 (a i - x) else 0)) =
      fsum n (fun i =>
        (if inS i then a i else 0) + (if inT i && decide (v ≤ a i) then a i else 0)) -
      fsum n (fun i =>
        ((if inS i then (1 : Rat) else 0) + (if inT i && decide (v ≤ a i) then (1 : Rat) else 0)) * x) := by
    rw [← fsum_sub]
    apply fsum_congr; intro i
    cases hTi : inT i
    · cases inS i <;> simp <;> grind
    · have hg := hgap i hTi
      by_cases hva : v ≤ a i
      · have hax : 0 ≤ a i - x := by grind
        cases inS i <;> simp [hva] <;> grind
      · have hau : a i ≤ u := by
          rcases hg with h1 | h2
          · exact h1
          · exact absurd h2 hva
        have hax : a i - x ≤ 0 := by grind
        cases inS i <;> simp [hva] <;> grind
  rw [hdiff, ← hscale]; grind

/-- Walk consecutive knots in an ascending sorted list to find the exact rational root of `plEval`. -/
def walkPL (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C : Rat) :
    List Rat → Rat
  | [] => 0
  | [u] => u
  | u :: v :: rest =>
    let hu := plEval n a inS inT C u
    if hu == 0 then u
    else
      let hv := plEval n a inS inT C v
      if hv ≤ 0 then
        u + (hu / (hu - hv)) * (v - u)
      else
        walkPL n a inS inT C (v :: rest)

theorem walkPL_spec (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C : Rat)
    (ks : List Rat) (hsort : SortedAsc ks)
    (hhead : ∀ u rest, ks = u :: rest → 0 ≤ plEval n a inS inT C u)
    (hlast : ∃ z ∈ ks, plEval n a inS inT C z ≤ 0)
    (hcov : ∀ u rest, ks = u :: rest → ∀ i, inT i = true → a i ≤ u ∨ a i ∈ u :: rest) :
    plEval n a inS inT C (walkPL n a inS inT C ks) = 0 := by
  induction ks with
  | nil =>
    rcases hlast with ⟨z, hz, _⟩
    cases hz
  | cons u tail ih =>
    cases tail with
    | nil =>
      simp only [walkPL]
      have hge := hhead u [] rfl
      rcases hlast with ⟨z, hz, hle⟩
      simp only [List.mem_singleton] at hz
      subst hz
      grind
    | cons v rest =>
      simp only [walkPL]
      have hu_ge := hhead u (v :: rest) rfl
      by_cases hu0 : plEval n a inS inT C u = 0
      · simp [hu0]
      · have hu_ne : (plEval n a inS inT C u == 0) = false := by
          cases h : (plEval n a inS inT C u == 0)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hu0
        simp only [hu_ne, Bool.false_eq_true, ↓reduceIte]
        have hu_pos : 0 < plEval n a inS inT C u := by grind
        cases hsort with
        | cons huv hsort_tail =>
          by_cases hv_le : plEval n a inS inT C v ≤ 0
          · simp only [hv_le, ↓reduceIte]
            have hgap : ∀ i, inT i = true → a i ≤ u ∨ v ≤ a i := by
              intro i hTi
              rcases hcov u (v :: rest) rfl i hTi with hle | hmem
              · exact Or.inl hle
              · rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact Or.inl Rat.le_refl
                · exact Or.inr (hsort_tail.head_le_mem (a i) hmem')
            rcases plEval_affine_on_gap n a inS inT C u v hgap with ⟨c0, c1, haff⟩
            have hEu := haff u Rat.le_refl huv
            have hEv := haff v huv Rat.le_refl
            have hden_pos : 0 < plEval n a inS inT C u - plEval n a inS inT C v := by grind
            have hden_ne : plEval n a inS inT C u - plEval n a inS inT C v ≠ 0 := by grind
            have hfrac_ge0 : 0 ≤ plEval n a inS inT C u / (plEval n a inS inT C u - plEval n a inS inT C v) :=
              rat_div_nonneg (by grind) (by grind)
            have hfrac_le1 : plEval n a inS inT C u / (plEval n a inS inT C u - plEval n a inS inT C v) ≤ 1 := by
              have h1 := rat_div_le_div_of_le (a := plEval n a inS inT C u)
                (b := plEval n a inS inT C u - plEval n a inS inT C v)
                (c := plEval n a inS inT C u - plEval n a inS inT C v) (by grind) hden_pos
              have hself : (plEval n a inS inT C u - plEval n a inS inT C v) /
                  (plEval n a inS inT C u - plEval n a inS inT C v) = 1 := by
                rw [Rat.div_def, Rat.mul_inv_cancel _ hden_ne]
              rw [hself] at h1; exact h1
            let r := plEval n a inS inT C u / (plEval n a inS inT C u - plEval n a inS inT C v)
            let xstar := u + r * (v - u)
            have hx_lo : u ≤ xstar := by
              have hm := Rat.mul_nonneg hfrac_ge0 (show 0 ≤ v - u by grind)
              grind
            have hx_hi : xstar ≤ v := by
              have hm := Rat.mul_nonneg (show 0 ≤ 1 - r by grind) (show 0 ≤ v - u by grind)
              grind
            change plEval n a inS inT C xstar = 0
            rw [haff xstar hx_lo hx_hi]
            have hdiff_c1 : c1 * (v - u) = plEval n a inS inT C u - plEval n a inS inT C v := by grind
            have hr_mul : r * (plEval n a inS inT C u - plEval n a inS inT C v) = plEval n a inS inT C u := by
              show (plEval n a inS inT C u / (plEval n a inS inT C u - plEval n a inS inT C v)) *
                (plEval n a inS inT C u - plEval n a inS inT C v) = plEval n a inS inT C u
              rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hden_ne, Rat.mul_one]
            have hprod : c1 * (r * (v - u)) = plEval n a inS inT C u := by
              have hre : c1 * (r * (v - u)) = r * (c1 * (v - u)) := by grind
              rw [hre, hdiff_c1, hr_mul]
            have hlin : c0 - c1 * xstar = (c0 - c1 * u) - c1 * (r * (v - u)) := by grind
            rw [hlin, ← hEu, hprod]; grind
          · simp only [hv_le, ↓reduceIte]
            apply ih hsort_tail
            · intro w tail' hEq
              injection hEq with h1 _; subst h1
              grind
            · rcases hlast with ⟨z, hz, hzle⟩
              rcases List.mem_cons.mp hz with rfl | hmem'
              · grind
              · exact ⟨z, hmem', hzle⟩
            · intro w tail' hEq i hTi
              injection hEq with h1 h2; subst h1; subst h2
              rcases hcov u (v :: rest) rfl i hTi with hle | hmem
              · exact Or.inl (by grind)
              · rcases List.mem_cons.mp hmem with rfl | hmem'
                · exact Or.inl huv
                · exact Or.inr hmem'

/-- Exact rational root finder for `plEval n a inS inT C` given bracket `[xLo, xHi]`. -/
def solvePL (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C xLo xHi : Rat) : Rat :=
  walkPL n a inS inT C (sortAsc (xLo :: xHi :: finList n a))

theorem solvePL_spec (n : Nat) (a : Fin n → Rat) (inS inT : Fin n → Bool) (C xLo xHi : Rat)
    (hlo : 0 ≤ plEval n a inS inT C xLo)
    (hhi : plEval n a inS inT C xHi ≤ 0) :
    plEval n a inS inT C (solvePL n a inS inT C xLo xHi) = 0 := by
  unfold solvePL
  let raw := xLo :: xHi :: finList n a
  let ks := sortAsc raw
  have hsort : SortedAsc ks := sortedAsc_sortAsc raw
  have hxLo_mem : xLo ∈ ks := (mem_sortAsc xLo raw).mpr (List.mem_cons_self ..)
  have hxHi_mem : xHi ∈ ks := (mem_sortAsc xHi raw).mpr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply walkPL_spec n a inS inT C ks hsort
  · intro u rest hEq
    rw [hEq] at hsort hxLo_mem
    have hux : u ≤ xLo := hsort.head_le_mem xLo hxLo_mem
    have hanti := plEval_antitone n a inS inT C u xLo hux
    grind
  · exact ⟨xHi, hxHi_mem, hhi⟩
  · intro u rest hEq i _
    rw [← hEq]
    exact Or.inr ((mem_sortAsc (a i) raw).mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_finList n a i))))

/-! ## Section 2: Simplex Projection at `t = 0`, KKT Uniqueness, and Right-Derivative Solver -/

/-- Exact KKT uniqueness: `∑ max(0, v_i - τ) = 1` uniquely determines `τ` and `u`. -/
theorem kkt_tau_unique (n : Nat) (v : Fin n → Rat) (tau1 tau2 : Rat)
    (h1 : fsum n (fun i => max 0 (v i - tau1)) = 1)
    (h2 : fsum n (fun i => max 0 (v i - tau2)) = 1) :
    tau1 = tau2 := by
  have hnotlt : ∀ t1 t2 : Rat,
      fsum n (fun i => max 0 (v i - t1)) = 1 →
      fsum n (fun i => max 0 (v i - t2)) = 1 →
      ¬(t1 < t2) := by
    intro t1 t2 ht1 ht2 hlt
    have hex : ∃ i : Fin n, 0 < max 0 (v i - t1) := by
      apply Classical.byContradiction
      intro hall
      have hzero : fsum n (fun i => max 0 (v i - t1)) = fsum n (fun _ => 0) := by
        apply fsum_congr; intro i
        have hni : ¬(0 < max 0 (v i - t1)) := fun h => hall ⟨i, h⟩
        grind
      rw [fsum_zero] at hzero
      grind
    rcases hex with ⟨i0, hi0⟩
    have hlt_sum : fsum n (fun i => max 0 (v i - t2)) < fsum n (fun i => max 0 (v i - t1)) := by
      apply fsum_lt_of_le_of_exists_lt
      · intro i; grind
      · exact ⟨i0, by grind⟩
    grind
  have h12 := hnotlt tau1 tau2 h1 h2
  have h21 := hnotlt tau2 tau1 h2 h1
  grind

theorem kkt_u_unique (n : Nat) (v : Fin n → Rat) (tau1 tau2 : Rat)
    (h1 : fsum n (fun i => max 0 (v i - tau1)) = 1)
    (h2 : fsum n (fun i => max 0 (v i - tau2)) = 1) :
    ∀ i, max 0 (v i - tau1) = max 0 (v i - tau2) := by
  have htau := kkt_tau_unique n v tau1 tau2 h1 h2
  intro i; rw [htau]

/-- Pointwise KKT state for `u(t) = Proj_{Δ_n}(α - t β)` at parameter `t`. -/
structure KKTState (n : Nat) (alpha beta : Fin n → Rat) (t : Rat) where
  u : Simplex n
  tau : Rat
  hu : ∀ i, u.val i = max 0 (alpha i - t * beta i - tau)

/-- Exact rational Euclidean projection onto `Δ_n`: `u_i = max(0, v_i - τ)` with `∑ u_i = 1`. -/
def projectSimplexTau (n : Nat) (hn : 0 < n) (v : Fin n → Rat) : Rat :=
  let vMin := minFinVal n v (v ⟨0, hn⟩)
  let vMax := maxFinVal n v (v ⟨0, hn⟩)
  solvePL n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax

theorem projectSimplexTau_spec (n : Nat) (hn : 0 < n) (v : Fin n → Rat) :
    fsum n (fun i => max 0 (v i - projectSimplexTau n hn v)) = 1 := by
  unfold projectSimplexTau
  let vMin := minFinVal n v (v ⟨0, hn⟩)
  let vMax := maxFinVal n v (v ⟨0, hn⟩)
  have hlo : 0 ≤ plEval n v (fun _ => false) (fun _ => true) 1 (vMin - 1) := by
    unfold plEval
    have h1 : fsum n (fun _ : Fin n => (1 : Rat)) ≤
        fsum n (fun i => (if false then v i - (vMin - 1) else 0) +
          (if true then max 0 (v i - (vMin - 1)) else 0)) := by
      apply fsum_le; intro i
      have hmi : vMin ≤ v i := minFinVal_le n v (v ⟨0, hn⟩) i
      simp; grind
    have hn_ge1 : (1 : Rat) ≤ fsum n (fun _ : Fin n => (1 : Rat)) := by
      cases n with
      | zero => omega
      | succ k =>
        simp only [fsum]
        have hnn : 0 ≤ fsum k (fun _ : Fin k => (1 : Rat)) :=
          fsum_nonneg k _ (fun _ => by decide)
        grind
    grind
  have hhi : plEval n v (fun _ => false) (fun _ => true) 1 vMax ≤ 0 := by
    unfold plEval
    have h0 : fsum n (fun i => (if false then v i - vMax else 0) +
        (if true then max 0 (v i - vMax) else 0)) = fsum n (fun _ => 0) := by
      apply fsum_congr; intro i
      have hma : v i ≤ vMax := le_maxFinVal n v (v ⟨0, hn⟩) i
      simp; grind
    rw [fsum_zero] at h0
    grind
  have hroot := solvePL_spec n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax hlo hhi
  unfold plEval at hroot
  have hsimpl : fsum n (fun i =>
      (if false then v i - solvePL n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax else 0) +
      (if true then max 0 (v i - solvePL n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax) else 0)) =
      fsum n (fun i => max 0 (v i - solvePL n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax)) := by
    apply fsum_congr; intro i; simp; grind
  rw [hsimpl] at hroot
  change fsum n (fun i => max 0 (v i - solvePL n v (fun _ => false) (fun _ => true) 1 (vMin - 1) vMax)) = 1
  grind

/-- Initial KKT state at `t = 0` via exact simplex projection of `α`. -/
def initKKTState (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) :
    KKTState n alpha beta 0 :=
  let tau0 := projectSimplexTau n hn alpha
  { u := {
      val := fun i => max 0 (alpha i - tau0)
      nonneg := fun i => by grind
      sum_eq_one := projectSimplexTau_spec n hn alpha
    }
    tau := tau0
    hu := fun i => by
      show max 0 (alpha i - tau0) = max 0 (alpha i - 0 * beta i - tau0)
      have : alpha i - 0 * beta i - tau0 = alpha i - tau0 := by grind
      rw [this] }

/-- Positive support predicate `u_i > 0`. -/
def posSupport (n : Nat) (u : Fin n → Rat) (i : Fin n) : Bool :=
  decide (0 < u i)

/-- Boundary-tie predicate `u_i = 0 ∧ α_i - t β_i = τ`. -/
def tieSupport (n : Nat) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Fin n → Rat) (tau : Rat) (i : Fin n) : Bool :=
  decide (u i = 0 ∧ alpha i - t * beta i = tau)

theorem exists_posSupport (n : Nat) (u : Simplex n) :
    ∃ i : Fin n, posSupport n u.val i = true := by
  apply Classical.byContradiction
  intro hall
  have hzero : fsum n u.val = fsum n (fun _ => 0) := by
    apply fsum_congr; intro i
    have hni : ¬(0 < u.val i) := fun h => hall ⟨i, by simp [posSupport, h]⟩
    have hge := u.nonneg i
    grind
  rw [fsum_zero] at hzero
  have h1 := u.sum_eq_one
  grind

/-- Right-derivative KKT residual `H(σ) = ∑_{i ∈ S_pos} (-β_i - σ) + ∑_{j ∈ T_tie} max(0, -β_j - σ)`. -/
def derivResidual (n : Nat) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Fin n → Rat) (tau sigma : Rat) : Rat :=
  plEval n (fun i => -beta i) (posSupport n u) (tieSupport n alpha beta t u tau) 0 sigma

/-- Exact right-derivative `σ*` of `τ(t)` at any breakpoint `(t, u, τ)`. -/
def solveRightDeriv (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Fin n → Rat) (tau : Rat) : Rat :=
  let a : Fin n → Rat := fun i => -beta i
  let aMin := minFinVal n a (a ⟨0, hn⟩)
  let aMax := maxFinVal n a (a ⟨0, hn⟩)
  solvePL n a (posSupport n u) (tieSupport n alpha beta t u tau) 0 aMin aMax

theorem solveRightDeriv_spec (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Simplex n) (tau : Rat) :
    derivResidual n alpha beta t u.val tau (solveRightDeriv n hn alpha beta t u.val tau) = 0 := by
  unfold derivResidual solveRightDeriv
  let a : Fin n → Rat := fun i => -beta i
  let aMin := minFinVal n a (a ⟨0, hn⟩)
  let aMax := maxFinVal n a (a ⟨0, hn⟩)
  have hlo : 0 ≤ plEval n a (posSupport n u.val) (tieSupport n alpha beta t u.val tau) 0 aMin := by
    unfold plEval
    have h0 : fsum n (fun _ : Fin n => (0 : Rat)) ≤
        fsum n (fun i =>
          (if posSupport n u.val i then a i - aMin else 0) +
          (if tieSupport n alpha beta t u.val tau i then max 0 (a i - aMin) else 0)) := by
      apply fsum_le; intro i
      have hmi : aMin ≤ a i := minFinVal_le n a (a ⟨0, hn⟩) i
      cases posSupport n u.val i <;> cases tieSupport n alpha beta t u.val tau i <;> simp <;> grind
    rw [fsum_zero] at h0; grind
  have hhi : plEval n a (posSupport n u.val) (tieSupport n alpha beta t u.val tau) 0 aMax ≤ 0 := by
    unfold plEval
    have h0 : fsum n (fun i =>
          (if posSupport n u.val i then a i - aMax else 0) +
          (if tieSupport n alpha beta t u.val tau i then max 0 (a i - aMax) else 0)) ≤
        fsum n (fun _ : Fin n => (0 : Rat)) := by
      apply fsum_le; intro i
      have hma : a i ≤ aMax := le_maxFinVal n a (a ⟨0, hn⟩) i
      cases posSupport n u.val i <;> cases tieSupport n alpha beta t u.val tau i <;> simp <;> grind
    rw [fsum_zero] at h0; grind
  exact solvePL_spec n a (posSupport n u.val) (tieSupport n alpha beta t u.val tau) 0 aMin aMax hlo hhi

/-- Active set on `(t, t_next)`: `S_pos ∪ {j ∈ T_tie | -β_j > σ*}`. -/
def activeSetOf (n : Nat) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Fin n → Rat) (tau sigma : Rat) (i : Fin n) : Bool :=
  posSupport n u i || (tieSupport n alpha beta t u tau i && decide (sigma < -beta i))

/-- Right velocity `du/dt` on `(t, t_next)`. -/
def rightVelOf (n : Nat) (beta : Fin n → Rat) (sigma : Rat) (S_act : Fin n → Bool) (i : Fin n) : Rat :=
  if S_act i then -beta i - sigma else 0

theorem fsum_rightVelOf_eq_zero (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) (t : Rat)
    (u : Simplex n) (tau : Rat) :
    let sigma := solveRightDeriv n hn alpha beta t u.val tau
    let S_act := activeSetOf n alpha beta t u.val tau sigma
    fsum n (rightVelOf n beta sigma S_act) = 0 := by
  dsimp only
  let sigma := solveRightDeriv n hn alpha beta t u.val tau
  let S_act := activeSetOf n alpha beta t u.val tau sigma
  have hres := solveRightDeriv_spec n hn alpha beta t u tau
  unfold derivResidual plEval at hres
  have hmatch : fsum n (rightVelOf n beta sigma S_act) =
      fsum n (fun i =>
        (if posSupport n u.val i then -beta i - sigma else 0) +
        (if tieSupport n alpha beta t u.val tau i then max 0 (-beta i - sigma) else 0)) := by
    apply fsum_congr; intro i
    unfold rightVelOf S_act activeSetOf
    by_cases hpos : 0 < u.val i
    · have hp : posSupport n u.val i = true := by simp [posSupport, hpos]
      have ht : tieSupport n alpha beta t u.val tau i = false := by
        simp [tieSupport]; intro h0; grind
      simp [hp, ht]; grind
    · have hp : posSupport n u.val i = false := by simp [posSupport, hpos]
      by_cases htie : u.val i = 0 ∧ alpha i - t * beta i = tau
      · have ht : tieSupport n alpha beta t u.val tau i = true := by simp [tieSupport, htie]
        by_cases hgt : sigma < -beta i
        · simp [hp, ht, hgt]; grind
        · simp [hp, ht, hgt]; grind
      · have ht : tieSupport n alpha beta t u.val tau i = false := by simp [tieSupport, htie]
        simp [hp, ht]; grind
  change fsum n (rightVelOf n beta sigma S_act) = 0
  rw [hmatch]; grind

/-! ## Section 3: Next Breakpoint, Step Invariants, Strict Slope Increase, and 3-State Potential -/

/-- Candidate next event time for coordinate `i` (clipped to `1` if inactive). -/
def coordEventTime (n : Nat) (alpha beta : Fin n → Rat) (t_cur : Rat)
    (u_cur : Fin n → Rat) (tau_cur sigma : Rat) (S_act : Fin n → Bool)
    (du : Fin n → Rat) (i : Fin n) : Rat :=
  if S_act i then
    if du i < 0 then t_cur - u_cur i / du i else 1
  else
    if sigma < -beta i then
      t_cur + (tau_cur - (alpha i - t_cur * beta i)) / (-beta i - sigma)
    else 1

/-- Next breakpoint `t_next ∈ (t_cur, 1]`. -/
def nextEventTime (n : Nat) (alpha beta : Fin n → Rat) (t_cur : Rat)
    (u_cur : Fin n → Rat) (tau_cur sigma : Rat) (S_act : Fin n → Bool)
    (du : Fin n → Rat) : Rat :=
  minFinVal n (coordEventTime n alpha beta t_cur u_cur tau_cur sigma S_act du) 1

/-- 3-state per-coordinate potential: `1` if active, `2` if inactive with `-β_i > σ`, `0` otherwise. -/
def coordState (beta : Fin n → Rat) (S : Fin n → Bool) (sigma : Rat) (i : Fin n) : Nat :=
  if S i then 1 else if sigma < -beta i then 2 else 0

/-- Total 3-state potential `Ψ(S, σ) ∈ {1, ..., 2n - 1}`. -/
def statePotential (n : Nat) (beta : Fin n → Rat) (S : Fin n → Bool) (sigma : Rat) : Nat :=
  natFinSum n (coordState beta S sigma)

/-- Affine trajectory segment on `[a, b]` in global `t` coordinates:
  `u(t)_i = c0 i + t * c1 i`, `τ(t) = tau0 + t * sigma`. -/
structure AffineSeg (n : Nat) where
  a : Rat
  b : Rat
  c0 : Fin n → Rat
  c1 : Fin n → Rat
  tau0 : Rat
  sigma : Rat
  active : Fin n → Bool

def AffineSeg.evalU (s : AffineSeg n) (t : Rat) (i : Fin n) : Rat :=
  s.c0 i + t * s.c1 i

def AffineSeg.evalTau (s : AffineSeg n) (t : Rat) : Rat :=
  s.tau0 + t * s.sigma

/-- Exact KKT validity of an affine segment on `[s.a, s.b]`. -/
structure SegValid (n : Nat) (alpha beta : Fin n → Rat) (s : AffineSeg n) : Prop where
  hab : s.a ≤ s.b
  hc0_sum : fsum n s.c0 = 1
  hc1_sum : fsum n s.c1 = 0
  hact_c0 : ∀ i, s.active i = true → s.c0 i = alpha i - s.tau0
  hact_c1 : ∀ i, s.active i = true → s.c1 i = -beta i - s.sigma
  hinact_c0 : ∀ i, s.active i = false → s.c0 i = 0
  hinact_c1 : ∀ i, s.active i = false → s.c1 i = 0
  hkkt : ∀ t, s.a ≤ t → t ≤ s.b → ∀ i,
    s.evalU t i = max 0 (alpha i - t * beta i - s.evalTau t)

theorem SegValid.evalU_nonneg {n : Nat} {alpha beta : Fin n → Rat} {s : AffineSeg n}
    (hv : SegValid n alpha beta s) {t : Rat} (ha : s.a ≤ t) (hb : t ≤ s.b) (i : Fin n) :
    0 ≤ s.evalU t i := by
  rw [hv.hkkt t ha hb i]; grind

theorem SegValid.evalU_sum_one {n : Nat} {alpha beta : Fin n → Rat} {s : AffineSeg n}
    (hv : SegValid n alpha beta s) (t : Rat) :
    fsum n (s.evalU t) = 1 := by
  unfold AffineSeg.evalU
  rw [fsum_add, fsum_mul_left, hv.hc0_sum, hv.hc1_sum]; grind

def SegValid.evalSimplex {n : Nat} {alpha beta : Fin n → Rat} {s : AffineSeg n}
    (hv : SegValid n alpha beta s) (t : Rat) (ha : s.a ≤ t) (hb : t ≤ s.b) : Simplex n :=
  { val := s.evalU t
    nonneg := hv.evalU_nonneg ha hb
    sum_eq_one := hv.evalU_sum_one t }

theorem SegValid.subinterval {n : Nat} {alpha beta : Fin n → Rat} {s : AffineSeg n}
    (hv : SegValid n alpha beta s) {a' b' : Rat}
    (h1 : s.a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ s.b) :
    SegValid n alpha beta { s with a := a', b := b' } where
  hab := h2
  hc0_sum := hv.hc0_sum
  hc1_sum := hv.hc1_sum
  hact_c0 := hv.hact_c0
  hact_c1 := hv.hact_c1
  hinact_c0 := hv.hinact_c0
  hinact_c1 := hv.hinact_c1
  hkkt := fun t ha hb i => hv.hkkt t (by grind) (by grind) i

/-- Continuity / canonical uniqueness across ANY two valid segments containing `t`. -/
theorem SegValid.evalU_eq_of_mem {n : Nat} {alpha beta : Fin n → Rat}
    {s1 s2 : AffineSeg n}
    (hv1 : SegValid n alpha beta s1) (hv2 : SegValid n alpha beta s2)
    {t : Rat} (h1a : s1.a ≤ t) (h1b : t ≤ s1.b) (h2a : s2.a ≤ t) (h2b : t ≤ s2.b) :
    ∀ i, s1.evalU t i = s2.evalU t i := by
  have hsum1 : fsum n (fun i => max 0 (alpha i - t * beta i - s1.evalTau t)) = 1 := by
    have heq : fsum n (fun i => max 0 (alpha i - t * beta i - s1.evalTau t)) = fsum n (s1.evalU t) := by
      apply fsum_congr; intro i; exact (hv1.hkkt t h1a h1b i).symm
    rw [heq, hv1.evalU_sum_one]
  have hsum2 : fsum n (fun i => max 0 (alpha i - t * beta i - s2.evalTau t)) = 1 := by
    have heq : fsum n (fun i => max 0 (alpha i - t * beta i - s2.evalTau t)) = fsum n (s2.evalU t) := by
      apply fsum_congr; intro i; exact (hv2.hkkt t h2a h2b i).symm
    rw [heq, hv2.evalU_sum_one]
  intro i
  rw [hv1.hkkt t h1a h1b i, hv2.hkkt t h2a h2b i]
  exact kkt_u_unique n (fun j => alpha j - t * beta j) (s1.evalTau t) (s2.evalTau t) hsum1 hsum2 i

/-- Construct the affine segment for a single active-set step from `(t_cur, st)`. -/
def stepSeg (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (st : KKTState n alpha beta t_cur) : AffineSeg n :=
  let sigma := solveRightDeriv n hn alpha beta t_cur st.u.val st.tau
  let S_act := activeSetOf n alpha beta t_cur st.u.val st.tau sigma
  let du := rightVelOf n beta sigma S_act
  let t_next := nextEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du
  { a := t_cur
    b := t_next
    c0 := fun i => st.u.val i - t_cur * du i
    c1 := du
    tau0 := st.tau - t_cur * sigma
    sigma := sigma
    active := S_act }

theorem stepSeg_b_le_one (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (st : KKTState n alpha beta t_cur) :
    (stepSeg n hn alpha beta t_cur st).b ≤ 1 := by
  unfold stepSeg nextEventTime
  exact minFinVal_le_init ..

theorem stepSeg_lt_b (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (ht_lt : t_cur < 1) (st : KKTState n alpha beta t_cur) :
    t_cur < (stepSeg n hn alpha beta t_cur st).b := by
  unfold stepSeg nextEventTime
  dsimp only
  let sigma := solveRightDeriv n hn alpha beta t_cur st.u.val st.tau
  let S_act := activeSetOf n alpha beta t_cur st.u.val st.tau sigma
  let du := rightVelOf n beta sigma S_act
  change t_cur < minFinVal n (coordEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du) 1
  apply lt_minFinVal _ _ _ _ ht_lt
  intro i
  unfold coordEventTime
  cases hact : S_act i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : sigma < -beta i
    · simp only [hgt, ↓reduceIte]
      have hpos_f : posSupport n st.u.val i = false := by
        unfold S_act activeSetOf at hact
        cases hp : posSupport n st.u.val i <;> simp_all
      have htie_f : tieSupport n alpha beta t_cur st.u.val st.tau i = false := by
        unfold S_act activeSetOf at hact
        rw [hpos_f] at hact
        simp [hgt] at hact
        exact hact
      have hu0 : st.u.val i = 0 := by
        have hge := st.u.nonneg i
        have hnp : ¬(0 < st.u.val i) := by
          unfold posSupport at hpos_f; simp at hpos_f; exact hpos_f
        grind
      have hle : alpha i - t_cur * beta i ≤ st.tau := by
        have hhu := st.hu i; rw [hu0] at hhu; grind
      have hne : alpha i - t_cur * beta i ≠ st.tau := by
        unfold tieSupport at htie_f; simp [hu0] at htie_f; exact htie_f
      have hgap : 0 < st.tau - (alpha i - t_cur * beta i) := by grind
      have hden : 0 < -beta i - sigma := by grind
      have hdiv := rat_div_pos hgap hden
      grind
    · simp only [hgt, ↓reduceIte]; exact ht_lt
  · simp only [↓reduceIte]
    by_cases hdu : du i < 0
    · simp only [hdu, ↓reduceIte]
      have hdu_eq : du i = -beta i - sigma := by
        unfold du rightVelOf; simp [hact]
      have hpos_t : posSupport n st.u.val i = true := by
        unfold S_act activeSetOf at hact
        cases hp : posSupport n st.u.val i
        · simp [hp] at hact
          have : sigma < -beta i := hact.2
          grind
        · rfl
      have hu_pos : 0 < st.u.val i := by
        unfold posSupport at hpos_t; simp at hpos_t; exact hpos_t
      have hneg_pos : 0 < -du i := by grind
      have hdiv := rat_div_pos hu_pos hneg_pos
      have hdiv_neg : -(st.u.val i / du i) = st.u.val i / (-du i) := by
        have hne : du i ≠ 0 := by grind
        have hne' : -du i ≠ 0 := by grind
        have h1 : (-(st.u.val i / du i)) * (-du i) = st.u.val i := by
          have hmul : (st.u.val i / du i) * du i = st.u.val i := by
            rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
          grind
        have h2 : (st.u.val i / (-du i)) * (-du i) = st.u.val i := by
          rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne', Rat.mul_one]
        have hdiff : (-(st.u.val i / du i) - st.u.val i / (-du i)) * (-du i) = 0 := by grind
        rcases Rat.mul_eq_zero.mp hdiff with h0 | h0
        · grind
        · exact absurd h0 hne'
      grind
    · simp only [hdu, ↓reduceIte]; exact ht_lt

theorem stepSeg_valid (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (ht_lt : t_cur < 1) (st : KKTState n alpha beta t_cur) :
    SegValid n alpha beta (stepSeg n hn alpha beta t_cur st) := by
  have hlt := stepSeg_lt_b n hn alpha beta t_cur ht_lt st
  unfold stepSeg at hlt ⊢
  dsimp only at hlt ⊢
  let sigma := solveRightDeriv n hn alpha beta t_cur st.u.val st.tau
  let S_act := activeSetOf n alpha beta t_cur st.u.val st.tau sigma
  let du := rightVelOf n beta sigma S_act
  let t_next := nextEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du
  change SegValid n alpha beta
    { a := t_cur, b := t_next, c0 := fun i => st.u.val i - t_cur * du i,
      c1 := du, tau0 := st.tau - t_cur * sigma, sigma := sigma, active := S_act }
  have hdu_sum : fsum n du = 0 := fsum_rightVelOf_eq_zero n hn alpha beta t_cur st.u st.tau
  have hact_u : ∀ i, S_act i = true → st.u.val i = alpha i - t_cur * beta i - st.tau := by
    intro i hi
    unfold S_act activeSetOf at hi
    cases hp : posSupport n st.u.val i
    · simp [hp] at hi
      have htie : tieSupport n alpha beta t_cur st.u.val st.tau i = true := hi.1
      unfold tieSupport at htie; simp at htie
      grind
    · unfold posSupport at hp; simp at hp
      have hhu := st.hu i; grind
  have hinact_u : ∀ i, S_act i = false → st.u.val i = 0 := by
    intro i hi
    have hp : posSupport n st.u.val i = false := by
      unfold S_act activeSetOf at hi
      cases hp' : posSupport n st.u.val i <;> simp_all
    unfold posSupport at hp; simp at hp
    have hge := st.u.nonneg i
    grind
  refine
    { hab := by grind
      hc0_sum := by rw [fsum_sub, fsum_mul_left, st.u.sum_eq_one, hdu_sum]; grind
      hc1_sum := hdu_sum
      hact_c0 := fun i hi => by
        dsimp at hi ⊢
        have hu := hact_u i hi
        have hdu_i : du i = -beta i - sigma := by unfold du rightVelOf; simp [hi]
        rw [hu, hdu_i]; grind
      hact_c1 := fun i hi => by dsimp at hi ⊢; unfold du rightVelOf; simp [hi]
      hinact_c0 := fun i hi => by
        dsimp at hi ⊢
        have hu := hinact_u i hi
        have hdu_i : du i = 0 := by unfold du rightVelOf; simp [hi]
        rw [hu, hdu_i]; grind
      hinact_c1 := fun i hi => by dsimp at hi ⊢; unfold du rightVelOf; simp [hi]
      hkkt := fun t ha hb i => by
        unfold AffineSeg.evalU AffineSeg.evalTau
        dsimp
        cases hact : S_act i
        · have hu := hinact_u i hact
          have hdu_i : du i = 0 := by unfold du rightVelOf; simp [hact]
          have hle_cur : alpha i - t_cur * beta i - st.tau ≤ 0 := by
            have hhu := st.hu i; rw [hu] at hhu; grind
          have hle_t : alpha i - t * beta i - (st.tau - t_cur * sigma + t * sigma) ≤ 0 := by
            have hdecomp : alpha i - t * beta i - (st.tau - t_cur * sigma + t * sigma) =
                (alpha i - t_cur * beta i - st.tau) + (t - t_cur) * (-beta i - sigma) := by grind
            rw [hdecomp]
            by_cases hgt : sigma < -beta i
            · have hbound : t_next ≤ t_cur + (st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma) := by
                have hmin := minFinVal_le n
                  (coordEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du) 1 i
                unfold coordEventTime at hmin
                simp [hact, hgt] at hmin
                exact hmin
              have hdt : t - t_cur ≤ (st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma) := by grind
              have hden : 0 < -beta i - sigma := by grind
              have hne : -beta i - sigma ≠ 0 := by grind
              have hmul : (t - t_cur) * (-beta i - sigma) ≤
                  ((st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma)) * (-beta i - sigma) := by
                have hdiff := Rat.mul_nonneg (show 0 ≤ ((st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma)) - (t - t_cur) by grind) (show 0 ≤ -beta i - sigma by grind)
                grind
              have hcancel : ((st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma)) * (-beta i - sigma) =
                  st.tau - (alpha i - t_cur * beta i) := by
                rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
              rw [hcancel] at hmul; grind
            · have hmul := Rat.mul_nonneg (show 0 ≤ t - t_cur by grind) (show 0 ≤ sigma - (-beta i) by grind)
              grind
          rw [hu, hdu_i]; grind
        · have hu := hact_u i hact
          have hdu_i : du i = -beta i - sigma := by unfold du rightVelOf; simp [hact]
          have hlin : st.u.val i - t_cur * du i + t * du i =
              alpha i - t * beta i - (st.tau - t_cur * sigma + t * sigma) := by
            rw [hu, hdu_i]; grind
          have hnn : 0 ≤ st.u.val i - t_cur * du i + t * du i := by
            have hre : st.u.val i - t_cur * du i + t * du i = st.u.val i + (t - t_cur) * du i := by grind
            rw [hre]
            by_cases hneg : du i < 0
            · have hbound : t_next ≤ t_cur - st.u.val i / du i := by
                have hmin := minFinVal_le n
                  (coordEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du) 1 i
                unfold coordEventTime at hmin
                simp [hact, hneg] at hmin
                exact hmin
              have hdt : t - t_cur ≤ -(st.u.val i / du i) := by grind
              have hne : du i ≠ 0 := by grind
              have hmul : (t - t_cur) * (-du i) ≤ (-(st.u.val i / du i)) * (-du i) := by
                have hdiff := Rat.mul_nonneg (show 0 ≤ -(st.u.val i / du i) - (t - t_cur) by grind) (show 0 ≤ -du i by grind)
                grind
              have hcancel : (-(st.u.val i / du i)) * (-du i) = st.u.val i := by
                have h1 : (st.u.val i / du i) * du i = st.u.val i := by
                  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
                grind
              rw [hcancel] at hmul; grind
            · have hge := st.u.nonneg i
              have hmul := Rat.mul_nonneg (show 0 ≤ t - t_cur by grind) (show 0 ≤ du i by grind)
              grind
          rw [hlin] at hnn ⊢; grind }

/-- Build the `KKTState` at `t_next = seg.b` from a step segment. -/
def stepNextState (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (ht_lt : t_cur < 1) (st : KKTState n alpha beta t_cur) :
    let seg := stepSeg n hn alpha beta t_cur st
    KKTState n alpha beta seg.b :=
  let seg := stepSeg n hn alpha beta t_cur st
  let hv := stepSeg_valid n hn alpha beta t_cur ht_lt st
  { u := hv.evalSimplex seg.b hv.hab Rat.le_refl
    tau := seg.evalTau seg.b
    hu := fun i => hv.hkkt seg.b hv.hab Rat.le_refl i }

/-- At any interior breakpoint `t_next < 1`, the right-derivative `σ*` strictly increases
and the 3-state potential `Ψ` strictly decreases by at least 1. -/
theorem step_potential_lt (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (t_cur : Rat) (ht_lt : t_cur < 1) (st : KKTState n alpha beta t_cur)
    (hnext_lt : (stepSeg n hn alpha beta t_cur st).b < 1) :
    let seg := stepSeg n hn alpha beta t_cur st
    let st_next := stepNextState n hn alpha beta t_cur ht_lt st
    let sigma_next := solveRightDeriv n hn alpha beta seg.b st_next.u.val st_next.tau
    let S_next := activeSetOf n alpha beta seg.b st_next.u.val st_next.tau sigma_next
    seg.sigma < sigma_next ∧
    statePotential n beta S_next sigma_next < statePotential n beta seg.active seg.sigma := by
  dsimp only
  let seg := stepSeg n hn alpha beta t_cur st
  let st_next := stepNextState n hn alpha beta t_cur ht_lt st
  let sigma := seg.sigma
  let S_act := seg.active
  let du := seg.c1
  let t_next := seg.b
  let sigma_next := solveRightDeriv n hn alpha beta t_next st_next.u.val st_next.tau
  let S_next := activeSetOf n alpha beta t_next st_next.u.val st_next.tau sigma_next
  have hv : SegValid n alpha beta seg := stepSeg_valid n hn alpha beta t_cur ht_lt st
  have hlt : t_cur < t_next := stepSeg_lt_b n hn alpha beta t_cur ht_lt st
  have htau_next : st_next.tau = seg.evalTau t_next := rfl
  have hu_next_def : ∀ i, st_next.u.val i = st.u.val i + (t_next - t_cur) * du i := by
    intro i
    change (st.u.val i - t_cur * du i) + t_next * du i = st.u.val i + (t_next - t_cur) * du i
    grind
  -- Identify the winning event coordinate i* attaining t_next < 1
  have hwin : ∃ i : Fin n,
      (S_act i = true ∧ du i < 0 ∧ st_next.u.val i = 0) ∨
      (S_act i = false ∧ sigma < -beta i ∧
        st_next.u.val i = 0 ∧ alpha i - t_next * beta i = st_next.tau) := by
    have hor := minFinVal_eq_or_exists n
      (coordEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du) 1
    have htn : t_next = minFinVal n
        (coordEventTime n alpha beta t_cur st.u.val st.tau sigma S_act du) 1 := rfl
    rw [← htn] at hor
    rcases hor with heq1 | ⟨i, hi⟩
    · grind
    · refine ⟨i, ?_⟩
      unfold coordEventTime at hi
      cases hact : S_act i
      · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hi
        by_cases hgt : sigma < -beta i
        · simp only [hgt, ↓reduceIte] at hi
          right
          refine ⟨rfl, hgt, ?_, ?_⟩
          · have h0 := hv.hinact_c0 i hact
            have h1 := hv.hinact_c1 i hact
            show seg.evalU t_next i = 0
            unfold AffineSeg.evalU; rw [h0, h1]; grind
          · have hne : -beta i - sigma ≠ 0 := by grind
            have hdt : t_next - t_cur = (st.tau - (alpha i - t_cur * beta i)) / (-beta i - sigma) := by grind
            have hcancel : (t_next - t_cur) * (-beta i - sigma) = st.tau - (alpha i - t_cur * beta i) := by
              rw [hdt, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
            rw [htau_next]; unfold AffineSeg.evalTau
            change alpha i - t_next * beta i = (st.tau - t_cur * sigma) + t_next * sigma
            grind
        · simp only [hgt, ↓reduceIte] at hi; grind
      · simp only [hact, ↓reduceIte] at hi
        by_cases hneg : du i < 0
        · simp only [hneg, ↓reduceIte] at hi
          left
          refine ⟨rfl, hneg, ?_⟩
          rw [hu_next_def i]
          have hne : du i ≠ 0 := by grind
          have hdt : t_next - t_cur = -(st.u.val i / du i) := by grind
          have hcancel : (t_next - t_cur) * du i = -st.u.val i := by
            rw [hdt]
            have h1 : (st.u.val i / du i) * du i = st.u.val i := by
              rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
            grind
          grind
        · simp only [hneg, ↓reduceIte] at hi; grind
  -- Show for active i that hits u_next = 0, du i ≤ 0 and i ∈ T_tie_next
  have hact_zero : ∀ i, S_act i = true → st_next.u.val i = 0 →
      du i ≤ 0 ∧ tieSupport n alpha beta t_next st_next.u.val st_next.tau i = true := by
    intro i hact hu0
    have hdu_le : du i ≤ 0 := by
      have hge := st.u.nonneg i
      have hdef := hu_next_def i
      apply Classical.byContradiction
      intro hpos
      have hm := Rat.mul_pos (show 0 < t_next - t_cur by grind) (show 0 < du i by grind)
      grind
    have htie : tieSupport n alpha beta t_next st_next.u.val st_next.tau i = true := by
      unfold tieSupport; simp only [decide_eq_true_eq]
      refine ⟨hu0, ?_⟩
      have hc0 := hv.hact_c0 i hact
      have hc1 := hv.hact_c1 i hact
      have hev : st_next.u.val i = seg.evalU t_next i := rfl
      rw [hu0] at hev
      unfold AffineSeg.evalU at hev
      rw [hc0, hc1] at hev
      rw [htau_next]; unfold AffineSeg.evalTau
      grind
    exact ⟨hdu_le, htie⟩
  -- Step 1: Evaluate H_next(sigma) > 0 = H_next(sigma_next), proving sigma < sigma_next
  have hH_pos : 0 < derivResidual n alpha beta t_next st_next.u.val st_next.tau sigma := by
    unfold derivResidual plEval
    rw [← hv.hc1_sum]
    have hsum_lt : fsum n du <
        fsum n (fun i =>
          (if posSupport n st_next.u.val i then -beta i - sigma else 0) +
          (if tieSupport n alpha beta t_next st_next.u.val st_next.tau i then max 0 (-beta i - sigma) else 0)) := by
      apply fsum_lt_of_le_of_exists_lt
      · intro i
        cases hact : S_act i
        · have hdu0 : du i = 0 := hv.hinact_c1 i hact
          have hu0 : st_next.u.val i = 0 := by
            show seg.evalU t_next i = 0
            unfold AffineSeg.evalU; rw [hv.hinact_c0 i hact, hv.hinact_c1 i hact]; grind
          have hp : posSupport n st_next.u.val i = false := by
            unfold posSupport; simp [hu0]
          rw [hdu0, hp]
          cases tieSupport n alpha beta t_next st_next.u.val st_next.tau i <;> simp <;> grind
        · have hdu_eq : du i = -beta i - sigma := hv.hact_c1 i hact
          by_cases hpos : 0 < st_next.u.val i
          · have hp : posSupport n st_next.u.val i = true := by unfold posSupport; simp [hpos]
            have ht : tieSupport n alpha beta t_next st_next.u.val st_next.tau i = false := by
              unfold tieSupport; simp only [decide_eq_false_iff_not]; intro h0; grind
            simp [hp, ht, hdu_eq]; grind
          · have hu0 : st_next.u.val i = 0 := by
              have hge := st_next.u.nonneg i; grind
            have hp : posSupport n st_next.u.val i = false := by unfold posSupport; simp [hu0]
            have ⟨_, ht⟩ := hact_zero i hact hu0
            simp [hp, ht, hdu_eq]; grind
      · rcases hwin with ⟨i, ⟨hact, hneg, hu0⟩ | ⟨hact, hgt, hu0, htie_eq⟩⟩
        · refine ⟨i, ?_⟩
          have hp : posSupport n st_next.u.val i = false := by unfold posSupport; simp [hu0]
          have ⟨_, ht⟩ := hact_zero i hact hu0
          have hdu_eq : du i = -beta i - sigma := hv.hact_c1 i hact
          simp [hp, ht, hdu_eq]; grind
        · refine ⟨i, ?_⟩
          have hdu0 : du i = 0 := hv.hinact_c1 i hact
          have hp : posSupport n st_next.u.val i = false := by unfold posSupport; simp [hu0]
          have ht : tieSupport n alpha beta t_next st_next.u.val st_next.tau i = true := by
            unfold tieSupport; simp [hu0, htie_eq]
          simp [hp, ht, hdu0]; grind
    have hdu0 : fsum n du = 0 := hv.hc1_sum
    grind
  have hsigma_lt : sigma < sigma_next := by
    apply Classical.byContradiction
    intro hle
    have hanti := plEval_antitone n (fun i => -beta i)
      (posSupport n st_next.u.val) (tieSupport n alpha beta t_next st_next.u.val st_next.tau)
      0 sigma_next sigma (by grind)
    have hzero : derivResidual n alpha beta t_next st_next.u.val st_next.tau sigma_next = 0 :=
      solveRightDeriv_spec n hn alpha beta t_next st_next.u st_next.tau
    unfold derivResidual at hH_pos hzero
    grind
  -- Step 2: 3-state potential strictly decreases
  refine ⟨hsigma_lt, ?_⟩
  change statePotential n beta S_next sigma_next < statePotential n beta S_act sigma
  unfold statePotential
  apply natFinSum_lt
  · intro i
    unfold coordState
    cases hact : S_act i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : sigma < -beta i
      · simp only [hgt, ↓reduceIte]
        cases S_next i <;> by_cases hgt' : sigma_next < -beta i <;> simp [hgt']
      · simp only [hgt, ↓reduceIte]
        have hgt' : ¬(sigma_next < -beta i) := by grind
        have hu0 : st_next.u.val i = 0 := by
          show seg.evalU t_next i = 0
          unfold AffineSeg.evalU; rw [hv.hinact_c0 i hact, hv.hinact_c1 i hact]; grind
        have hSn : S_next i = false := by
          unfold S_next activeSetOf posSupport
          simp [hu0, hgt']
        simp [hSn, hgt']
    · simp only [↓reduceIte]
      cases hSn : S_next i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hp_f : posSupport n st_next.u.val i = false := by
          unfold S_next activeSetOf at hSn
          cases hp : posSupport n st_next.u.val i <;> simp_all
        have hu0 : st_next.u.val i = 0 := by
          have hge := st_next.u.nonneg i
          unfold posSupport at hp_f; simp at hp_f; grind
        have ⟨hdu_le, _⟩ := hact_zero i hact hu0
        have hdu_eq : du i = -beta i - sigma := hv.hact_c1 i hact
        have hgt' : ¬(sigma_next < -beta i) := by grind
        simp [hgt']
      · simp
  · rcases hwin with ⟨i, ⟨hact, hneg, hu0⟩ | ⟨hact, hgt, hu0, htie_eq⟩⟩
    · refine ⟨i, ?_⟩
      have hdu_eq : du i = -beta i - sigma := hv.hact_c1 i hact
      have hgt' : ¬(sigma_next < -beta i) := by grind
      have hSn : S_next i = false := by
        unfold S_next activeSetOf posSupport
        simp [hu0, hgt']
      unfold coordState
      simp [hact, hSn, hgt']
    · refine ⟨i, ?_⟩
      unfold coordState
      simp only [hact, Bool.false_eq_true, ↓reduceIte, hgt]
      by_cases hgt' : sigma_next < -beta i
      · have hSn : S_next i = true := by
          unfold S_next activeSetOf tieSupport
          simp [hu0, htie_eq, hgt']
        simp [hSn]
      · have hSn : S_next i = false := by
          unfold S_next activeSetOf posSupport
          simp [hu0, hgt']
        simp [hSn, hgt']

/-! ## Section 4: Executable Parametric Active-Set Sweep and Exact Termination Bound -/

/-- Fuel-bounded recursive sweep from `t_cur` to `1`. -/
def sweepAux (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) :
    (fuel : Nat) → (t_cur : Rat) → KKTState n alpha beta t_cur → List (AffineSeg n)
  | 0, _, _ => []
  | fuel + 1, t_cur, st =>
    if hlt : t_cur < 1 then
      let seg := stepSeg n hn alpha beta t_cur st
      if seg.b < 1 then
        seg :: sweepAux n hn alpha beta fuel seg.b (stepNextState n hn alpha beta t_cur hlt st)
      else
        [seg]
    else []

theorem sweepAux_spec (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat)
    (fuel : Nat) (t_cur : Rat) (ht_lt : t_cur < 1) (st : KKTState n alpha beta t_cur)
    (hfuel : statePotential n beta
      (stepSeg n hn alpha beta t_cur st).active
      (stepSeg n hn alpha beta t_cur st).sigma ≤ fuel) :
    let segs := sweepAux n hn alpha beta fuel t_cur st
    Covers (·.a) (·.b) t_cur segs 1 ∧
    (∀ s ∈ segs, SegValid n alpha beta s) ∧
    segs.length ≤ fuel := by
  induction fuel generalizing t_cur st with
  | zero =>
    -- Impossible: active set contains S_pos (nonempty), so statePotential ≥ 1
    exfalso
    rcases exists_posSupport n st.u with ⟨i0, hi0⟩
    have hact : (stepSeg n hn alpha beta t_cur st).active i0 = true := by
      unfold stepSeg activeSetOf; dsimp; simp [hi0]
    have hpos : 0 < statePotential n beta
        (stepSeg n hn alpha beta t_cur st).active
        (stepSeg n hn alpha beta t_cur st).sigma := by
      unfold statePotential
      apply natFinSum_pos_of_exists
      exact ⟨i0, by unfold coordState; simp [hact]⟩
    omega
  | succ k ih =>
    simp only [sweepAux, ht_lt, ↓reduceDIte]
    have hv := stepSeg_valid n hn alpha beta t_cur ht_lt st
    have hble := stepSeg_b_le_one n hn alpha beta t_cur st
    by_cases hnext : (stepSeg n hn alpha beta t_cur st).b < 1
    · simp only [hnext, ↓reduceIte]
      have ⟨_, hpot_lt⟩ := step_potential_lt n hn alpha beta t_cur ht_lt st hnext
      have hfuel' : statePotential n beta
          (stepSeg n hn alpha beta (stepSeg n hn alpha beta t_cur st).b
            (stepNextState n hn alpha beta t_cur ht_lt st)).active
          (stepSeg n hn alpha beta (stepSeg n hn alpha beta t_cur st).b
            (stepNextState n hn alpha beta t_cur ht_lt st)).sigma ≤ k := by
        unfold stepSeg at hfuel hpot_lt ⊢; dsimp only at hfuel hpot_lt ⊢
        omega
      have ⟨hcov, hval, hlen⟩ :=
        ih (stepSeg n hn alpha beta t_cur st).b hnext
          (stepNextState n hn alpha beta t_cur ht_lt st) hfuel'
      refine ⟨Covers.cons rfl hv.hab hcov, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact hv
        · exact hval s hmem
      · simp only [List.length_cons]; omega
    · simp only [hnext, ↓reduceIte]
      have hbeq : (stepSeg n hn alpha beta t_cur st).b = 1 := by grind
      refine ⟨Covers.cons rfl hv.hab (by rw [hbeq]; exact Covers.nil 1), ?_, ?_⟩
      · intro s hs
        simp only [List.mem_singleton] at hs
        subst hs; exact hv
      · simp only [List.length_singleton]; omega

/-- Executable exact-rational parametric active-set sweep on `[0, 1]`:
computes the complete piecewise-affine optimal trajectory `u(t) = Proj_{Δ_n}(α - t β)`. -/
def activeSetSweep (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) : List (AffineSeg n) :=
  sweepAux n hn alpha beta (2 * n - 1) 0 (initKKTState n hn alpha beta)

theorem activeSetSweep_spec (n : Nat) (hn : 0 < n) (alpha beta : Fin n → Rat) :
    let segs := activeSetSweep n hn alpha beta
    Covers (·.a) (·.b) 0 segs 1 ∧
    (∀ s ∈ segs, SegValid n alpha beta s) ∧
    segs.length ≤ 2 * n - 1 := by
  unfold activeSetSweep
  apply sweepAux_spec n hn alpha beta (2 * n - 1) 0 (by decide) (initKKTState n hn alpha beta)
  unfold statePotential
  apply natFinSum_le_two_mul_sub_one
  · intro i; unfold coordState
    cases (stepSeg n hn alpha beta 0 (initKKTState n hn alpha beta)).active i <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases h : (stepSeg n hn alpha beta 0 (initKKTState n hn alpha beta)).sigma < -beta i <;>
        simp [h]
    · omega
  · rcases exists_posSupport n (initKKTState n hn alpha beta).u with ⟨i0, hi0⟩
    refine ⟨i0, ?_⟩
    have hact : (stepSeg n hn alpha beta 0 (initKKTState n hn alpha beta)).active i0 = true := by
      unfold stepSeg activeSetOf; dsimp; simp [hi0]
    unfold coordState; simp [hact]

/-! ## Section 5: Exact Segment Clipping (`clipSegs`) and Two-Pointer Refinement (`mergeSegs`) -/

/-- Clip a partition of `[0, 1]` to a subinterval `[lo, hi]`. -/
def clipSegs (lo hi : Rat) : List (AffineSeg n) → List (AffineSeg n)
  | [] => []
  | s :: rest =>
    let a' := max lo s.a
    let b' := min hi s.b
    if a' < b' then { s with a := a', b := b' } :: clipSegs lo hi rest
    else clipSegs lo hi rest

private theorem clipSegs_covers_clamp (lo hi : Rat) (hlohi : lo ≤ hi) :
    ∀ {u v : Rat} {segs : List (AffineSeg n)},
      Covers (·.a) (·.b) u segs v →
      Covers (·.a) (·.b) (min hi (max lo u)) (clipSegs lo hi segs) (min hi (max lo v)) := by
  intro u v segs hcov
  induction hcov with
  | nil u => exact Covers.nil (min hi (max lo u))
  | @cons u v s rest ha hle hrest ih =>
    simp only [clipSegs]
    subst ha
    by_cases hlt : max lo s.a < min hi s.b
    · simp only [hlt, ↓reduceIte]
      have hcl_a : min hi (max lo s.a) = max lo s.a := by grind
      have hcl_b : min hi (max lo s.b) = min hi s.b := by grind
      rw [hcl_a]
      exact Covers.cons rfl (by dsimp; grind) (by dsimp; rw [← hcl_b]; exact ih)
    · simp only [hlt, ↓reduceIte]
      have hcl_eq : min hi (max lo s.a) = min hi (max lo s.b) := by grind
      rw [hcl_eq]; exact ih

theorem clipSegs_covers {u v lo hi : Rat} {segs : List (AffineSeg n)}
    (hcov : Covers (·.a) (·.b) u segs v)
    (h1 : u ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ v) :
    Covers (·.a) (·.b) lo (clipSegs lo hi segs) hi := by
  have hc := clipSegs_covers_clamp lo hi h2 hcov
  have hcl_u : min hi (max lo u) = lo := by grind
  have hcl_v : min hi (max lo v) = hi := by grind
  rw [hcl_u, hcl_v] at hc
  exact hc

theorem clipSegs_valid {n : Nat} {alpha beta : Fin n → Rat} (lo hi : Rat)
    {segs : List (AffineSeg n)} (hval : ∀ s ∈ segs, SegValid n alpha beta s) :
    ∀ s ∈ clipSegs lo hi segs, SegValid n alpha beta s := by
  induction segs with
  | nil => intro s hs; cases hs
  | cons x rest ih =>
    simp only [clipSegs]
    have hx := hval x (List.mem_cons_self ..)
    have hrest := ih (fun y hy => hval y (List.mem_cons_of_mem x hy))
    by_cases hlt : max lo x.a < min hi x.b
    · simp only [hlt, ↓reduceIte]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hx.subinterval (by grind) (by grind) (by grind)
      · exact hrest s hmem
    · simp only [hlt, ↓reduceIte]
      exact hrest

/-- Two-pointer common refinement of two partitions covering the same interval `[u, v]`. -/
def mergeSegs : List (AffineSeg n) → List (AffineSeg n) → List (AffineSeg n × AffineSeg n)
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    let m := min x.b y.b
    let pair := ({ x with b := m }, { y with b := m })
    if x.b < y.b then pair :: mergeSegs xs ({ y with a := m } :: ys)
    else if y.b < x.b then pair :: mergeSegs ({ x with a := m } :: xs) ys
    else pair :: mergeSegs xs ys
termination_by xs ys => xs.length + ys.length

theorem mergeSegs_spec {n : Nat}
    {alpha1 beta1 alpha2 beta2 : Fin n → Rat}
    {u v : Rat} {xs ys : List (AffineSeg n)}
    (hx : Covers (·.a) (·.b) u xs v) (hy : Covers (·.a) (·.b) u ys v)
    (hvx : ∀ x ∈ xs, SegValid n alpha1 beta1 x)
    (hvy : ∀ y ∈ ys, SegValid n alpha2 beta2 y) :
    let zs := mergeSegs xs ys
    Covers (fun p => p.1.a) (fun p => p.1.b) u zs v ∧
    (∀ p ∈ zs, p.1.a = p.2.a ∧ p.1.b = p.2.b ∧
      SegValid n alpha1 beta1 p.1 ∧ SegValid n alpha2 beta2 p.2) := by
  dsimp only
  match xs, ys with
  | [], [] =>
    cases hx; cases hy
    simp only [mergeSegs]
    exact ⟨Covers.nil _, fun _ h => nomatch h⟩
  | [], y :: ys' =>
    cases hx
    cases hy with
    | cons hya hyle hyrest =>
      simp only [mergeSegs]
      exact ⟨Covers.nil _, fun _ h => nomatch h⟩
  | x :: xs', [] =>
    cases hy
    cases hx with
    | cons hxa hxle hxrest =>
      simp only [mergeSegs]
      exact ⟨Covers.nil _, fun _ h => nomatch h⟩
  | x :: xs', y :: ys' =>
    cases hx with
    | cons hxa hxle hxrest =>
      cases hy with
      | cons hya hyle hyrest =>
        simp only [mergeSegs]
        have hvx0 := hvx x (List.mem_cons_self ..)
        have hvy0 := hvy y (List.mem_cons_self ..)
        have hvx_rest := fun s hs => hvx s (List.mem_cons_of_mem x hs)
        have hvy_rest := fun s hs => hvy s (List.mem_cons_of_mem y hs)
        by_cases hlt1 : x.b < y.b
        · simp only [hlt1, ↓reduceIte]
          have hm : min x.b y.b = x.b := by grind
          rw [hm]
          have hy' : Covers (·.a) (·.b) x.b ({ y with a := x.b } :: ys') v :=
            Covers.cons rfl (by grind) hyrest
          have hvy' : ∀ s ∈ ({ y with a := x.b } :: ys'), SegValid n alpha2 beta2 s := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | hmem
            · exact hvy0.subinterval (by grind) (by grind) Rat.le_refl
            · exact hvy_rest s hmem
          have ⟨hcov, hall⟩ := mergeSegs_spec hxrest hy' hvx_rest hvy'
          refine ⟨Covers.cons hxa hxle hcov, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨by grind, rfl,
              hvx0.subinterval Rat.le_refl hxle Rat.le_refl,
              hvy0.subinterval Rat.le_refl (by grind) (by grind)⟩
          · exact hall p hmem
        · simp only [hlt1, ↓reduceIte]
          by_cases hlt2 : y.b < x.b
          · simp only [hlt2, ↓reduceIte]
            have hm : min x.b y.b = y.b := by grind
            rw [hm]
            have hx' : Covers (·.a) (·.b) y.b ({ x with a := y.b } :: xs') v :=
              Covers.cons rfl (by grind) hxrest
            have hvx' : ∀ s ∈ ({ x with a := y.b } :: xs'), SegValid n alpha1 beta1 s := by
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact hvx0.subinterval (by grind) (by grind) Rat.le_refl
              · exact hvx_rest s hmem
            have ⟨hcov, hall⟩ := mergeSegs_spec hx' hyrest hvx' hvy_rest
            refine ⟨Covers.cons hxa (by grind) hcov, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact ⟨by grind, rfl,
                hvx0.subinterval Rat.le_refl (by grind) (by grind),
                hvy0.subinterval Rat.le_refl hyle Rat.le_refl⟩
            · exact hall p hmem
          · simp only [hlt2, ↓reduceIte]
            have hbeq : x.b = y.b := by grind
            have hm : min x.b y.b = x.b := by grind
            rw [hm]
            have hyrest' : Covers (·.a) (·.b) x.b ys' v := by rw [hbeq]; exact hyrest
            have ⟨hcov, hall⟩ := mergeSegs_spec hxrest hyrest' hvx_rest hvy_rest
            refine ⟨Covers.cons hxa hxle hcov, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact ⟨by grind, rfl,
                hvx0.subinterval Rat.le_refl hxle Rat.le_refl,
                hvy0.subinterval Rat.le_refl (by grind) (by grind)⟩
            · exact hall p hmem
termination_by xs.length + ys.length

private theorem covers_sum1_eq_zero {n : Nat}
    (F : AffineSeg n → Rat) (hzero : ∀ s : AffineSeg n, s.a = s.b → F s = 0)
    {u v : Rat} {xs : List (AffineSeg n)} (hcov : Covers (·.a) (·.b) u xs v) (huv : u = v) :
    sum1 xs F = 0 := by
  induction hcov with
  | nil _ => rfl
  | @cons a b s rest hsa hsle hsr ih =>
    have hrl := hsr.le
    have hs_eq : s.a = s.b := by grind
    have hsb : s.b = b := by grind
    simp only [sum1_cons, hzero s hs_eq, ih hsb]; grind

/-- Additive segment functionals are invariant under `mergeSegs` (left projection). -/
theorem mergeSegs_sum_left {n : Nat}
    (F : AffineSeg n → Rat)
    (hzero : ∀ s : AffineSeg n, s.a = s.b → F s = 0)
    (hsplit : ∀ (s : AffineSeg n) (m : Rat), s.a ≤ m → m ≤ s.b →
      F { s with b := m } + F { s with a := m } = F s)
    {u v : Rat} {xs ys : List (AffineSeg n)}
    (hx : Covers (·.a) (·.b) u xs v) (hy : Covers (·.a) (·.b) u ys v) :
    sum1 (mergeSegs xs ys) (fun p => F p.1) = sum1 xs F := by
  match xs, ys with
  | [], _ => simp [mergeSegs, sum1, listSum]
  | x :: xs', [] =>
    cases hy
    have hzero_all := covers_sum1_eq_zero F hzero hx rfl
    simp only [mergeSegs, sum1_nil, hzero_all]
  | x :: xs', y :: ys' =>
    cases hx with
    | cons hxa hxle hxrest =>
      cases hy with
      | cons hya hyle hyrest =>
        simp only [mergeSegs]
        by_cases hlt1 : x.b < y.b
        · simp only [hlt1, ↓reduceIte]
          have hm : min x.b y.b = x.b := by grind
          rw [hm, sum1_cons, sum1_cons]
          have hy' : Covers (·.a) (·.b) x.b ({ y with a := x.b } :: ys') v :=
            Covers.cons rfl (by grind) hyrest
          have ih := mergeSegs_sum_left F hzero hsplit hxrest hy'
          have hxeq : ({ x with b := x.b } : AffineSeg n) = x := rfl
          rw [hxeq, ih]
        · simp only [hlt1, ↓reduceIte]
          by_cases hlt2 : y.b < x.b
          · simp only [hlt2, ↓reduceIte]
            have hm : min x.b y.b = y.b := by grind
            rw [hm, sum1_cons]
            have hx' : Covers (·.a) (·.b) y.b ({ x with a := y.b } :: xs') v :=
              Covers.cons rfl (by grind) hxrest
            have ih := mergeSegs_sum_left F hzero hsplit hx' hyrest
            rw [ih, sum1_cons, sum1_cons]
            have hsp := hsplit x y.b (by grind) (by grind)
            grind
          · simp only [hlt2, ↓reduceIte]
            have hbeq : x.b = y.b := by grind
            have hm : min x.b y.b = x.b := by grind
            rw [hm, sum1_cons, sum1_cons]
            have hyrest' : Covers (·.a) (·.b) x.b ys' v := by rw [hbeq]; exact hyrest
            have ih := mergeSegs_sum_left F hzero hsplit hxrest hyrest'
            have hxeq : ({ x with b := x.b } : AffineSeg n) = x := rfl
            rw [hxeq, ih]
termination_by xs.length + ys.length

/-- Additive segment functionals are invariant under `mergeSegs` (right projection). -/
theorem mergeSegs_sum_right {n : Nat}
    (G : AffineSeg n → Rat)
    (hzero : ∀ s : AffineSeg n, s.a = s.b → G s = 0)
    (hsplit : ∀ (s : AffineSeg n) (m : Rat), s.a ≤ m → m ≤ s.b →
      G { s with b := m } + G { s with a := m } = G s)
    {u v : Rat} {xs ys : List (AffineSeg n)}
    (hx : Covers (·.a) (·.b) u xs v) (hy : Covers (·.a) (·.b) u ys v) :
    sum1 (mergeSegs xs ys) (fun p => G p.2) = sum1 ys G := by
  match xs, ys with
  | [], [] => simp [mergeSegs, sum1, listSum]
  | _ :: _, [] => simp [mergeSegs, sum1, listSum]
  | [], y :: ys' =>
    cases hx
    have hzero_all := covers_sum1_eq_zero G hzero hy rfl
    simp only [mergeSegs, sum1_nil, hzero_all]
  | x :: xs', y :: ys' =>
    cases hx with
    | cons hxa hxle hxrest =>
      cases hy with
      | cons hya hyle hyrest =>
        simp only [mergeSegs]
        by_cases hlt1 : x.b < y.b
        · simp only [hlt1, ↓reduceIte]
          have hm : min x.b y.b = x.b := by grind
          rw [hm, sum1_cons]
          have hy' : Covers (·.a) (·.b) x.b ({ y with a := x.b } :: ys') v :=
            Covers.cons rfl (by grind) hyrest
          have ih := mergeSegs_sum_right G hzero hsplit hxrest hy'
          rw [ih, sum1_cons, sum1_cons]
          have hsp := hsplit y x.b (by grind) (by grind)
          grind
        · simp only [hlt1, ↓reduceIte]
          by_cases hlt2 : y.b < x.b
          · simp only [hlt2, ↓reduceIte]
            have hm : min x.b y.b = y.b := by grind
            rw [hm, sum1_cons, sum1_cons]
            have hx' : Covers (·.a) (·.b) y.b ({ x with a := y.b } :: xs') v :=
              Covers.cons rfl (by grind) hxrest
            have ih := mergeSegs_sum_right G hzero hsplit hx' hyrest
            have hyeq : ({ y with b := y.b } : AffineSeg n) = y := rfl
            rw [hyeq, ih]
          · simp only [hlt2, ↓reduceIte]
            have hbeq : x.b = y.b := by grind
            have hm : min x.b y.b = x.b := by grind
            rw [hm, sum1_cons, sum1_cons]
            have hyrest' : Covers (·.a) (·.b) x.b ys' v := by rw [hbeq]; exact hyrest
            have ih := mergeSegs_sum_right G hzero hsplit hxrest hyrest'
            have hyeq : ({ y with b := x.b } : AffineSeg n) = y := by
              cases y; dsimp at hbeq ⊢; subst hbeq; rfl
            rw [hyeq, ih]
termination_by xs.length + ys.length

end SymmetricNash
