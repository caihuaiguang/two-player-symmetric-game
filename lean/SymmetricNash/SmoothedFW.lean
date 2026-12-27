/-
SymmetricNash/SmoothedFW.lean — Exact-Rational l2-Smoothed Frank-Wolfe Algorithm
and Zero-Calculus Piecewise-Polynomial Formalization over `Rat`.

Replaces the nested proximal DC / GLS ellipsoid / KTK QP / SignedIBP / Hölder-1/2 pipeline
with a single-loop exact-rational l2-smoothed Frank-Wolfe solver whose entire calculus and
optimization theory is exact piecewise-polynomial algebra over `Rat` (zero Mathlib, zero
`sorry`, zero `native_decide`, zero unproved continuous integral hypotheses).

Sections:
  1. Norms, simplex geometry, rotated-payoff l1-curvature, and constructive grid rounding
     `roundSimplex` with exact error `‖roundSimplex_N(z) - z‖_1 ≤ n / N`.
  2. l2-smoothed support function `M_t^{(η)}(p)` — strong concavity, `1/(2η)` gap,
     co-coercivity, and zero-calculus exact quadratic upper bound (`l1` curvature `η n / 8`).
  3. Exact piecewise-polynomial calculus via Simpson's cubic identity:
     - exact active-set quadratic formula for `M_{a+ξ}^{(η)}(p)`,
     - exact smoothed IBP `f_P^{(η)}(p) + ⟨Sp, q_P^{(η)}⟩ = M_0^{(η)}(p)` (exact atom cancellation),
     - exact smoothed Euler inequality `f_P^{(η)}(p) ≤ ⟨∇f_P^{(η)}(p), p⟩`,
     - exact full-potential `l1`-smoothness `L_1 = η n / 4 + 1/2`, range `[-1 - 1/(2η), 1/2]`,
       and tangent dual-norm bound `|⟨∇Φ, p' - p⟩| ≤ ‖p' - p‖_1`.
  4. Grid-rounded Frank-Wolfe net descent `≥ ε_fw^2 / (16 L_1)` and exact `O(n / δ^3)`
     polynomial iteration termination theorem (`T > 32 L_1 / ε_fw^2`).
  5. Exact piecewise-affine endpoint-Bernstein bilinear kernel expansion, biquadratic
     Bernstein moment bound, and end-to-end regret closure
     `R_min ≤ (Y + I_cert + ε_fw + 1/(2η)) / (1 + Y)`.
-/
import SymmetricNash.FinSum
import SymmetricNash.KernelOpt
import SymmetricNash.KernelClosure

namespace SymmetricNash

/-! ### Section 1: Norms, Simplex Geometry, and Constructive Grid Rounding -/

/-- `l1` norm `‖x‖_1 = ∑_i |x_i|` over `Rat`. -/
def l1Norm (n : Nat) (x : Fin n → Rat) : Rat :=
  fsum n (fun i => (x i).abs)

/-- Squared `l2` norm `‖x‖_2^2 = ∑_i x_i^2` over `Rat`. -/
def l2Sq (n : Nat) (x : Fin n → Rat) : Rat :=
  dot n x x

theorem rat_abs_nonneg (a : Rat) : 0 ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem rat_le_abs (a : Rat) : a ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem rat_neg_le_abs (a : Rat) : -a ≤ a.abs := by
  unfold Rat.abs; split <;> grind

theorem rat_abs_le_of_bounds {a b : Rat} (h1 : -b ≤ a) (h2 : a ≤ b) : a.abs ≤ b := by
  unfold Rat.abs; split <;> grind

theorem rat_abs_mul_le {a b M : Rat} (hM : a.abs ≤ M) : a * b ≤ M * b.abs := by
  have h1 : -M ≤ a := by have := rat_neg_le_abs a; grind
  have h2 : a ≤ M := by have := rat_le_abs a; grind
  unfold Rat.abs
  split
  · rename_i hb
    have := Rat.mul_nonneg (show 0 ≤ M - a by grind) hb
    grind
  · rename_i hb
    have := Rat.mul_nonneg (show 0 ≤ a + M by grind) (show 0 ≤ -b by grind)
    grind

theorem rat_abs_fsum_le (n : Nat) (f : Fin n → Rat) :
    (fsum n f).abs ≤ fsum n (fun i => (f i).abs) := by
  apply rat_abs_le_of_bounds
  · have h : fsum n (fun i => -((f i).abs)) ≤ fsum n f := by
      apply fsum_le; intro i; have := rat_neg_le_abs (f i); grind
    rw [fsum_neg] at h
    exact h
  · apply fsum_le; intro i; exact rat_le_abs (f i)

theorem l1Norm_nonneg (n : Nat) (x : Fin n → Rat) : 0 ≤ l1Norm n x := by
  unfold l1Norm; apply fsum_nonneg; intro i; exact rat_abs_nonneg (x i)

theorem l2Sq_nonneg (n : Nat) (x : Fin n → Rat) : 0 ≤ l2Sq n x := by
  unfold l2Sq dot; apply fsum_nonneg; intro i; exact sq_nonneg (x i)

/-- Kronecker delta finite sum `∑_j (if j = i then c else 0) = c`. -/
theorem fsum_ite_eq (n : Nat) (i : Fin n) (c : Rat) :
    fsum n (fun j => if j = i then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [fsum]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have hz : fsum m (fun j : Fin m => if j.castSucc = Fin.last m then c else 0) = 0 := by
        have hcongr : fsum m (fun j : Fin m => if j.castSucc = Fin.last m then c else 0) =
                      fsum m (fun _ => (0 : Rat)) := by
          apply fsum_congr; intro j
          have hne : j.castSucc ≠ Fin.last m := fun h => by
            have hv := congrArg Fin.val h; simp at hv; omega
          simp [hne]
        rw [hcongr, fsum_zero]
      simp [hz]; grind
    · have hlt : i.val < m := by
        have hi := i.isLt
        have hne : i.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      let i' : Fin m := ⟨i.val, hlt⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hlast_ne : Fin.last m ≠ i := fun h => hlast h.symm
      simp only [hlast_ne, ↓reduceIte]
      have hsub : fsum m (fun j : Fin m => if j.castSucc = i then c else 0) =
                  fsum m (fun j : Fin m => if j = i' then c else 0) := by
        apply fsum_congr; intro j
        by_cases hji : j = i'
        · subst hji; simp [hi']
        · have hne : j.castSucc ≠ i := fun h =>
            hji (Fin.ext (by have hv := congrArg Fin.val h; simpa [i'] using hv))
          simp [hji, hne]
      rw [hsub, ih i']
      grind

/-- Pure-action vertex `e_i ∈ Δ_n`. -/
def simplexVertex (n : Nat) (i : Fin n) : Simplex n where
  val := fun j => if j = i then 1 else 0
  nonneg := fun j => by split <;> grind
  sum_eq_one := fsum_ite_eq n i 1

/-- Convex combination `(1 - α) p + α q ∈ Δ_n` for `α ∈ [0, 1]`. -/
def simplexMix (n : Nat) (alpha : Rat) (h0 : 0 ≤ alpha) (h1 : alpha ≤ 1)
    (p q : Simplex n) : Simplex n where
  val := fun i => (1 - alpha) * p.val i + alpha * q.val i
  nonneg := fun i => by
    have hA := Rat.mul_nonneg (show 0 ≤ 1 - alpha by grind) (p.nonneg i)
    have hB := Rat.mul_nonneg h0 (q.nonneg i)
    grind
  sum_eq_one := by
    rw [fsum_add, fsum_mul_left, fsum_mul_left, p.sum_eq_one, q.sum_eq_one]
    grind

/-- Every coordinate of `u ∈ Δ_n` satisfies `u_i ≤ 1`. -/
theorem simplex_le_one (n : Nat) (u : Simplex n) (i : Fin n) : u.val i ≤ 1 := by
  have h1 : fsum n (fun j => if j = i then u.val i else 0) ≤ fsum n u.val := by
    apply fsum_le; intro j
    split
    · rename_i h; subst h; grind
    · exact u.nonneg j
  rw [fsum_ite_eq, u.sum_eq_one] at h1
  exact h1

/-- Every `u ∈ Δ_n` satisfies `‖u‖_2^2 ≤ 1`. -/
theorem simplex_l2_sq_le_one (n : Nat) (u : Simplex n) : l2Sq n u.val ≤ 1 := by
  unfold l2Sq dot
  calc fsum n (fun i => u.val i * u.val i)
    _ ≤ fsum n u.val := by
        apply fsum_le; intro i
        have h0 := u.nonneg i
        have h1 := simplex_le_one n u i
        have := Rat.mul_nonneg h0 (show 0 ≤ 1 - u.val i by grind)
        grind
    _ = 1 := u.sum_eq_one

/-- Difference of two simplex vectors has zero sum. -/
theorem simplex_diff_sum_zero (n : Nat) (p1 p2 : Simplex n) :
    fsum n (fun i => p2.val i - p1.val i) = 0 := by
  rw [fsum_sub, p2.sum_eq_one, p1.sum_eq_one]; grind

/-- `‖p₂ - p₁‖_1 ≤ 2` for any `p₁, p₂ ∈ Δ_n`. -/
theorem simplex_diff_l1_le_two (n : Nat) (p1 p2 : Simplex n) :
    l1Norm n (fun i => p2.val i - p1.val i) ≤ 2 := by
  unfold l1Norm
  calc fsum n (fun i => (p2.val i - p1.val i).abs)
    _ ≤ fsum n (fun i => p2.val i + p1.val i) := by
        apply fsum_le; intro i
        have h1 := p1.nonneg i
        have h2 := p2.nonneg i
        apply rat_abs_le_of_bounds <;> grind
    _ = fsum n p2.val + fsum n p1.val := fsum_add n p2.val p1.val
    _ = 2 := by rw [p2.sum_eq_one, p1.sum_eq_one]; grind

/-- Tangent dual-norm bound: if `∑ d_i = 0` and `v_i ∈ [lo, hi]` for all `i`, then
`|⟨v, d⟩| ≤ ((hi - lo) / 2) * ‖d‖_1`. -/
theorem dot_zero_sum_abs_le_half_width (n : Nat) (v d : Fin n → Rat) (lo hi : Rat)
    (hd : fsum n d = 0) (hv : ∀ i, lo ≤ v i ∧ v i ≤ hi) :
    (dot n v d).abs ≤ ((hi - lo) / 2) * l1Norm n d := by
  let mid : Rat := (lo + hi) / 2
  let hw : Rat := (hi - lo) / 2
  have hshift : dot n v d = fsum n (fun i => (v i - mid) * d i) := by
    unfold dot
    have h1 : fsum n (fun i => (v i - mid) * d i) =
              fsum n (fun i => v i * d i) - mid * fsum n d := by
      rw [← fsum_mul_left, ← fsum_sub]
      apply fsum_congr; intro i; grind
    rw [h1, hd]; grind
  rw [hshift]
  calc (fsum n (fun i => (v i - mid) * d i)).abs
    _ ≤ fsum n (fun i => ((v i - mid) * d i).abs) := rat_abs_fsum_le n _
    _ ≤ fsum n (fun i => hw * (d i).abs) := by
        apply fsum_le; intro i
        have hvi := hv i
        have hvm : (v i - mid).abs ≤ hw := by
          apply rat_abs_le_of_bounds <;> grind
        apply rat_abs_le_of_bounds
        · have := rat_abs_mul_le (a := -(v i - mid)) (b := d i) (M := hw) (by
            apply rat_abs_le_of_bounds <;> grind)
          grind
        · exact rat_abs_mul_le hvm
    _ = hw * l1Norm n d := by rw [fsum_mul_left]; rfl

/-- Rotated payoff matrix-vector product `(R_t x)_i = (1 - t)(Ax)_i - t(A^T x)_i`. -/
def rotMatVec (n : Nat) (A : Fin n → Fin n → Rat) (t : Rat) (x : Fin n → Rat) (i : Fin n) : Rat :=
  (1 - t) * matVec n A x i - t * matTVec n A x i

/-- Transpose rotated payoff `(R_t^T u)_i = (1 - t)(A^T u)_i - t(Au)_i`. -/
def rotMatTVec (n : Nat) (A : Fin n → Fin n → Rat) (t : Rat) (u : Fin n → Rat) (i : Fin n) : Rat :=
  (1 - t) * matTVec n A u i - t * matVec n A u i

theorem dot_rotMatTVec (n : Nat) (A : Fin n → Fin n → Rat) (t : Rat) (u x : Fin n → Rat) :
    dot n (rotMatTVec n A t u) x = dot n u (rotMatVec n A t x) := by
  have h1 : dot n (rotMatTVec n A t u) x =
            (1 - t) * dot n (matTVec n A u) x - t * dot n (matVec n A u) x := by
    unfold dot rotMatTVec
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro i; grind
  have h2 : dot n u (rotMatVec n A t x) =
            (1 - t) * bilin n A u x - t * dot n u (matTVec n A x) := by
    unfold bilin rotMatVec dot
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub]
    apply fsum_congr; intro i; grind
  rw [h1, h2, dot_matTVec, dot_comm n u (matTVec n A x), dot_matTVec,
      dot_comm n (matVec n A u) x]
  rfl

theorem matVec_simplex_bounds (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (x : Simplex n) (i : Fin n) :
    0 ≤ matVec n A x.val i ∧ matVec n A x.val i ≤ 1 := by
  unfold matVec
  constructor
  · apply fsum_nonneg; intro j; exact Rat.mul_nonneg (hA0 i j) (x.nonneg j)
  · calc fsum n (fun j => A i j * x.val j)
      _ ≤ fsum n x.val := by
          apply fsum_le; intro j
          have := Rat.mul_nonneg (show 0 ≤ 1 - A i j by have := hA1 i j; grind) (x.nonneg j)
          grind
      _ = 1 := x.sum_eq_one

theorem matTVec_simplex_bounds (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (x : Simplex n) (i : Fin n) :
    0 ≤ matTVec n A x.val i ∧ matTVec n A x.val i ≤ 1 := by
  unfold matTVec
  constructor
  · apply fsum_nonneg; intro j; exact Rat.mul_nonneg (hA0 j i) (x.nonneg j)
  · calc fsum n (fun j => A j i * x.val j)
      _ ≤ fsum n x.val := by
          apply fsum_le; intro j
          have := Rat.mul_nonneg (show 0 ≤ 1 - A j i by have := hA1 j i; grind) (x.nonneg j)
          grind
      _ = 1 := x.sum_eq_one

theorem rotMatVec_bounds (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Simplex n) (i : Fin n) :
    -t ≤ rotMatVec n A t p.val i ∧ rotMatVec n A t p.val i ≤ 1 - t := by
  have hm := matVec_simplex_bounds n A hA0 hA1 p i
  have hmt := matTVec_simplex_bounds n A hA0 hA1 p i
  unfold rotMatVec
  have h1 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) hm.1
  have h2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 1 - matVec n A p.val i by grind)
  have h3 := Rat.mul_nonneg ht0 hmt.1
  have h4 := Rat.mul_nonneg ht0 (show 0 ≤ 1 - matTVec n A p.val i by grind)
  grind

theorem rotMatTVec_bounds (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : Simplex n) (i : Fin n) :
    -t ≤ rotMatTVec n A t u.val i ∧ rotMatTVec n A t u.val i ≤ 1 - t := by
  have hm := matVec_simplex_bounds n A hA0 hA1 u i
  have hmt := matTVec_simplex_bounds n A hA0 hA1 u i
  unfold rotMatTVec
  have h1 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) hmt.1
  have h2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 1 - matTVec n A u.val i by grind)
  have h3 := Rat.mul_nonneg ht0 hm.1
  have h4 := Rat.mul_nonneg ht0 (show 0 ≤ 1 - matVec n A u.val i by grind)
  grind

/-- Exact `l1`-to-`l2` curvature bound for `R_t`:
for `A ∈ [0,1]^{n×n}`, `t ∈ [0,1]`, and `d = p₂ - p₁` (`∑ d_i = 0`),
`‖R_t d‖_2^2 ≤ (n / 4) ‖d‖_1^2`. -/
theorem rotMatVec_diff_l2_sq_le (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (t : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (d : Fin n → Rat) (hd : fsum n d = 0) :
    l2Sq n (rotMatVec n A t d) ≤ ((n : Rat) / 4) * (l1Norm n d * l1Norm n d) := by
  have hcoord : ∀ i, (rotMatVec n A t d i).abs ≤ (1 / 2 : Rat) * l1Norm n d := by
    intro i
    have hrow : rotMatVec n A t d i = dot n (fun j => (1 - t) * A i j - t * A j i) d := by
      unfold rotMatVec matVec matTVec dot
      rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub]
      apply fsum_congr; intro j; grind
    rw [hrow]
    have hbounds : ∀ j, -t ≤ (1 - t) * A i j - t * A j i ∧ (1 - t) * A i j - t * A j i ≤ 1 - t := by
      intro j
      have h1 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (hA0 i j)
      have h2 := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 1 - A i j by have := hA1 i j; grind)
      have h3 := Rat.mul_nonneg ht0 (hA0 j i)
      have h4 := Rat.mul_nonneg ht0 (show 0 ≤ 1 - A j i by have := hA1 j i; grind)
      grind
    have h := dot_zero_sum_abs_le_half_width n (fun j => (1 - t) * A i j - t * A j i) d (-t) (1 - t) hd hbounds
    have hhw : ((1 - t) - (-t)) / 2 = (1 / 2 : Rat) := by grind
    rw [hhw] at h
    exact h
  unfold l2Sq dot
  have hsq : ∀ i, rotMatVec n A t d i * rotMatVec n A t d i ≤
                  (1 / 4 : Rat) * (l1Norm n d * l1Norm n d) := by
    intro i
    have ha := hcoord i
    have ha0 := rat_abs_nonneg (rotMatVec n A t d i)
    have hln := l1Norm_nonneg n d
    have hsq_eq : rotMatVec n A t d i * rotMatVec n A t d i =
                  (rotMatVec n A t d i).abs * (rotMatVec n A t d i).abs := by
      unfold Rat.abs; split <;> grind
    rw [hsq_eq]
    have hmul1 := Rat.mul_nonneg ha0 (show 0 ≤ (1 / 2 : Rat) * l1Norm n d - (rotMatVec n A t d i).abs by grind)
    have hmul2 := Rat.mul_nonneg (show 0 ≤ (1 / 2 : Rat) * l1Norm n d by grind)
                    (show 0 ≤ (1 / 2 : Rat) * l1Norm n d - (rotMatVec n A t d i).abs by grind)
    grind
  calc fsum n (fun i => rotMatVec n A t d i * rotMatVec n A t d i)
    _ ≤ fsum n (fun _ => (1 / 4 : Rat) * (l1Norm n d * l1Norm n d)) := by
        apply fsum_le; exact hsq
    _ = (n : Rat) * ((1 / 4 : Rat) * (l1Norm n d * l1Norm n d)) := fsum_const n _
    _ = ((n : Rat) / 4) * (l1Norm n d * l1Norm n d) := by grind

/-- Dimension-free `l1` curvature of the concave quadratic part `-(1/2) p^T S p`:
for `A ∈ [0,1]^{n×n}` and `∑ d_i = 0`, `-(1/2) d^T S d ≤ (1/4) ‖d‖_1^2`. -/
theorem symPart_quad_diff_le (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (d : Fin n → Rat) (hd : fsum n d = 0) :
    -(1 / 2 : Rat) * bilin n (symPart n A) d d ≤ (1 / 4 : Rat) * (l1Norm n d * l1Norm n d) := by
  let S := symPart n A
  have hS0 : ∀ i j, 0 ≤ S i j := fun i j => by unfold S symPart; have := hA0 i j; have := hA0 j i; grind
  have hS1 : ∀ i j, S i j ≤ 1 := fun i j => by unfold S symPart; have := hA1 i j; have := hA1 j i; grind
  let dp : Fin n → Rat := fun i => if 0 ≤ d i then d i else 0
  let dm : Fin n → Rat := fun i => if 0 ≤ d i then 0 else -d i
  have hdp_nn : ∀ i, 0 ≤ dp i := fun i => by unfold dp; split <;> grind
  have hdm_nn : ∀ i, 0 ≤ dm i := fun i => by unfold dm; split <;> grind
  have hsplit : ∀ i, d i = dp i - dm i := fun i => by unfold dp dm; split <;> grind
  have habs : ∀ i, (d i).abs = dp i + dm i := fun i => by unfold Rat.abs dp dm; split <;> grind
  have hsum_eq : fsum n dp = fsum n dm := by
    have h1 : fsum n d = fsum n dp - fsum n dm := by
      rw [← fsum_sub]; apply fsum_congr; exact hsplit
    grind
  have hsum_l1 : l1Norm n d = fsum n dp + fsum n dm := by
    unfold l1Norm; rw [← fsum_add]; apply fsum_congr; exact habs
  have hdp_sum : fsum n dp = l1Norm n d / 2 := by grind
  have hdm_sum : fsum n dm = l1Norm n d / 2 := by grind
  have hbilin_nn : ∀ x y : Fin n → Rat, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      0 ≤ bilin n S x y ∧ bilin n S x y ≤ fsum n x * fsum n y := by
    intro x y hx hy
    unfold bilin dot matVec
    constructor
    · apply fsum_nonneg; intro i
      apply Rat.mul_nonneg (hx i)
      apply fsum_nonneg; intro j
      exact Rat.mul_nonneg (hS0 i j) (hy j)
    · calc fsum n (fun i => x i * fsum n (fun j => S i j * y j))
        _ ≤ fsum n (fun i => x i * fsum n y) := by
            apply fsum_le; intro i
            have hinner : fsum n (fun j => S i j * y j) ≤ fsum n y := by
              apply fsum_le; intro j
              have := Rat.mul_nonneg (show 0 ≤ 1 - S i j by have := hS1 i j; grind) (hy j)
              grind
            have := Rat.mul_nonneg (hx i) (show 0 ≤ fsum n y - fsum n (fun j => S i j * y j) by grind)
            grind
        _ = fsum n x * fsum n y := fsum_mul_right n x (fsum n y)
  have hexp : bilin n S d d =
      bilin n S dp dp + bilin n S dm dm - bilin n S dp dm - bilin n S dm dp := by
    unfold bilin dot matVec
    have hmv : ∀ i, fsum n (fun j => S i j * d j) =
                    fsum n (fun j => S i j * dp j) - fsum n (fun j => S i j * dm j) := by
      intro i; rw [← fsum_sub]; apply fsum_congr; intro j; rw [hsplit j]; grind
    calc fsum n (fun i => d i * fsum n (fun j => S i j * d j))
      _ = fsum n (fun i => (dp i - dm i) *
            (fsum n (fun j => S i j * dp j) - fsum n (fun j => S i j * dm j))) := by
          apply fsum_congr; intro i; rw [hsplit i, hmv i]
      _ = fsum n (fun i =>
            (dp i * fsum n (fun j => S i j * dp j) + dm i * fsum n (fun j => S i j * dm j)) -
            (dp i * fsum n (fun j => S i j * dm j) + dm i * fsum n (fun j => S i j * dp j))) := by
          apply fsum_congr; intro i; grind
      _ = (fsum n (fun i => dp i * fsum n (fun j => S i j * dp j)) +
           fsum n (fun i => dm i * fsum n (fun j => S i j * dm j))) -
          (fsum n (fun i => dp i * fsum n (fun j => S i j * dm j)) +
           fsum n (fun i => dm i * fsum n (fun j => S i j * dp j))) := by
          rw [fsum_sub, fsum_add, fsum_add]
      _ = _ := by grind
  have hpp := (hbilin_nn dp dp hdp_nn hdp_nn).1
  have hmm := (hbilin_nn dm dm hdm_nn hdm_nn).1
  have hpm := (hbilin_nn dp dm hdp_nn hdm_nn).2
  have hmp := (hbilin_nn dm dp hdm_nn hdp_nn).2
  rw [hdp_sum, hdm_sum] at hpm hmp
  grind

/-! #### Constructive Simplex Grid Rounding (`roundSimplex`) -/

/-- Integer finite sum `∑_{i : Fin n} f i`. -/
def isum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => isum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_intCast (n : Nat) (f : Fin n → Int) :
    fsum n (fun i => (f i : Rat)) = (isum n f : Rat) := by
  induction n with
  | zero => simp [fsum, isum]
  | succ m ih =>
    simp only [fsum, isum, ih (fun i => f i.castSucc)]
    rw [Rat.intCast_add]

theorem isum_congr (n : Nat) (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    isum n f = isum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [isum, ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
               h (Fin.last m)]

theorem isum_ite_lt (n : Nat) (r : Int) (hr0 : 0 ≤ r) (hrn : r ≤ (n : Int)) :
    isum n (fun i => if (i.val : Int) < r then (1 : Int) else 0) = r := by
  induction n generalizing r with
  | zero =>
    simp only [isum]
    omega
  | succ m ih =>
    simp only [isum]
    by_cases hrm : r ≤ (m : Int)
    · have hnot : ¬((Fin.last m).val : Int) < r := by simp; omega
      simp only [hnot, ↓reduceIte]
      have hsub : isum m (fun i : Fin m => if (i.castSucc.val : Int) < r then (1 : Int) else 0) =
                  isum m (fun i : Fin m => if (i.val : Int) < r then (1 : Int) else 0) :=
        isum_congr m _ _ (fun i => rfl)
      rw [hsub, ih r hr0 hrm]
      omega
    · have hreq : r = (m : Int) + 1 := by omega
      subst hreq
      have hlast : ((Fin.last m).val : Int) < (m : Int) + 1 := by simp; omega
      simp only [hlast, ↓reduceIte]
      have hsub : isum m (fun i : Fin m => if (i.castSucc.val : Int) < (m : Int) + 1 then (1 : Int) else 0) =
                  isum m (fun i : Fin m => if (i.val : Int) < (m : Int) then (1 : Int) else 0) := by
        apply isum_congr; intro i; have hi := i.isLt; simp; omega
      rw [hsub, ih (m : Int) (by omega) (by omega)]

/-- Floor-plus-prefix-remainder rounding of `z ∈ Δ_n` onto the rational grid `(1/N) ℤ_{\ge 0}^n ∩ Δ_n`.
Requires no sorting and preserves exact simplex membership with `|z̃_i - z_i| ≤ 1/N` and
`‖z̃ - z‖_1 ≤ n / N`. -/
def roundSimplex (n N : Nat) (hN : 0 < N) (z : Simplex n) : Simplex n :=
  let a : Fin n → Int := fun i => ((N : Rat) * z.val i).floor
  let r : Int := (N : Int) - isum n a
  { val := fun i => ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat) / (N : Rat)
    nonneg := by
      intro i
      have hNpos : (0 : Rat) < (N : Rat) := by
        have h0 : (0 : Nat) < N := hN
        have := Rat.natCast_lt_natCast.mpr h0
        simpa using this
      have ha0 : (0 : Int) ≤ a i := by
        have hprod : (0 : Rat) ≤ (N : Rat) * z.val i := Rat.mul_nonneg (by grind) (z.nonneg i)
        have hlt := Rat.lt_floor_add_one ((N : Rat) * z.val i)
        have h0lt : ((0 : Int) : Rat) < ((a i + 1 : Int) : Rat) := by
          have : (0 : Rat) < ((a i + 1 : Int) : Rat) := by grind
          simpa using this
        have h0i : (0 : Int) < a i + 1 := Rat.intCast_lt_intCast.mp h0lt
        omega
      have hnum_int : (0 : Int) ≤ a i + if (i.val : Int) < r then 1 else 0 := by
        split <;> omega
      have hnum : (0 : Rat) ≤ ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat) := by
        have := Rat.intCast_le_intCast.mpr hnum_int
        simpa using this
      exact rat_div_nonneg hnum hNpos
    sum_eq_one := by
      have hNpos : (0 : Rat) < (N : Rat) := by
        have := Rat.natCast_lt_natCast.mpr hN; simpa using this
      have hNne : (N : Rat) ≠ 0 := by grind
      have hsum_le : isum n a ≤ (N : Int) := by
        have hrat : (isum n a : Rat) ≤ (N : Rat) := by
          rw [← fsum_intCast]
          calc fsum n (fun i => (a i : Rat))
            _ ≤ fsum n (fun i => (N : Rat) * z.val i) := by
                apply fsum_le; intro i; exact Rat.floor_le _
            _ = (N : Rat) * fsum n z.val := fsum_mul_left n (N : Rat) z.val
            _ = (N : Rat) := by rw [z.sum_eq_one]; grind
        have hrat' : (isum n a : Rat) ≤ ((N : Int) : Rat) := by
          rw [Rat.intCast_natCast]; exact hrat
        exact Rat.intCast_le_intCast.mp hrat'
      have hsum_ge : (N : Int) ≤ isum n a + (n : Int) := by
        have hrat : (N : Rat) ≤ (isum n a : Rat) + (n : Rat) := by
          have h1 : (N : Rat) = fsum n (fun i => (N : Rat) * z.val i) := by
            rw [fsum_mul_left, z.sum_eq_one]; grind
          rw [h1, ← fsum_intCast]
          calc fsum n (fun i => (N : Rat) * z.val i)
            _ ≤ fsum n (fun i => (a i : Rat) + 1) := by
                apply fsum_le; intro i
                have hlt := Rat.lt_floor_add_one ((N : Rat) * z.val i)
                rw [Rat.intCast_add] at hlt
                grind
            _ = fsum n (fun i => (a i : Rat)) + fsum n (fun _ => (1 : Rat)) :=
                fsum_add n (fun i => (a i : Rat)) (fun _ => (1 : Rat))
            _ = fsum n (fun i => (a i : Rat)) + (n : Rat) := by
                rw [fsum_const]; grind
        have hrat' : ((N : Int) : Rat) ≤ ((isum n a + (n : Int) : Int) : Rat) := by
          rw [Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_natCast]; exact hrat
        exact Rat.intCast_le_intCast.mp hrat'
      have hr0 : 0 ≤ r := by unfold r; omega
      have hrn : r ≤ (n : Int) := by unfold r; omega
      have hite : isum n (fun i => if (i.val : Int) < r then (1 : Int) else 0) = r :=
        isum_ite_lt n r hr0 hrn
      have hpull :
          fsum n (fun i => ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat) / (N : Rat)) =
          (fsum n (fun i => (a i : Rat)) +
           fsum n (fun i => ((if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat))) / (N : Rat) := by
        have hdiv :
            fsum n (fun i => ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat) / (N : Rat)) =
            (1 / (N : Rat)) * fsum n (fun i => ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat)) := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
        rw [hdiv]
        have hadd :
            fsum n (fun i => ((a i + if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat)) =
            fsum n (fun i => (a i : Rat)) +
            fsum n (fun i => ((if (i.val : Int) < r then (1 : Int) else 0 : Int) : Rat)) := by
          rw [← fsum_add]; apply fsum_congr; intro i; rw [Rat.intCast_add]
        rw [hadd]; grind
      rw [hpull, fsum_intCast, fsum_intCast, hite]
      have htot : (isum n a : Rat) + (r : Rat) = (N : Rat) := by
        have : isum n a + r = (N : Int) := by unfold r; omega
        have hcast := congrArg (fun k : Int => (k : Rat)) this
        rw [Rat.intCast_add, Rat.intCast_natCast] at hcast
        exact hcast
      rw [htot]
      grind }

/-- Coordinate-wise rounding error `|(roundSimplex_N z)_i - z_i| ≤ 1 / N`. -/
theorem roundSimplex_coord_err (n N : Nat) (hN : 0 < N) (z : Simplex n) (i : Fin n) :
    ((roundSimplex n N hN z).val i - z.val i).abs ≤ (1 : Rat) / (N : Rat) := by
  have hNpos : (0 : Rat) < (N : Rat) := by
    have := Rat.natCast_lt_natCast.mpr hN; simpa using this
  let a : Int := ((N : Rat) * z.val i).floor
  have hlo : (a : Rat) ≤ (N : Rat) * z.val i := Rat.floor_le _
  have hhi : (N : Rat) * z.val i < (a : Rat) + 1 := by
    have := Rat.lt_floor_add_one ((N : Rat) * z.val i)
    rw [Rat.intCast_add] at this
    simpa using this
  unfold roundSimplex
  dsimp only
  apply rat_abs_le_of_bounds
  · split
    · rename_i hlt
      rw [Rat.intCast_add]
      have hnum : -(1 : Rat) ≤ ((a : Rat) + 1) - (N : Rat) * z.val i := by grind
      have hdiv := rat_div_le_div_of_le hnum hNpos
      have hrew : (((a : Rat) + 1) - (N : Rat) * z.val i) / (N : Rat) =
                  ((a : Rat) + (1 : Int)) / (N : Rat) - z.val i := by grind
      grind
    · rename_i hlt
      rw [Rat.intCast_add]
      have hnum : -(1 : Rat) ≤ (a : Rat) - (N : Rat) * z.val i := by grind
      have hdiv := rat_div_le_div_of_le hnum hNpos
      have hrew : ((a : Rat) - (N : Rat) * z.val i) / (N : Rat) =
                  ((a : Rat) + (0 : Int)) / (N : Rat) - z.val i := by grind
      grind
  · split
    · rename_i hlt
      rw [Rat.intCast_add]
      have hnum : ((a : Rat) + 1) - (N : Rat) * z.val i ≤ 1 := by grind
      have hdiv := rat_div_le_div_of_le hnum hNpos
      have hrew : (((a : Rat) + 1) - (N : Rat) * z.val i) / (N : Rat) =
                  ((a : Rat) + (1 : Int)) / (N : Rat) - z.val i := by grind
      grind
    · rename_i hlt
      rw [Rat.intCast_add]
      have hnum : (a : Rat) - (N : Rat) * z.val i ≤ 1 := by grind
      have hdiv := rat_div_le_div_of_le hnum hNpos
      have hrew : ((a : Rat) - (N : Rat) * z.val i) / (N : Rat) =
                  ((a : Rat) + (0 : Int)) / (N : Rat) - z.val i := by grind
      grind

/-- Exact `l1` simplex rounding bound: `‖roundSimplex_N(z) - z‖_1 ≤ n / N`. -/
theorem roundSimplex_l1_le (n N : Nat) (hN : 0 < N) (z : Simplex n) :
    l1Norm n (fun i => (roundSimplex n N hN z).val i - z.val i) ≤ (n : Rat) / (N : Rat) := by
  unfold l1Norm
  calc fsum n (fun i => ((roundSimplex n N hN z).val i - z.val i).abs)
    _ ≤ fsum n (fun _ => (1 : Rat) / (N : Rat)) := by
        apply fsum_le; intro i; exact roundSimplex_coord_err n N hN z i
    _ = (n : Rat) * ((1 : Rat) / (N : Rat)) := fsum_const n _
    _ = (n : Rat) / (N : Rat) := by grind

/-! ### Section 2: `l2`-Smoothed Support Function & Zero-Calculus Smoothness -/

/-- Smoothed support objective `ψ_η(v, u) := ⟨u, v⟩ - (1 / (2η)) ‖u‖_2^2`. -/
def smoothedObj (n : Nat) (eta : Rat) (v u : Fin n → Rat) : Rat :=
  dot n u v - l2Sq n u / (2 * eta)

/-- First-order KKT optimality of `u ∈ Δ_n` for `max_{w ∈ Δ_n} ψ_η(v, w)`:
`∀ w ∈ Δ_n, ⟨v - (1/η) u, w - u⟩ ≤ 0`. -/
def IsSmoothedOpt (n : Nat) (eta : Rat) (v : Fin n → Rat) (u : Simplex n) : Prop :=
  ∀ w : Simplex n, dot n (fun i => v i - u.val i / eta) (fun i => w.val i - u.val i) ≤ 0

/-- Exact algebraic identity:
`ψ_η(v, w) - ψ_η(v, u) = ⟨v - (1/η) u, w - u⟩ - (1/(2η)) ‖w - u‖_2^2`. -/
theorem smoothedObj_diff_identity (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v u w : Fin n → Rat) :
    smoothedObj n eta v w - smoothedObj n eta v u =
      dot n (fun i => v i - u i / eta) (fun i => w i - u i) -
      l2Sq n (fun i => w i - u i) / (2 * eta) := by
  unfold smoothedObj l2Sq dot
  have h1 : fsum n (fun i => w i * v i) - fsum n (fun i => w i * w i) / (2 * eta) -
            (fsum n (fun i => u i * v i) - fsum n (fun i => u i * u i) / (2 * eta)) =
            fsum n (fun i => w i * v i - u i * v i) -
            fsum n (fun i => w i * w i - u i * u i) / (2 * eta) := by
    rw [fsum_sub, fsum_sub]; grind
  rw [h1]
  have hdiv : fsum n (fun i => w i * w i - u i * u i) / (2 * eta) =
              fsum n (fun i => (w i * w i - u i * u i) / (2 * eta)) := by
    have hmul : fsum n (fun i => (w i * w i - u i * u i) / (2 * eta)) =
                (1 / (2 * eta)) * fsum n (fun i => w i * w i - u i * u i) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [hmul]; grind
  have hdiv2 : fsum n (fun i => (w i - u i) * (w i - u i)) / (2 * eta) =
               fsum n (fun i => ((w i - u i) * (w i - u i)) / (2 * eta)) := by
    have hmul : fsum n (fun i => ((w i - u i) * (w i - u i)) / (2 * eta)) =
                (1 / (2 * eta)) * fsum n (fun i => (w i - u i) * (w i - u i)) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [hmul]; grind
  rw [hdiv, hdiv2, ← fsum_sub, ← fsum_sub]
  apply fsum_congr; intro i
  have hne : eta ≠ 0 := by grind
  grind

/-- Strong concavity at any KKT optimizer `u`:
`ψ_η(v, w) + (1 / (2η)) ‖w - u‖_2^2 ≤ ψ_η(v, u)`. -/
theorem smoothed_strong_concavity (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u : Simplex n) (hopt : IsSmoothedOpt n eta v u) (w : Simplex n) :
    smoothedObj n eta v w.val + l2Sq n (fun i => w.val i - u.val i) / (2 * eta) ≤
      smoothedObj n eta v u.val := by
  have hid := smoothedObj_diff_identity n eta heta v u.val w.val
  have hkkt := hopt w
  grind

/-- Smoothing lower bound vs hard maximum: for every `w ∈ Δ_n`,
`⟨w, v⟩ - 1 / (2η) ≤ ψ_η(v, u)`. -/
theorem smoothed_support_ge_hard_sub (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u : Simplex n) (hopt : IsSmoothedOpt n eta v u) (w : Simplex n) :
    dot n w.val v - 1 / (2 * eta) ≤ smoothedObj n eta v u.val := by
  have hsc := smoothed_strong_concavity n eta heta v u hopt w
  have hdiff_nn : 0 ≤ l2Sq n (fun i => w.val i - u.val i) / (2 * eta) :=
    rat_div_nonneg (l2Sq_nonneg n _) (by grind)
  have hwl2 : l2Sq n w.val ≤ 1 := simplex_l2_sq_le_one n w
  have hdiv : l2Sq n w.val / (2 * eta) ≤ 1 / (2 * eta) :=
    rat_div_le_div_of_le hwl2 (by grind)
  unfold smoothedObj at hsc ⊢
  grind

/-- Upper bound: if `v_i ≤ B` for all `i`, then `ψ_η(v, u) ≤ B`. -/
theorem smoothed_support_le_upper (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u : Simplex n) (B : Rat) (hv : ∀ i, v i ≤ B) :
    smoothedObj n eta v u.val ≤ B := by
  have hdot : dot n u.val v ≤ B := by
    unfold dot
    calc fsum n (fun i => u.val i * v i)
      _ ≤ fsum n (fun i => u.val i * B) := by
          apply fsum_le; intro i
          have := Rat.mul_nonneg (u.nonneg i) (show 0 ≤ B - v i by have := hv i; grind)
          grind
      _ = fsum n u.val * B := fsum_mul_right n u.val B
      _ = B := by rw [u.sum_eq_one]; grind
  have hl2 : 0 ≤ l2Sq n u.val / (2 * eta) := rat_div_nonneg (l2Sq_nonneg n u.val) (by grind)
  unfold smoothedObj
  grind

/-- Lower bound: if `lo ≤ v_i` for all `i`, then `lo - 1 / (2η) ≤ ψ_η(v, u)`. -/
theorem smoothed_support_ge_lower (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u : Simplex n) (hopt : IsSmoothedOpt n eta v u) (lo : Rat)
    (hv : ∀ i, lo ≤ v i) :
    lo - 1 / (2 * eta) ≤ smoothedObj n eta v u.val := by
  have hge := smoothed_support_ge_hard_sub n eta heta v u hopt u
  have hdot : lo ≤ dot n u.val v := by
    unfold dot
    calc lo = fsum n u.val * lo := by rw [u.sum_eq_one]; grind
      _ = fsum n (fun i => u.val i * lo) := (fsum_mul_right n u.val lo).symm
      _ ≤ fsum n (fun i => u.val i * v i) := by
          apply fsum_le; intro i
          have := Rat.mul_nonneg (u.nonneg i) (show 0 ≤ v i - lo by have := hv i; grind)
          grind
  grind

/-- Zero-calculus exact quadratic upper bound (Danskin + `η`-smoothness in 4 lines):
for any `v₁, v₂` and their smoothed optimizers `u₁, u₂ ∈ Δ_n`,
`ψ_η(v₂, u₂) - ψ_η(v₁, u₁) - ⟨u₁, v₂ - v₁⟩ ≤ (η / 2) ‖v₂ - v₁‖_2^2`. -/
theorem smoothed_support_quadratic_upper (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v1 v2 : Fin n → Rat) (u1 u2 : Simplex n) (hopt1 : IsSmoothedOpt n eta v1 u1) :
    smoothedObj n eta v2 u2.val - smoothedObj n eta v1 u1.val -
      dot n u1.val (fun i => v2 i - v1 i) ≤
      (eta / 2) * l2Sq n (fun i => v2 i - v1 i) := by
  have hsc := smoothed_strong_concavity n eta heta v1 u1 hopt1 u2
  have hsplit :
      smoothedObj n eta v2 u2.val - smoothedObj n eta v1 u1.val -
        dot n u1.val (fun i => v2 i - v1 i) =
      (smoothedObj n eta v1 u2.val - smoothedObj n eta v1 u1.val) +
        dot n (fun i => u2.val i - u1.val i) (fun i => v2 i - v1 i) := by
    unfold smoothedObj dot
    have hcomb :
        fsum n (fun i => u2.val i * v2 i) - fsum n (fun i => u1.val i * (v2 i - v1 i)) =
        fsum n (fun i => u2.val i * v1 i) +
          fsum n (fun i => (u2.val i - u1.val i) * (v2 i - v1 i)) := by
      rw [← fsum_sub, ← fsum_add]
      apply fsum_congr; intro i; grind
    grind
  rw [hsplit]
  have hcsq :
      dot n (fun i => u2.val i - u1.val i) (fun i => v2 i - v1 i) -
        l2Sq n (fun i => u2.val i - u1.val i) / (2 * eta) ≤
      (eta / 2) * l2Sq n (fun i => v2 i - v1 i) := by
    have hnn : 0 ≤ fsum n (fun i =>
        ((u2.val i - u1.val i) - eta * (v2 i - v1 i)) *
        ((u2.val i - u1.val i) - eta * (v2 i - v1 i)) / (2 * eta)) := by
      apply fsum_nonneg; intro i
      exact rat_div_nonneg (sq_nonneg _) (by grind)
    have hid :
        (eta / 2) * l2Sq n (fun i => v2 i - v1 i) -
        (dot n (fun i => u2.val i - u1.val i) (fun i => v2 i - v1 i) -
          l2Sq n (fun i => u2.val i - u1.val i) / (2 * eta)) =
        fsum n (fun i =>
          ((u2.val i - u1.val i) - eta * (v2 i - v1 i)) *
          ((u2.val i - u1.val i) - eta * (v2 i - v1 i)) / (2 * eta)) := by
      unfold l2Sq dot
      have hdiv : fsum n (fun i => (u2.val i - u1.val i) * (u2.val i - u1.val i)) / (2 * eta) =
                  fsum n (fun i => ((u2.val i - u1.val i) * (u2.val i - u1.val i)) / (2 * eta)) := by
        have hmul : fsum n (fun i => ((u2.val i - u1.val i) * (u2.val i - u1.val i)) / (2 * eta)) =
                    (1 / (2 * eta)) * fsum n (fun i => (u2.val i - u1.val i) * (u2.val i - u1.val i)) := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
        rw [hmul]; grind
      rw [hdiv, ← fsum_mul_left]
      have hcomb :
          fsum n (fun i => (eta / 2) * ((v2 i - v1 i) * (v2 i - v1 i))) -
          (fsum n (fun i => (u2.val i - u1.val i) * (v2 i - v1 i)) -
           fsum n (fun i => ((u2.val i - u1.val i) * (u2.val i - u1.val i)) / (2 * eta))) =
          fsum n (fun i =>
            (eta / 2) * ((v2 i - v1 i) * (v2 i - v1 i)) -
            (u2.val i - u1.val i) * (v2 i - v1 i) +
            ((u2.val i - u1.val i) * (u2.val i - u1.val i)) / (2 * eta)) := by
        rw [fsum_add, fsum_sub]; grind
      rw [hcomb]
      apply fsum_congr; intro i
      have hne : eta ≠ 0 := by grind
      grind
    grind
  grind

/-- Exact `l1`-smoothness of `p ↦ M_t^{(η)}(p)` for every `t ∈ [0, 1]`:
`M_t^{(η)}(p₂) - M_t^{(η)}(p₁) - ⟨R_t^T u₁, p₂ - p₁⟩ ≤ (η n / 8) ‖p₂ - p₁‖_1^2`. -/
theorem smoothed_rot_l1_smooth (n : Nat) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta t : Rat) (heta : 0 < eta) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p1 p2 : Simplex n) (u1 u2 : Simplex n)
    (hopt1 : IsSmoothedOpt n eta (rotMatVec n A t p1.val) u1) :
    smoothedObj n eta (rotMatVec n A t p2.val) u2.val -
    smoothedObj n eta (rotMatVec n A t p1.val) u1.val -
    dot n (rotMatTVec n A t u1.val) (fun i => p2.val i - p1.val i) ≤
      (eta * (n : Rat) / 8) *
        (l1Norm n (fun i => p2.val i - p1.val i) * l1Norm n (fun i => p2.val i - p1.val i)) := by
  let d : Fin n → Rat := fun i => p2.val i - p1.val i
  have hlin : ∀ i, rotMatVec n A t p2.val i - rotMatVec n A t p1.val i = rotMatVec n A t d i := by
    intro i
    unfold rotMatVec matVec matTVec d
    have h1 : fsum n (fun j => A i j * p2.val j) - fsum n (fun j => A i j * p1.val j) =
              fsum n (fun j => A i j * (p2.val j - p1.val j)) := by
      rw [← fsum_sub]; apply fsum_congr; intro j; grind
    have h2 : fsum n (fun j => A j i * p2.val j) - fsum n (fun j => A j i * p1.val j) =
              fsum n (fun j => A j i * (p2.val j - p1.val j)) := by
      rw [← fsum_sub]; apply fsum_congr; intro j; grind
    grind
  have hquad := smoothed_support_quadratic_upper n eta heta
    (rotMatVec n A t p1.val) (rotMatVec n A t p2.val) u1 u2 hopt1
  have hdot_eq : dot n u1.val (fun i => rotMatVec n A t p2.val i - rotMatVec n A t p1.val i) =
                 dot n (rotMatTVec n A t u1.val) d := by
    rw [dot_rotMatTVec]
    unfold dot; apply fsum_congr; intro i; dsimp only; rw [hlin i]
  have hl2_eq : l2Sq n (fun i => rotMatVec n A t p2.val i - rotMatVec n A t p1.val i) =
                l2Sq n (rotMatVec n A t d) := by
    unfold l2Sq dot; apply fsum_congr; intro i; dsimp only; rw [hlin i]
  rw [hdot_eq, hl2_eq] at hquad
  have hl2_le := rotMatVec_diff_l2_sq_le n A hA0 hA1 t ht0 ht1 d (simplex_diff_sum_zero n p1 p2)
  have hmul := Rat.mul_nonneg (show 0 ≤ eta / 2 by grind)
    (show 0 ≤ ((n : Rat) / 4) * (l1Norm n d * l1Norm n d) - l2Sq n (rotMatVec n A t d) by grind)
  grind

/-! ### Section 3: Exact Piecewise-Polynomial Calculus via Simpson's Cubic Rule -/

/-- Exact rational integral `∫_0^h (c0 + c1 ξ + c2 ξ^2 + c3 ξ^3) dξ`. -/
def polyInt3 (h c0 c1 c2 c3 : Rat) : Rat :=
  c0 * h + c1 * (h * h) / 2 + c2 * (h * h * h) / 3 + c3 * (h * h * h * h) / 4

/-- Exact Simpson's rule for any cubic polynomial `F(ξ) = c0 + c1 ξ + c2 ξ^2 + c3 ξ^3`:
`polyInt3 h c0 c1 c2 c3 = (h / 6) * (F(0) + 4 F(h/2) + F(h))`. -/
theorem simpson_polyInt3 (h c0 c1 c2 c3 : Rat) :
    let F : Rat → Rat := fun xi => c0 + c1 * xi + c2 * (xi * xi) + c3 * (xi * xi * xi)
    polyInt3 h c0 c1 c2 c3 = (h / 6) * (F 0 + 4 * F (h / 2) + F h) := by
  unfold polyInt3
  grind

/-- Exact polynomial integration by parts on `[0, h]` for any quadratic survival profile
`P(ξ) = P0 + P1 ξ + P2 ξ^2` (with density `w(ξ) = -P'(ξ) = -P1 - 2 P2 ξ`) and any
quadratic function `M(ξ) = m0 + m1 ξ + m2 ξ^2` (with derivative `M'(ξ) = m1 + 2 m2 ξ`):
`∫_0^h w(ξ) M(ξ) dξ - ∫_0^h P(ξ) M'(ξ) dξ = P(0) M(0) - P(h) M(h)`. -/
theorem quad_poly_ibp (h P0 P1 P2 m0 m1 m2 : Rat) :
    let P_at : Rat → Rat := fun xi => P0 + P1 * xi + P2 * (xi * xi)
    let M_at : Rat → Rat := fun xi => m0 + m1 * xi + m2 * (xi * xi)
    let w_at : Rat → Rat := fun xi => -P1 - 2 * P2 * xi
    let dM_at : Rat → Rat := fun xi => m1 + 2 * m2 * xi
    (h / 6) * (w_at 0 * M_at 0 + 4 * (w_at (h / 2) * M_at (h / 2)) + w_at h * M_at h) -
    (h / 6) * (P_at 0 * dM_at 0 + 4 * (P_at (h / 2) * dM_at (h / 2)) + P_at h * dM_at h) =
      P_at 0 * M_at 0 - P_at h * M_at h := by
  grind

/-- Exact rotated payoff shift: `(R_{a + ξ} p)_i = (R_a p)_i - 2 ξ (S p)_i`. -/
theorem rotMatVec_shift (n : Nat) (A : Fin n → Fin n → Rat) (a xi : Rat)
    (p : Fin n → Rat) (i : Fin n) :
    rotMatVec n A (a + xi) p i = rotMatVec n A a p i - 2 * xi * matVec n (symPart n A) p i := by
  unfold rotMatVec matVec matTVec symPart
  have hS : fsum n (fun j => (A i j + A j i) / 2 * p j) =
            (fsum n (fun j => A i j * p j) + fsum n (fun j => A j i * p j)) / 2 := by
    rw [← fsum_add]
    have hmul : fsum n (fun j => (A i j + A j i) / 2 * p j) =
                (1 / 2 : Rat) * fsum n (fun j => A i j * p j + A j i * p j) := by
      rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
    rw [hmul]; grind
  rw [hS]; grind

/-- Exact active-set quadratic formula for `M_{a + ξ}^{(η)}(p)` along an affine trajectory
`u(ξ) = u0 + ξ u1`: if `∑ u1_i = 0` and on the moving support (`u1_i ≠ 0`) the active-set KKT
stationarity equations `u0_i / η - (R_a p)_i = τ₀` and `u1_i / η + 2 (Sp)_i = τ₁` hold, then
`ψ_η(R_{a + ξ} p, u0 + ξ u1) = ψ_η(R_a p, u0) - 2 ⟨Sp, u0⟩ ξ - ⟨Sp, u1⟩ ξ^2` identically. -/
theorem active_set_quadratic_M (n : Nat) (A : Fin n → Fin n → Rat) (eta a xi tau0 tau1 : Rat)
    (heta : 0 < eta) (p u0 u1 : Fin n → Rat)
    (hu1_sum : fsum n u1 = 0)
    (hkkt0 : ∀ i, u1 i ≠ 0 → u0 i / eta - rotMatVec n A a p i = tau0)
    (hkkt1 : ∀ i, u1 i ≠ 0 → u1 i / eta + 2 * matVec n (symPart n A) p i = tau1) :
    smoothedObj n eta (rotMatVec n A (a + xi) p) (fun i => u0 i + xi * u1 i) =
      smoothedObj n eta (rotMatVec n A a p) u0 -
        2 * dot n (matVec n (symPart n A) p) u0 * xi -
        dot n (matVec n (symPart n A) p) u1 * (xi * xi) := by
  have hne : eta ≠ 0 := by grind
  have hzero0 : fsum n (fun i => u1 i * (u0 i / eta - rotMatVec n A a p i)) = 0 := by
    have h1 : fsum n (fun i => u1 i * (u0 i / eta - rotMatVec n A a p i)) =
              fsum n (fun i => tau0 * u1 i) := by
      apply fsum_congr; intro i
      by_cases h0 : u1 i = 0
      · rw [h0]; grind
      · rw [hkkt0 i h0]; grind
    rw [h1, fsum_mul_left, hu1_sum]; grind
  have hzero1 : fsum n (fun i => u1 i * (u1 i / eta + 2 * matVec n (symPart n A) p i)) = 0 := by
    have h1 : fsum n (fun i => u1 i * (u1 i / eta + 2 * matVec n (symPart n A) p i)) =
              fsum n (fun i => tau1 * u1 i) := by
      apply fsum_congr; intro i
      by_cases h0 : u1 i = 0
      · rw [h0]; grind
      · rw [hkkt1 i h0]; grind
    rw [h1, fsum_mul_left, hu1_sum]; grind
  have hdiff :
      smoothedObj n eta (rotMatVec n A (a + xi) p) (fun i => u0 i + xi * u1 i) -
      (smoothedObj n eta (rotMatVec n A a p) u0 -
        2 * dot n (matVec n (symPart n A) p) u0 * xi -
        dot n (matVec n (symPart n A) p) u1 * (xi * xi)) =
      -xi * fsum n (fun i => u1 i * (u0 i / eta - rotMatVec n A a p i)) -
      (xi * xi / 2) * fsum n (fun i => u1 i * (u1 i / eta + 2 * matVec n (symPart n A) p i)) := by
    unfold smoothedObj l2Sq dot
    have hdivL :
        fsum n (fun i => (u0 i + xi * u1 i) * (u0 i + xi * u1 i)) / (2 * eta) =
        fsum n (fun i => ((u0 i + xi * u1 i) * (u0 i + xi * u1 i)) / (2 * eta)) := by
      have hm : fsum n (fun i => ((u0 i + xi * u1 i) * (u0 i + xi * u1 i)) / (2 * eta)) =
                (1 / (2 * eta)) * fsum n (fun i => (u0 i + xi * u1 i) * (u0 i + xi * u1 i)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hm]; grind
    have hdivR :
        fsum n (fun i => u0 i * u0 i) / (2 * eta) =
        fsum n (fun i => (u0 i * u0 i) / (2 * eta)) := by
      have hm : fsum n (fun i => (u0 i * u0 i) / (2 * eta)) =
                (1 / (2 * eta)) * fsum n (fun i => u0 i * u0 i) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hm]; grind
    rw [hdivL, hdivR]
    have hLHS :
        fsum n (fun i => (u0 i + xi * u1 i) * rotMatVec n A (a + xi) p i) -
        fsum n (fun i => ((u0 i + xi * u1 i) * (u0 i + xi * u1 i)) / (2 * eta)) -
        (fsum n (fun i => u0 i * rotMatVec n A a p i) -
         fsum n (fun i => (u0 i * u0 i) / (2 * eta)) -
         2 * fsum n (fun i => matVec n (symPart n A) p i * u0 i) * xi -
         fsum n (fun i => matVec n (symPart n A) p i * u1 i) * (xi * xi)) =
        fsum n (fun i =>
          (u0 i + xi * u1 i) * rotMatVec n A (a + xi) p i -
          ((u0 i + xi * u1 i) * (u0 i + xi * u1 i)) / (2 * eta) -
          u0 i * rotMatVec n A a p i +
          (u0 i * u0 i) / (2 * eta) +
          (2 * xi) * (matVec n (symPart n A) p i * u0 i) +
          (xi * xi) * (matVec n (symPart n A) p i * u1 i)) := by
      rw [fsum_add, fsum_add, fsum_add, fsum_sub, fsum_sub,
          fsum_mul_left, fsum_mul_left]
      grind
    have hRHS :
        -xi * fsum n (fun i => u1 i * (u0 i / eta - rotMatVec n A a p i)) -
        (xi * xi / 2) * fsum n (fun i => u1 i * (u1 i / eta + 2 * matVec n (symPart n A) p i)) =
        fsum n (fun i =>
          (-xi) * (u1 i * (u0 i / eta - rotMatVec n A a p i)) -
          (xi * xi / 2) * (u1 i * (u1 i / eta + 2 * matVec n (symPart n A) p i))) := by
      rw [fsum_sub, fsum_mul_left, fsum_mul_left]
    rw [hLHS, hRHS]
    apply fsum_congr; intro i
    rw [rotMatVec_shift n A a xi p i]
    grind
  rw [hzero0, hzero1] at hdiff
  grind

/-- Exact Simpson quadrature `∫_0^h F(ξ) dξ = (h/6)(F(0) + 4 F(h/2) + F(h))` — exact for all
polynomials of degree `≤ 3`. -/
def simpson (h : Rat) (F : Rat → Rat) : Rat :=
  (h / 6) * (F 0 + 4 * F (h / 2) + F h)

theorem simpson_nonneg (h : Rat) (hh : 0 ≤ h) (F : Rat → Rat)
    (h0 : 0 ≤ F 0) (hm : 0 ≤ F (h / 2)) (h1 : 0 ≤ F h) :
    0 ≤ simpson h F := by
  unfold simpson
  exact Rat.mul_nonneg (by grind) (by grind)

theorem simpson_le (h : Rat) (hh : 0 ≤ h) (F G : Rat → Rat)
    (h0 : F 0 ≤ G 0) (hm : F (h / 2) ≤ G (h / 2)) (h1 : F h ≤ G h) :
    simpson h F ≤ simpson h G := by
  unfold simpson
  have := Rat.mul_nonneg (show 0 ≤ h / 6 by grind)
    (show 0 ≤ (G 0 + 4 * G (h / 2) + G h) - (F 0 + 4 * F (h / 2) + F h) by grind)
  grind

theorem simpson_add (h : Rat) (F G : Rat → Rat) :
    simpson h (fun xi => F xi + G xi) = simpson h F + simpson h G := by
  unfold simpson; grind

theorem simpson_sub (h : Rat) (F G : Rat → Rat) :
    simpson h (fun xi => F xi - G xi) = simpson h F - simpson h G := by
  unfold simpson; grind

theorem simpson_mul_left (h c : Rat) (F : Rat → Rat) :
    simpson h (fun xi => c * F xi) = c * simpson h F := by
  unfold simpson; grind

/-- A single quadratic-spline cell `[a, a + h]` with `P(ξ) = P0 + P1 ξ + P2 ξ^2` and
density `w(ξ) = -P'(ξ) = -P1 - 2 P2 ξ`. -/
structure SplineCell where
  a : Rat
  h : Rat
  P0 : Rat
  P1 : Rat
  P2 : Rat
  h_nonneg : 0 ≤ h
  a_nonneg : 0 ≤ a
  b_le_one : a + h ≤ 1
  w0_nonneg : 0 ≤ -P1
  wh_nonneg : 0 ≤ -P1 - 2 * P2 * h
  P0_nonneg : 0 ≤ P0
  Ph_nonneg : 0 ≤ P0 + P1 * h + P2 * (h * h)

def SplineCell.P (c : SplineCell) (xi : Rat) : Rat :=
  c.P0 + c.P1 * xi + c.P2 * (xi * xi)

def SplineCell.w (c : SplineCell) (xi : Rat) : Rat :=
  -c.P1 - 2 * c.P2 * xi

theorem SplineCell.w_nonneg_at (c : SplineCell) (xi : Rat) (h0 : 0 ≤ xi) (h1 : xi ≤ c.h) :
    0 ≤ c.w xi := by
  unfold SplineCell.w
  have hw0 := c.w0_nonneg
  have hwh := c.wh_nonneg
  by_cases hh : c.h = 0
  · have hxi : xi = 0 := by grind
    rw [hxi]; grind
  · have hhpos : 0 < c.h := by have := c.h_nonneg; grind
    have hmul1 := Rat.mul_nonneg (show 0 ≤ c.h - xi by grind) hw0
    have hmul2 := Rat.mul_nonneg h0 hwh
    have hcomb : c.h * (-c.P1 - 2 * c.P2 * xi) =
                 (c.h - xi) * (-c.P1) + xi * (-c.P1 - 2 * c.P2 * c.h) := by grind
    have hpos : 0 ≤ c.h * (-c.P1 - 2 * c.P2 * xi) := by grind
    have hdiv := rat_div_nonneg hpos hhpos
    have hsimp : (c.h * (-c.P1 - 2 * c.P2 * xi)) / c.h = -c.P1 - 2 * c.P2 * xi := by grind
    grind

theorem SplineCell.P_nonneg_mid (c : SplineCell) : 0 ≤ c.P (c.h / 2) := by
  -- Since w(ξ) = -P'(ξ) ≥ 0 on [0, h], P(h/2) = P(h) + ∫_{h/2}^h w(ξ) dξ ≥ P(h) ≥ 0!
  unfold SplineCell.P
  have hw0 := c.w0_nonneg
  have hwh := c.wh_nonneg
  have hPh := c.Ph_nonneg
  have hh := c.h_nonneg
  have hdiff : c.P0 + c.P1 * (c.h / 2) + c.P2 * (c.h / 2 * (c.h / 2)) -
               (c.P0 + c.P1 * c.h + c.P2 * (c.h * c.h)) =
               (c.h / 4) * ((-c.P1) + 3 * (-c.P1 - 2 * c.P2 * c.h)) / 2 := by grind
  have hnn : 0 ≤ (c.h / 4) * ((-c.P1) + 3 * (-c.P1 - 2 * c.P2 * c.h)) / 2 :=
    rat_div_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  grind

/-- Exact piecewise-quadratic survival profile `P` on `[0, 1]` with `N ≥ 1` cells,
normalized by `P(0) = 1`, `P(1) = P_M ≥ 0`, continuous across breaks, and
`∑_k ∫ 2 P_k(ξ) dξ = 1`. Note that any refinement of a spline profile into a common
sub-partition (e.g., merging breakpoints of two trajectories) is also a `SplineProfile`. -/
structure SplineProfile (N : Nat) where
  hN : 0 < N
  cells : Fin N → SplineCell
  P_end : Rat
  hP_end_nn : 0 ≤ P_end
  ha_start : (cells ⟨0, hN⟩).a = 0
  ha_finish : (cells ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).a +
              (cells ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).h = 1
  ha_cont : ∀ (k : Nat) (hk : k + 1 < N),
    (cells ⟨k, Nat.lt_of_succ_lt hk⟩).a + (cells ⟨k, Nat.lt_of_succ_lt hk⟩).h =
    (cells ⟨k + 1, hk⟩).a
  hP_start : (cells ⟨0, hN⟩).P 0 = 1
  hP_finish : (cells ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).P
                (cells ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩).h = P_end
  hP_cont : ∀ (k : Nat) (hk : k + 1 < N),
    (cells ⟨k, Nat.lt_of_succ_lt hk⟩).P (cells ⟨k, Nat.lt_of_succ_lt hk⟩).h =
    (cells ⟨k + 1, hk⟩).P 0
  hnorm : fsum N (fun k => simpson (cells k).h (fun xi => 2 * (cells k).P xi)) = 1

/-- Exact finite telescoping sum: if `G k = F (k + 1)` for all `k + 1 < N`, then
`∑_k (F k - G k) = F 0 - G (N - 1)`. -/
theorem fsum_telescope (N : Nat) (hN : 0 < N) (F G : Fin N → Rat)
    (hlink : ∀ (k : Nat) (hk : k + 1 < N),
      G ⟨k, Nat.lt_of_succ_lt hk⟩ = F ⟨k + 1, hk⟩) :
    fsum N (fun k => F k - G k) =
      F ⟨0, hN⟩ - G ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [fsum]; grind
    | succ r =>
      have hstep : fsum (r + 1 + 1) (fun k => F k - G k) =
                   fsum (r + 1) (fun k => F k.castSucc - G k.castSucc) +
                   (F (Fin.last (r + 1)) - G (Fin.last (r + 1))) := rfl
      rw [hstep]
      have hm : 0 < r + 1 := Nat.zero_lt_succ r
      let F' : Fin (r + 1) → Rat := fun k => F k.castSucc
      let G' : Fin (r + 1) → Rat := fun k => G k.castSucc
      have hlink' : ∀ (k : Nat) (hk : k + 1 < r + 1),
          G' ⟨k, Nat.lt_of_succ_lt hk⟩ = F' ⟨k + 1, hk⟩ := by
        intro k hk
        exact hlink k (Nat.lt_trans hk (Nat.lt_succ_self (r + 1)))
      have hprev := ih hm F' G' hlink'
      change fsum (r + 1) (fun k => F' k - G' k) + (F (Fin.last (r + 1)) - G (Fin.last (r + 1))) = _
      rw [hprev]
      have hlast_link : G' ⟨r, Nat.lt_succ_self r⟩ = F (Fin.last (r + 1)) := by
        simpa [G', Fin.castSucc, Fin.last] using hlink r (Nat.lt_succ_self (r + 1))
      have h0eq : F' ⟨0, hm⟩ = F ⟨0, hN⟩ := rfl
      have hGend : G (Fin.last (r + 1)) = G ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := rfl
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [hlast_link, h0eq, hGend]
      grind

/-- Total probability mass of `dν_P = w(t) dt + P_M δ_1` equals `1`:
`∑_k ∫ w_k(ξ) dξ + P_end = 1`. -/
theorem SplineProfile.mass_eq_one {N : Nat} (prof : SplineProfile N) :
    fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) + prof.P_end = 1 := by
  have hcell : ∀ k : Fin N,
      simpson (prof.cells k).h (prof.cells k).w =
      (prof.cells k).P 0 - (prof.cells k).P (prof.cells k).h := by
    intro k; unfold simpson SplineCell.w SplineCell.P; grind
  have hsum : fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) =
              fsum N (fun k => (prof.cells k).P 0 - (prof.cells k).P (prof.cells k).h) :=
    fsum_congr N _ _ hcell
  rw [hsum, fsum_telescope N prof.hN
    (fun k => (prof.cells k).P 0)
    (fun k => (prof.cells k).P (prof.cells k).h)
    prof.hP_cont, prof.hP_start, prof.hP_finish]
  grind

/-- Exact first moment of `dν_P = w(t) dt + P_M δ_1`:
`∑_k ∫ w_k(ξ) (a_k + ξ) dξ + P_end = 1 / 2`. -/
theorem SplineProfile.first_moment_eq_half {N : Nat} (prof : SplineProfile N) :
    fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi))) +
      prof.P_end = 1 / 2 := by
  have hcell : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi)) -
      simpson (prof.cells k).h (prof.cells k).P =
      (prof.cells k).P 0 * (prof.cells k).a -
      (prof.cells k).P (prof.cells k).h * ((prof.cells k).a + (prof.cells k).h) := by
    intro k
    have hibp := quad_poly_ibp (prof.cells k).h (prof.cells k).P0 (prof.cells k).P1 (prof.cells k).P2
                   (prof.cells k).a 1 0
    unfold simpson SplineCell.w SplineCell.P
    grind
  have hdiff :
      fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi))) -
      fsum N (fun k => simpson (prof.cells k).h (prof.cells k).P) =
      fsum N (fun k =>
        (prof.cells k).P 0 * (prof.cells k).a -
        (prof.cells k).P (prof.cells k).h * ((prof.cells k).a + (prof.cells k).h)) := by
    rw [← fsum_sub]; exact fsum_congr N _ _ hcell
  have htel :
      fsum N (fun k =>
        (prof.cells k).P 0 * (prof.cells k).a -
        (prof.cells k).P (prof.cells k).h * ((prof.cells k).a + (prof.cells k).h)) =
      -prof.P_end := by
    rw [fsum_telescope N prof.hN
      (fun k => (prof.cells k).P 0 * (prof.cells k).a)
      (fun k => (prof.cells k).P (prof.cells k).h * ((prof.cells k).a + (prof.cells k).h))
      (fun k hk => by rw [prof.hP_cont k hk, prof.ha_cont k hk]),
      prof.hP_start, prof.ha_start, prof.hP_finish, prof.ha_finish]
    grind
  have hP_half : fsum N (fun k => simpson (prof.cells k).h (prof.cells k).P) = 1 / 2 := by
    have h2 : fsum N (fun k => simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi)) =
              2 * fsum N (fun k => simpson (prof.cells k).h (prof.cells k).P) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro k; exact simpson_mul_left _ 2 _
    have hn := prof.hnorm
    grind
  grind

/-- Exact complementary moment `∑_k ∫ w_k(ξ) (1 - (a_k + ξ)) dξ = 1 / 2`. -/
theorem SplineProfile.one_minus_t_moment_eq_half {N : Nat} (prof : SplineProfile N) :
    fsum N (fun k => simpson (prof.cells k).h
      (fun xi => (prof.cells k).w xi * (1 - ((prof.cells k).a + xi)))) = 1 / 2 := by
  have hsplit :
      fsum N (fun k => simpson (prof.cells k).h
        (fun xi => (prof.cells k).w xi * (1 - ((prof.cells k).a + xi)))) =
      fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) -
      fsum N (fun k => simpson (prof.cells k).h
        (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi))) := by
    rw [← fsum_sub]
    apply fsum_congr; intro k
    unfold simpson; grind
  have hm := prof.mass_eq_one
  have hf := prof.first_moment_eq_half
  grind

/-- Exact piecewise-affine optimal trajectory `t ↦ u_η(t; p)` on a `SplineProfile N`.
Every cell carries an exact affine trajectory `u_k(ξ) = u0_k + ξ u1_k` with endpoint
simplex vectors `uL_k, uR_k ∈ Δ_n`, active-set KKT optimality, and continuity across
breaks. -/
structure PiecewiseAffineTraj (n N : Nat) (prof : SplineProfile N)
    (A : Fin n → Fin n → Rat) (eta : Rat) (p : Simplex n) where
  u0 : Fin N → Fin n → Rat
  u1 : Fin N → Fin n → Rat
  uL : Fin N → Simplex n
  uR : Fin N → Simplex n
  tau0 : Fin N → Rat
  tau1 : Fin N → Rat
  huL : ∀ k i, (uL k).val i = u0 k i
  huR : ∀ k i, (uR k).val i = u0 k i + (prof.cells k).h * u1 k i
  hu1_sum : ∀ k, fsum n (u1 k) = 0
  hu_cont : ∀ (k : Nat) (hk : k + 1 < N) (i : Fin n),
    (uR ⟨k, Nat.lt_of_succ_lt hk⟩).val i = (uL ⟨k + 1, hk⟩).val i
  hkkt0 : ∀ k i, u1 k i ≠ 0 →
    u0 k i / eta - rotMatVec n A (prof.cells k).a p.val i = tau0 k
  hkkt1 : ∀ k i, u1 k i ≠ 0 →
    u1 k i / eta + 2 * matVec n (symPart n A) p.val i = tau1 k
  hopt0 : ∀ k, IsSmoothedOpt n eta (rotMatVec n A (prof.cells k).a p.val) (uL k)
  hoptMid : ∀ k, IsSmoothedOpt n eta
    (rotMatVec n A ((prof.cells k).a + (prof.cells k).h / 2) p.val)
    (simplexMix n (1 / 2) (by grind) (by grind) (uL k) (uR k))
  hoptH : ∀ k, IsSmoothedOpt n eta
    (rotMatVec n A ((prof.cells k).a + (prof.cells k).h) p.val) (uR k)

namespace PiecewiseAffineTraj

variable {n N : Nat} {prof : SplineProfile N} {A : Fin n → Fin n → Rat}
         {eta : Rat} {p : Simplex n}

/-- Affine trajectory value `u_k(ξ) = u0_k + ξ u1_k`. -/
def uAt (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (xi : Rat) (i : Fin n) : Rat :=
  tr.u0 k i + xi * tr.u1 k i

/-- Midpoint simplex value `u_k(h_k/2) = (1/2) uL_k + (1/2) uR_k ∈ Δ_n`. -/
def uMid (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) : Simplex n :=
  simplexMix n (1 / 2) (by grind) (by grind) (tr.uL k) (tr.uR k)

theorem uAt_zero (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (i : Fin n) :
    tr.uAt k 0 i = (tr.uL k).val i := by
  unfold uAt; rw [tr.huL k i]; grind

theorem uAt_mid (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (i : Fin n) :
    tr.uAt k ((prof.cells k).h / 2) i = (tr.uMid k).val i := by
  unfold uAt uMid simplexMix
  dsimp only
  rw [tr.huL k i, tr.huR k i]; grind

theorem uAt_end (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (i : Fin n) :
    tr.uAt k (prof.cells k).h i = (tr.uR k).val i := by
  unfold uAt; rw [tr.huR k i]

/-- Endpoint trajectory vector `u_η(1; p) ∈ Δ_n`. -/
def uEnd (tr : PiecewiseAffineTraj n N prof A eta p) : Simplex n :=
  tr.uR ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩

/-- Initial trajectory vector `u_η(0; p) ∈ Δ_n`. -/
def uStart (tr : PiecewiseAffineTraj n N prof A eta p) : Simplex n :=
  tr.uL ⟨0, prof.hN⟩

/-- Value of `M_{a_k + ξ}^{(η)}(p) = ψ_η(R_{a_k + ξ} p, u_k(ξ))`. -/
def M_at (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (xi : Rat) : Rat :=
  smoothedObj n eta (rotMatVec n A ((prof.cells k).a + xi) p.val) (tr.uAt k xi)

/-- Value `M_0^{(η)}(p)` at `t = 0`. -/
def M0 (tr : PiecewiseAffineTraj n N prof A eta p) : Rat :=
  smoothedObj n eta (rotMatVec n A 0 p.val) tr.uStart.val

/-- Value `M_1^{(η)}(p)` at `t = 1`. -/
def M1 (tr : PiecewiseAffineTraj n N prof A eta p) : Rat :=
  smoothedObj n eta (rotMatVec n A 1 p.val) tr.uEnd.val

/-- Exact convex part `f_P^{(η)}(p) = ∑_k ∫ w_k(ξ) M_k(ξ) dξ + P_end M_1^{(η)}(p)`. -/
def fSmooth (tr : PiecewiseAffineTraj n N prof A eta p) : Rat :=
  fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi)) +
    prof.P_end * tr.M1

/-- Exact smoothed DC potential `Φ_P^{(η)}(p) = f_P^{(η)}(p) - (1/2) p^T S p`. -/
def phiSmooth (tr : PiecewiseAffineTraj n N prof A eta p) : Rat :=
  tr.fSmooth - (1 / 2 : Rat) * bilin n (symPart n A) p.val p.val

/-- Survival-weighted strategy `q_P^{(η)} = ∑_k ∫ 2 P_k(ξ) u_k(ξ) dξ ∈ Δ_n`. -/
def qSurvival (tr : PiecewiseAffineTraj n N prof A eta p) : Simplex n where
  val := fun i => fsum N (fun k =>
    simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi * tr.uAt k xi i))
  nonneg := by
    intro i
    apply fsum_nonneg; intro k
    apply simpson_nonneg (prof.cells k).h (prof.cells k).h_nonneg
    · rw [tr.uAt_zero k i]
      exact Rat.mul_nonneg (by have := (prof.cells k).P0_nonneg; unfold SplineCell.P; grind)
        ((tr.uL k).nonneg i)
    · rw [tr.uAt_mid k i]
      exact Rat.mul_nonneg (by have := (prof.cells k).P_nonneg_mid; grind)
        ((tr.uMid k).nonneg i)
    · rw [tr.uAt_end k i]
      exact Rat.mul_nonneg (by have := (prof.cells k).Ph_nonneg; unfold SplineCell.P; grind)
        ((tr.uR k).nonneg i)
  sum_eq_one := by
    rw [fsum_swap]
    have hcell : ∀ k : Fin N,
        fsum n (fun i => simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi * tr.uAt k xi i)) =
        simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi) := by
      intro k
      unfold simpson
      dsimp only
      rw [fsum_mul_left, fsum_add, fsum_add]
      have hs0 : fsum n (fun i => 2 * (prof.cells k).P 0 * tr.uAt k 0 i) =
                 2 * (prof.cells k).P 0 := by
        have : fsum n (fun i => 2 * (prof.cells k).P 0 * tr.uAt k 0 i) =
               2 * (prof.cells k).P 0 * fsum n (tr.uL k).val := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; rw [tr.uAt_zero k i]
        rw [this, (tr.uL k).sum_eq_one]; grind
      have hsm : fsum n (fun i => 4 * (2 * (prof.cells k).P ((prof.cells k).h / 2) *
                   tr.uAt k ((prof.cells k).h / 2) i)) =
                 4 * (2 * (prof.cells k).P ((prof.cells k).h / 2)) := by
        have : fsum n (fun i => 4 * (2 * (prof.cells k).P ((prof.cells k).h / 2) *
                   tr.uAt k ((prof.cells k).h / 2) i)) =
               (4 * (2 * (prof.cells k).P ((prof.cells k).h / 2))) * fsum n (tr.uMid k).val := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; rw [tr.uAt_mid k i]; grind
        rw [this, (tr.uMid k).sum_eq_one]; grind
      have hsh : fsum n (fun i => 2 * (prof.cells k).P (prof.cells k).h *
                   tr.uAt k (prof.cells k).h i) =
                 2 * (prof.cells k).P (prof.cells k).h := by
        have : fsum n (fun i => 2 * (prof.cells k).P (prof.cells k).h *
                   tr.uAt k (prof.cells k).h i) =
               2 * (prof.cells k).P (prof.cells k).h * fsum n (tr.uR k).val := by
          rw [← fsum_mul_left]; apply fsum_congr; intro i; rw [tr.uAt_end k i]
        rw [this, (tr.uR k).sum_eq_one]; grind
      rw [hs0, hsm, hsh]
    rw [fsum_congr N _ _ hcell]
    exact prof.hnorm

/-- Exact integral part of gradient `g_int(p) = ∑_k ∫ w_k(ξ) R_{a_k + ξ}^T u_k(ξ) dξ`. -/
def gInt (tr : PiecewiseAffineTraj n N prof A eta p) (i : Fin n) : Rat :=
  fsum N (fun k => simpson (prof.cells k).h (fun xi =>
    (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i))

/-- Exact boundary-atom part of gradient `g_atom(p) = P_end R_1^T u_η(1; p)`. -/
def gAtom (tr : PiecewiseAffineTraj n N prof A eta p) (i : Fin n) : Rat :=
  prof.P_end * rotMatTVec n A 1 tr.uEnd.val i

/-- Full exact gradient `∇f_P^{(η)}(p) = g_int(p) + g_atom(p)`. -/
def gSmooth (tr : PiecewiseAffineTraj n N prof A eta p) (i : Fin n) : Rat :=
  tr.gInt i + tr.gAtom i

/-- Full exact potential gradient `∇Φ_P^{(η)}(p) = ∇f_P^{(η)}(p) - S p`. -/
def gradPhi (tr : PiecewiseAffineTraj n N prof A eta p) (i : Fin n) : Rat :=
  tr.gSmooth i - matVec n (symPart n A) p.val i

/-- Helper: pulling `dot n v _` inside `fsum N` + `simpson` for any cell-wise vector function. -/
theorem dot_fsum_simpson (v : Fin n → Rat) (h : Fin N → Rat) (F : Fin N → Rat → Fin n → Rat) :
    dot n v (fun i => fsum N (fun k => simpson (h k) (fun xi => F k xi i))) =
      fsum N (fun k => simpson (h k) (fun xi => dot n v (F k xi))) := by
  unfold dot
  have h1 : fsum n (fun i => v i * fsum N (fun k => simpson (h k) (fun xi => F k xi i))) =
            fsum n (fun i => fsum N (fun k => v i * simpson (h k) (fun xi => F k xi i))) := by
    apply fsum_congr; intro i; rw [← fsum_mul_left]
  rw [h1, fsum_swap]
  apply fsum_congr; intro k
  unfold simpson
  dsimp only
  have h2 : fsum n (fun i => v i * (h k / 6 * (F k 0 i + 4 * F k (h k / 2) i + F k (h k) i))) =
            (h k / 6) * fsum n (fun i =>
              v i * F k 0 i + 4 * (v i * F k (h k / 2) i) + v i * F k (h k) i) := by
    rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
  rw [h2, fsum_add, fsum_add, fsum_mul_left]

/-- **Exact Smoothed Integration by Parts (Zero-Calculus)**:
`f_P^{(η)}(p) + ⟨S p, q_P^{(η)}⟩ = M_0^{(η)}(p)`.
Notice the boundary atom `+ P_end M_1^{(η)}(p)` in `fSmooth` cancels `-P_end M_1^{(η)}(p)`
from telescoping identically, with zero error term. -/
theorem smoothed_ibp_exact (tr : PiecewiseAffineTraj n N prof A eta p) (heta : 0 < eta) :
    tr.fSmooth + dot n (matVec n (symPart n A) p.val) tr.qSurvival.val = tr.M0 := by
  let Sp := matVec n (symPart n A) p.val
  have hq : dot n Sp tr.qSurvival.val =
      fsum N (fun k => simpson (prof.cells k).h (fun xi =>
        2 * (prof.cells k).P xi * dot n Sp (tr.uAt k xi))) := by
    change dot n Sp (fun i => fsum N (fun k =>
      simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi * tr.uAt k xi i))) = _
    rw [dot_fsum_simpson Sp (fun k => (prof.cells k).h)
      (fun k xi i => 2 * (prof.cells k).P xi * tr.uAt k xi i)]
    apply fsum_congr; intro k
    unfold simpson; dsimp only
    have hpull : ∀ xi, dot n Sp (fun i => 2 * (prof.cells k).P xi * tr.uAt k xi i) =
                       2 * (prof.cells k).P xi * dot n Sp (tr.uAt k xi) := by
      intro xi; unfold dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [hpull 0, hpull ((prof.cells k).h / 2), hpull (prof.cells k).h]
  have hcell : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi) +
      simpson (prof.cells k).h (fun xi => 2 * (prof.cells k).P xi * dot n Sp (tr.uAt k xi)) =
      (prof.cells k).P 0 * tr.M_at k 0 -
      (prof.cells k).P (prof.cells k).h * tr.M_at k (prof.cells k).h := by
    intro k
    let c := prof.cells k
    let m0 := smoothedObj n eta (rotMatVec n A c.a p.val) (tr.u0 k)
    let m1 := -2 * dot n Sp (tr.u0 k)
    let m2 := -dot n Sp (tr.u1 k)
    have hM : ∀ xi, tr.M_at k xi = m0 + m1 * xi + m2 * (xi * xi) := by
      intro xi
      unfold M_at uAt
      have hqM := active_set_quadratic_M n A eta c.a xi (tr.tau0 k) (tr.tau1 k) heta
        p.val (tr.u0 k) (tr.u1 k) (tr.hu1_sum k) (tr.hkkt0 k) (tr.hkkt1 k)
      change smoothedObj n eta (rotMatVec n A (c.a + xi) p.val) (fun i => tr.u0 k i + xi * tr.u1 k i) = _
      rw [hqM]
      unfold m0 m1 m2 Sp
      grind
    have hdot : ∀ xi, 2 * dot n Sp (tr.uAt k xi) = -(m1 + 2 * m2 * xi) := by
      intro xi
      unfold uAt m1 m2 dot
      have hlin : fsum n (fun i => Sp i * (tr.u0 k i + xi * tr.u1 k i)) =
                  fsum n (fun i => Sp i * tr.u0 k i) +
                  xi * fsum n (fun i => Sp i * tr.u1 k i) := by
        rw [← fsum_mul_left, ← fsum_add]
        apply fsum_congr; intro i; grind
      rw [hlin]; grind
    have hibp := quad_poly_ibp c.h c.P0 c.P1 c.P2 m0 m1 m2
    unfold simpson
    dsimp only
    rw [hM 0, hM (c.h / 2), hM c.h]
    have hd0 := hdot 0
    have hdm := hdot (c.h / 2)
    have hdh := hdot c.h
    change (c.h / 6) * (c.w 0 * (m0 + m1 * 0 + m2 * (0 * 0)) +
              4 * (c.w (c.h / 2) * (m0 + m1 * (c.h / 2) + m2 * (c.h / 2 * (c.h / 2)))) +
              c.w c.h * (m0 + m1 * c.h + m2 * (c.h * c.h))) +
           (c.h / 6) * (2 * c.P 0 * dot n Sp (tr.uAt k 0) +
              4 * (2 * c.P (c.h / 2) * dot n Sp (tr.uAt k (c.h / 2))) +
              2 * c.P c.h * dot n Sp (tr.uAt k c.h)) = _
    unfold SplineCell.w SplineCell.P
    dsimp only at hibp
    grind
  have hsum :
      fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi)) +
      dot n Sp tr.qSurvival.val =
      fsum N (fun k => (prof.cells k).P 0 * tr.M_at k 0 -
                       (prof.cells k).P (prof.cells k).h * tr.M_at k (prof.cells k).h) := by
    rw [hq, ← fsum_add]
    exact fsum_congr N _ _ hcell
  have hM_cont : ∀ (k : Nat) (hk : k + 1 < N),
      tr.M_at ⟨k, Nat.lt_of_succ_lt hk⟩ (prof.cells ⟨k, Nat.lt_of_succ_lt hk⟩).h =
      tr.M_at ⟨k + 1, hk⟩ 0 := by
    intro k hk
    unfold M_at
    have ha : (prof.cells ⟨k, Nat.lt_of_succ_lt hk⟩).a +
              (prof.cells ⟨k, Nat.lt_of_succ_lt hk⟩).h = (prof.cells ⟨k + 1, hk⟩).a + 0 := by
      rw [prof.ha_cont k hk]; grind
    have hu : tr.uAt ⟨k, Nat.lt_of_succ_lt hk⟩ (prof.cells ⟨k, Nat.lt_of_succ_lt hk⟩).h =
              tr.uAt ⟨k + 1, hk⟩ 0 := by
      funext i
      rw [tr.uAt_end, tr.uAt_zero, tr.hu_cont k hk i]
    rw [ha, hu]
  have htel := fsum_telescope N prof.hN
    (fun k => (prof.cells k).P 0 * tr.M_at k 0)
    (fun k => (prof.cells k).P (prof.cells k).h * tr.M_at k (prof.cells k).h)
    (fun k hk => by rw [prof.hP_cont k hk, hM_cont k hk])
  have hM0_eq : tr.M_at ⟨0, prof.hN⟩ 0 = tr.M0 := by
    unfold M_at M0 uStart
    have ha : (prof.cells ⟨0, prof.hN⟩).a + 0 = 0 := by rw [prof.ha_start]; grind
    have hu : tr.uAt ⟨0, prof.hN⟩ 0 = (tr.uL ⟨0, prof.hN⟩).val := funext (tr.uAt_zero _)
    rw [ha, hu]
  have hM1_eq : tr.M_at ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩
                  (prof.cells ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩).h = tr.M1 := by
    unfold M_at M1 uEnd
    have ha := prof.ha_finish
    have hu : tr.uAt ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩
                (prof.cells ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩).h =
              (tr.uR ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩).val := funext (tr.uAt_end _)
    rw [ha, hu]
  rw [htel, prof.hP_start, prof.hP_finish, hM0_eq, hM1_eq] at hsum
  unfold fSmooth
  change fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi)) +
         prof.P_end * tr.M1 + dot n Sp tr.qSurvival.val = tr.M0
  grind

/-- **Exact Smoothed Euler Inequality**: `f_P^{(η)}(p) ≤ ⟨∇f_P^{(η)}(p), p⟩`. -/
theorem smoothed_euler_ge (tr : PiecewiseAffineTraj n N prof A eta p) (heta : 0 < eta) :
    tr.fSmooth ≤ dot n tr.gSmooth p.val := by
  have hgInt_dot : dot n tr.gInt p.val =
      fsum N (fun k => simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * dot n (tr.uAt k xi) (rotMatVec n A ((prof.cells k).a + xi) p.val))) := by
    rw [dot_comm]
    change dot n p.val (fun i => fsum N (fun k => simpson (prof.cells k).h (fun xi =>
      (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i))) = _
    rw [dot_fsum_simpson p.val (fun k => (prof.cells k).h)
      (fun k xi i => (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i)]
    apply fsum_congr; intro k
    unfold simpson; dsimp only
    have hpt : ∀ xi, dot n p.val (fun i => (prof.cells k).w xi *
                       rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i) =
                     (prof.cells k).w xi *
                       dot n (tr.uAt k xi) (rotMatVec n A ((prof.cells k).a + xi) p.val) := by
      intro xi
      have h1 : dot n p.val (fun i => (prof.cells k).w xi *
                  rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i) =
                (prof.cells k).w xi *
                  dot n (rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi)) p.val := by
        rw [dot_comm]; unfold dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [h1, dot_rotMatTVec]
    rw [hpt 0, hpt ((prof.cells k).h / 2), hpt (prof.cells k).h]
  have hgAtom_dot : dot n tr.gAtom p.val =
      prof.P_end * dot n tr.uEnd.val (rotMatVec n A 1 p.val) := by
    have h1 : dot n tr.gAtom p.val = prof.P_end * dot n (rotMatTVec n A 1 tr.uEnd.val) p.val := by
      unfold gAtom dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [h1, dot_rotMatTVec]
  have hg_split : dot n tr.gSmooth p.val = dot n tr.gInt p.val + dot n tr.gAtom p.val :=
    dot_add_left n tr.gInt tr.gAtom p.val
  have hcell_le : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi) ≤
      simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * dot n (tr.uAt k xi) (rotMatVec n A ((prof.cells k).a + xi) p.val)) := by
    intro k
    have hpt_le : ∀ xi, 0 ≤ xi → xi ≤ (prof.cells k).h →
        (prof.cells k).w xi * tr.M_at k xi ≤
        (prof.cells k).w xi * dot n (tr.uAt k xi) (rotMatVec n A ((prof.cells k).a + xi) p.val) := by
      intro xi h0 h1
      have hw := (prof.cells k).w_nonneg_at xi h0 h1
      have hl2 : 0 ≤ l2Sq n (tr.uAt k xi) / (2 * eta) :=
        rat_div_nonneg (l2Sq_nonneg n _) (by grind)
      unfold M_at smoothedObj
      have := Rat.mul_nonneg hw hl2
      grind
    apply simpson_le (prof.cells k).h (prof.cells k).h_nonneg
    · exact hpt_le 0 (by grind) (prof.cells k).h_nonneg
    · exact hpt_le ((prof.cells k).h / 2) (by have := (prof.cells k).h_nonneg; grind)
        (by have := (prof.cells k).h_nonneg; grind)
    · exact hpt_le (prof.cells k).h (prof.cells k).h_nonneg (by grind)
  have hatom_le : prof.P_end * tr.M1 ≤ prof.P_end * dot n tr.uEnd.val (rotMatVec n A 1 p.val) := by
    have hl2 : 0 ≤ l2Sq n tr.uEnd.val / (2 * eta) := rat_div_nonneg (l2Sq_nonneg n _) (by grind)
    unfold M1 smoothedObj
    have := Rat.mul_nonneg prof.hP_end_nn hl2
    grind
  have hsum_le :
      fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi)) ≤
      dot n tr.gInt p.val := by
    rw [hgInt_dot]; exact fsum_le N _ _ hcell_le
  unfold fSmooth
  rw [hg_split, hgAtom_dot]
  grind

end PiecewiseAffineTraj

end SymmetricNash
