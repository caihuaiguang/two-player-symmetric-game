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

/-- Exact `l1`-smoothness of the full smoothed potential `Φ_P^{(η)}` on any common
refinement partition `prof`:
`Φ_P^{(η)}(p₂) - Φ_P^{(η)}(p₁) - ⟨∇Φ_P^{(η)}(p₁), p₂ - p₁⟩ ≤ (L_1 / 2) ‖p₂ - p₁‖_1^2`,
with `L_1 = η n / 4 + 1 / 2`. -/
theorem smoothed_potential_l1_smooth {p1 p2 : Simplex n}
    (tr1 : PiecewiseAffineTraj n N prof A eta p1)
    (tr2 : PiecewiseAffineTraj n N prof A eta p2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (heta : 0 < eta) :
    let d : Fin n → Rat := fun i => p2.val i - p1.val i
    let L1 : Rat := eta * (n : Rat) / 4 + 1 / 2
    tr2.phiSmooth - tr1.phiSmooth - dot n tr1.gradPhi d ≤
      (L1 / 2) * (l1Norm n d * l1Norm n d) := by
  intro d L1
  let B : Rat := (eta * (n : Rat) / 8) * (l1Norm n d * l1Norm n d)
  have hgInt_dot : dot n tr1.gInt d =
      fsum N (fun k => simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * dot n (rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi)) d)) := by
    rw [dot_comm]
    change dot n d (fun i => fsum N (fun k => simpson (prof.cells k).h (fun xi =>
      (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi) i))) = _
    rw [dot_fsum_simpson d (fun k => (prof.cells k).h)
      (fun k xi i => (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi) i)]
    apply fsum_congr; intro k
    unfold simpson; dsimp only
    have hpt : ∀ xi, dot n d (fun i => (prof.cells k).w xi *
                       rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi) i) =
                     (prof.cells k).w xi *
                       dot n (rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi)) d := by
      intro xi
      rw [dot_comm]; unfold dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
    rw [hpt 0, hpt ((prof.cells k).h / 2), hpt (prof.cells k).h]
  have hgAtom_dot : dot n tr1.gAtom d =
      prof.P_end * dot n (rotMatTVec n A 1 tr1.uEnd.val) d := by
    unfold gAtom dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
  have hcell_le : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr2.M_at k xi) -
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr1.M_at k xi) -
      simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * dot n (rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi)) d) ≤
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * B) := by
    intro k
    let c := prof.cells k
    rw [← simpson_sub, ← simpson_sub]
    apply simpson_le c.h c.h_nonneg
    · have h0 : c.a + 0 = c.a := by grind
      have ht0 : 0 ≤ c.a + 0 := by have := c.a_nonneg; grind
      have ht1 : c.a + 0 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hopt1 : IsSmoothedOpt n eta (rotMatVec n A (c.a + 0) p1.val) (tr1.uL k) := by
        rw [h0]; exact tr1.hopt0 k
      have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta (c.a + 0) heta ht0 ht1
        p1 p2 (tr1.uL k) (tr2.uL k) hopt1
      have hu1 : tr1.uAt k 0 = (tr1.uL k).val := funext (tr1.uAt_zero k)
      have hu2 : tr2.uAt k 0 = (tr2.uL k).val := funext (tr2.uAt_zero k)
      have hw := c.w_nonneg_at 0 (by grind) c.h_nonneg
      unfold M_at
      change c.w 0 * smoothedObj n eta (rotMatVec n A (c.a + 0) p2.val) (tr2.uAt k 0) -
             c.w 0 * smoothedObj n eta (rotMatVec n A (c.a + 0) p1.val) (tr1.uAt k 0) -
             c.w 0 * dot n (rotMatTVec n A (c.a + 0) (tr1.uAt k 0)) d ≤ c.w 0 * B
      rw [hu1, hu2]
      have := Rat.mul_nonneg hw (show 0 ≤ B -
        (smoothedObj n eta (rotMatVec n A (c.a + 0) p2.val) (tr2.uL k).val -
         smoothedObj n eta (rotMatVec n A (c.a + 0) p1.val) (tr1.uL k).val -
         dot n (rotMatTVec n A (c.a + 0) (tr1.uL k).val) d) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h / 2 := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h / 2 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta (c.a + c.h / 2) heta ht0 ht1
        p1 p2 (tr1.uMid k) (tr2.uMid k) (tr1.hoptMid k)
      have hu1 : tr1.uAt k (c.h / 2) = (tr1.uMid k).val := funext (tr1.uAt_mid k)
      have hu2 : tr2.uAt k (c.h / 2) = (tr2.uMid k).val := funext (tr2.uAt_mid k)
      have hw := c.w_nonneg_at (c.h / 2) (by have := c.h_nonneg; grind) (by have := c.h_nonneg; grind)
      unfold M_at
      change c.w (c.h / 2) * smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p2.val) (tr2.uAt k (c.h / 2)) -
             c.w (c.h / 2) * smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p1.val) (tr1.uAt k (c.h / 2)) -
             c.w (c.h / 2) * dot n (rotMatTVec n A (c.a + c.h / 2) (tr1.uAt k (c.h / 2))) d ≤
             c.w (c.h / 2) * B
      rw [hu1, hu2]
      have := Rat.mul_nonneg hw (show 0 ≤ B -
        (smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p2.val) (tr2.uMid k).val -
         smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p1.val) (tr1.uMid k).val -
         dot n (rotMatTVec n A (c.a + c.h / 2) (tr1.uMid k).val) d) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h ≤ 1 := c.b_le_one
      have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta (c.a + c.h) heta ht0 ht1
        p1 p2 (tr1.uR k) (tr2.uR k) (tr1.hoptH k)
      have hu1 : tr1.uAt k c.h = (tr1.uR k).val := funext (tr1.uAt_end k)
      have hu2 : tr2.uAt k c.h = (tr2.uR k).val := funext (tr2.uAt_end k)
      have hw := c.w_nonneg_at c.h c.h_nonneg (by grind)
      unfold M_at
      change c.w c.h * smoothedObj n eta (rotMatVec n A (c.a + c.h) p2.val) (tr2.uAt k c.h) -
             c.w c.h * smoothedObj n eta (rotMatVec n A (c.a + c.h) p1.val) (tr1.uAt k c.h) -
             c.w c.h * dot n (rotMatTVec n A (c.a + c.h) (tr1.uAt k c.h)) d ≤ c.w c.h * B
      rw [hu1, hu2]
      have := Rat.mul_nonneg hw (show 0 ≤ B -
        (smoothedObj n eta (rotMatVec n A (c.a + c.h) p2.val) (tr2.uR k).val -
         smoothedObj n eta (rotMatVec n A (c.a + c.h) p1.val) (tr1.uR k).val -
         dot n (rotMatTVec n A (c.a + c.h) (tr1.uR k).val) d) by grind)
      grind
  have hatom_le :
      prof.P_end * tr2.M1 - prof.P_end * tr1.M1 -
      prof.P_end * dot n (rotMatTVec n A 1 tr1.uEnd.val) d ≤ prof.P_end * B := by
    have hopt1 : IsSmoothedOpt n eta (rotMatVec n A 1 p1.val) tr1.uEnd := by
      unfold uEnd
      have ha := prof.ha_finish
      have h := tr1.hoptH ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩
      rw [ha] at h; exact h
    have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta 1 heta (by grind) (by grind)
      p1 p2 tr1.uEnd tr2.uEnd hopt1
    unfold M1
    have := Rat.mul_nonneg prof.hP_end_nn (show 0 ≤ B -
      (smoothedObj n eta (rotMatVec n A 1 p2.val) tr2.uEnd.val -
       smoothedObj n eta (rotMatVec n A 1 p1.val) tr1.uEnd.val -
       dot n (rotMatTVec n A 1 tr1.uEnd.val) d) by grind)
    grind
  have hf_le : tr2.fSmooth - tr1.fSmooth - dot n tr1.gSmooth d ≤ B := by
    have hsum_cells :
        fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr2.M_at k xi)) -
        fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr1.M_at k xi)) -
        dot n tr1.gInt d ≤
        fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) * B := by
      rw [hgInt_dot, ← fsum_sub, ← fsum_sub]
      calc fsum N (fun k =>
              simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr2.M_at k xi) -
              simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr1.M_at k xi) -
              simpson (prof.cells k).h (fun xi =>
                (prof.cells k).w xi * dot n (rotMatTVec n A ((prof.cells k).a + xi) (tr1.uAt k xi)) d))
        _ ≤ fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * B)) :=
            fsum_le N _ _ hcell_le
        _ = fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w * B) := by
            apply fsum_congr; intro k; unfold simpson; grind
        _ = fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) * B :=
            fsum_mul_right N _ B
    have hg_split : dot n tr1.gSmooth d = dot n tr1.gInt d + dot n tr1.gAtom d :=
      dot_add_left n tr1.gInt tr1.gAtom d
    have hmass := prof.mass_eq_one
    have hB_tot :
        fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) * B + prof.P_end * B = B := by
      have h1 : fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) * B + prof.P_end * B =
                (fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) + prof.P_end) * B := by grind
      rw [h1, hmass]; grind
    unfold fSmooth
    rw [hg_split, hgAtom_dot]
    grind
  -- Quadratic part: -(1/2) p2^T S p2 + (1/2) p1^T S p1 + ⟨S p1, d⟩ = -(1/2) d^T S d
  have hquad_id :
      -(1 / 2 : Rat) * bilin n (symPart n A) p2.val p2.val +
      (1 / 2 : Rat) * bilin n (symPart n A) p1.val p1.val +
      dot n (matVec n (symPart n A) p1.val) d =
      -(1 / 2 : Rat) * bilin n (symPart n A) d d := by
    let S := symPart n A
    have hsymm : ∀ x y : Fin n → Rat, bilin n S x y = bilin n S y x := by
      intro x y
      have h1 : bilin n S x y = bilin n (fun i j => S j i) x y := by
        unfold bilin dot matVec S symPart
        apply fsum_congr; intro i; congr 1; apply fsum_congr; intro j; grind
      rw [h1, bilin_transpose]
    have hexp : bilin n S d d =
        bilin n S p2.val p2.val - 2 * bilin n S p1.val p2.val + bilin n S p1.val p1.val := by
      have h1 : bilin n S d d =
          bilin n S p2.val p2.val - bilin n S p2.val p1.val -
          bilin n S p1.val p2.val + bilin n S p1.val p1.val := by
        unfold bilin dot matVec d
        have hmv : ∀ i, fsum n (fun j => S i j * (p2.val j - p1.val j)) =
                        fsum n (fun j => S i j * p2.val j) - fsum n (fun j => S i j * p1.val j) := by
          intro i; rw [← fsum_sub]; apply fsum_congr; intro j; grind
        calc fsum n (fun i => (p2.val i - p1.val i) * fsum n (fun j => S i j * (p2.val j - p1.val j)))
          _ = fsum n (fun i =>
                (p2.val i * fsum n (fun j => S i j * p2.val j) -
                 p2.val i * fsum n (fun j => S i j * p1.val j)) -
                (p1.val i * fsum n (fun j => S i j * p2.val j) -
                 p1.val i * fsum n (fun j => S i j * p1.val j))) := by
              apply fsum_congr; intro i; rw [hmv i]; grind
          _ = _ := by rw [fsum_sub, fsum_sub, fsum_sub]; grind
      rw [h1, hsymm p2.val p1.val]; grind
    have hdot_S : dot n (matVec n S p1.val) d = bilin n S p1.val p2.val - bilin n S p1.val p1.val := by
      rw [dot_comm, dot_sub_left]
      have h1 : dot n p2.val (matVec n S p1.val) = bilin n S p2.val p1.val := rfl
      have h2 : dot n p1.val (matVec n S p1.val) = bilin n S p1.val p1.val := rfl
      rw [h1, h2, hsymm p2.val p1.val]
    change -(1 / 2 : Rat) * bilin n S p2.val p2.val + (1 / 2 : Rat) * bilin n S p1.val p1.val +
           dot n (matVec n S p1.val) d = -(1 / 2 : Rat) * bilin n S d d
    rw [hexp, hdot_S]; grind
  have hS_le := symPart_quad_diff_le n A hA0 hA1 d (simplex_diff_sum_zero n p1 p2)
  have hgrad_split : dot n tr1.gradPhi d = dot n tr1.gSmooth d - dot n (matVec n (symPart n A) p1.val) d :=
    dot_sub_left n tr1.gSmooth (matVec n (symPart n A) p1.val) d
  unfold phiSmooth
  rw [hgrad_split]
  grind

/-- Exact potential bounds: `-1 - 1 / (2η) ≤ Φ_P^{(η)}(p) ≤ 1 / 2`. -/
theorem smoothed_potential_bounds (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (heta : 0 < eta) :
    -1 - 1 / (2 * eta) ≤ tr.phiSmooth ∧ tr.phiSmooth ≤ 1 / 2 := by
  have hcell_lo : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * (-((prof.cells k).a + xi) - 1 / (2 * eta))) ≤
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi) := by
    intro k
    let c := prof.cells k
    apply simpson_le c.h c.h_nonneg
    · have h0 : c.a + 0 = c.a := by grind
      have ht0 : 0 ≤ c.a + 0 := by have := c.a_nonneg; grind
      have ht1 : c.a + 0 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hopt : IsSmoothedOpt n eta (rotMatVec n A (c.a + 0) p.val) (tr.uL k) := by
        rw [h0]; exact tr.hopt0 k
      have hge := smoothed_support_ge_lower n eta heta (rotMatVec n A (c.a + 0) p.val) (tr.uL k)
        hopt (-(c.a + 0)) (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + 0) ht0 ht1 p i).1)
      have hu : tr.uAt k 0 = (tr.uL k).val := funext (tr.uAt_zero k)
      have hw := c.w_nonneg_at 0 (by grind) c.h_nonneg
      unfold M_at
      change c.w 0 * (-(c.a + 0) - 1 / (2 * eta)) ≤
             c.w 0 * smoothedObj n eta (rotMatVec n A (c.a + 0) p.val) (tr.uAt k 0)
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ smoothedObj n eta (rotMatVec n A (c.a + 0) p.val) (tr.uL k).val -
        (-(c.a + 0) - 1 / (2 * eta)) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h / 2 := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h / 2 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hge := smoothed_support_ge_lower n eta heta (rotMatVec n A (c.a + c.h / 2) p.val)
        (tr.uMid k) (tr.hoptMid k) (-(c.a + c.h / 2))
        (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + c.h / 2) ht0 ht1 p i).1)
      have hu : tr.uAt k (c.h / 2) = (tr.uMid k).val := funext (tr.uAt_mid k)
      have hw := c.w_nonneg_at (c.h / 2) (by have := c.h_nonneg; grind) (by have := c.h_nonneg; grind)
      unfold M_at
      change c.w (c.h / 2) * (-(c.a + c.h / 2) - 1 / (2 * eta)) ≤
             c.w (c.h / 2) * smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p.val) (tr.uAt k (c.h / 2))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p.val) (tr.uMid k).val -
        (-(c.a + c.h / 2) - 1 / (2 * eta)) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h ≤ 1 := c.b_le_one
      have hge := smoothed_support_ge_lower n eta heta (rotMatVec n A (c.a + c.h) p.val)
        (tr.uR k) (tr.hoptH k) (-(c.a + c.h))
        (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + c.h) ht0 ht1 p i).1)
      have hu : tr.uAt k c.h = (tr.uR k).val := funext (tr.uAt_end k)
      have hw := c.w_nonneg_at c.h c.h_nonneg (by grind)
      unfold M_at
      change c.w c.h * (-(c.a + c.h) - 1 / (2 * eta)) ≤
             c.w c.h * smoothedObj n eta (rotMatVec n A (c.a + c.h) p.val) (tr.uAt k c.h)
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ smoothedObj n eta (rotMatVec n A (c.a + c.h) p.val) (tr.uR k).val -
        (-(c.a + c.h) - 1 / (2 * eta)) by grind)
      grind
  have hcell_hi : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi) ≤
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * (1 - ((prof.cells k).a + xi))) := by
    intro k
    let c := prof.cells k
    apply simpson_le c.h c.h_nonneg
    · have ht0 : 0 ≤ c.a + 0 := by have := c.a_nonneg; grind
      have ht1 : c.a + 0 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hle := smoothed_support_le_upper n eta heta (rotMatVec n A (c.a + 0) p.val) (tr.uL k)
        (1 - (c.a + 0)) (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + 0) ht0 ht1 p i).2)
      have hu : tr.uAt k 0 = (tr.uL k).val := funext (tr.uAt_zero k)
      have hw := c.w_nonneg_at 0 (by grind) c.h_nonneg
      unfold M_at
      change c.w 0 * smoothedObj n eta (rotMatVec n A (c.a + 0) p.val) (tr.uAt k 0) ≤
             c.w 0 * (1 - (c.a + 0))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + 0)) -
        smoothedObj n eta (rotMatVec n A (c.a + 0) p.val) (tr.uL k).val by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h / 2 := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h / 2 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hle := smoothed_support_le_upper n eta heta (rotMatVec n A (c.a + c.h / 2) p.val)
        (tr.uMid k) (1 - (c.a + c.h / 2))
        (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + c.h / 2) ht0 ht1 p i).2)
      have hu : tr.uAt k (c.h / 2) = (tr.uMid k).val := funext (tr.uAt_mid k)
      have hw := c.w_nonneg_at (c.h / 2) (by have := c.h_nonneg; grind) (by have := c.h_nonneg; grind)
      unfold M_at
      change c.w (c.h / 2) * smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p.val) (tr.uAt k (c.h / 2)) ≤
             c.w (c.h / 2) * (1 - (c.a + c.h / 2))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + c.h / 2)) -
        smoothedObj n eta (rotMatVec n A (c.a + c.h / 2) p.val) (tr.uMid k).val by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h ≤ 1 := c.b_le_one
      have hle := smoothed_support_le_upper n eta heta (rotMatVec n A (c.a + c.h) p.val)
        (tr.uR k) (1 - (c.a + c.h))
        (fun i => (rotMatVec_bounds n A hA0 hA1 (c.a + c.h) ht0 ht1 p i).2)
      have hu : tr.uAt k c.h = (tr.uR k).val := funext (tr.uAt_end k)
      have hw := c.w_nonneg_at c.h c.h_nonneg (by grind)
      unfold M_at
      change c.w c.h * smoothedObj n eta (rotMatVec n A (c.a + c.h) p.val) (tr.uAt k c.h) ≤
             c.w c.h * (1 - (c.a + c.h))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + c.h)) -
        smoothedObj n eta (rotMatVec n A (c.a + c.h) p.val) (tr.uR k).val by grind)
      grind
  have hM1_lo : -1 - 1 / (2 * eta) ≤ tr.M1 := by
    have hopt : IsSmoothedOpt n eta (rotMatVec n A 1 p.val) tr.uEnd := by
      unfold uEnd
      have h := tr.hoptH ⟨N - 1, Nat.sub_lt prof.hN Nat.zero_lt_one⟩
      rw [prof.ha_finish] at h; exact h
    exact smoothed_support_ge_lower n eta heta (rotMatVec n A 1 p.val) tr.uEnd hopt (-1)
      (fun i => (rotMatVec_bounds n A hA0 hA1 1 (by grind) (by grind) p i).1)
  have hM1_hi : tr.M1 ≤ 0 := by
    unfold M1
    have h := smoothed_support_le_upper n eta heta (rotMatVec n A 1 p.val) tr.uEnd (1 - 1)
      (fun i => (rotMatVec_bounds n A hA0 hA1 1 (by grind) (by grind) p i).2)
    grind
  have hlo_sum :
      -1 / 2 - 1 / (2 * eta) ≤ tr.fSmooth := by
    have hs := fsum_le N _ _ hcell_lo
    have hrew :
        fsum N (fun k => simpson (prof.cells k).h (fun xi =>
          (prof.cells k).w xi * (-((prof.cells k).a + xi) - 1 / (2 * eta)))) =
        -fsum N (fun k => simpson (prof.cells k).h
          (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi))) -
        (1 / (2 * eta)) * fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) := by
      rw [← fsum_neg, ← fsum_mul_left, ← fsum_sub]
      apply fsum_congr; intro k; unfold simpson; grind
    rw [hrew] at hs
    have ha : -prof.P_end - prof.P_end * (1 / (2 * eta)) ≤ prof.P_end * tr.M1 := by
      have h1 := Rat.mul_nonneg prof.hP_end_nn (show 0 ≤ tr.M1 - (-1 - 1 / (2 * eta)) by grind)
      have h2 : prof.P_end * (tr.M1 - (-1 - 1 / (2 * eta))) =
                prof.P_end * tr.M1 + prof.P_end + prof.P_end * (1 / (2 * eta)) := by grind
      rw [h2] at h1; grind
    have hm := prof.mass_eq_one
    have hf := prof.first_moment_eq_half
    have htot_eta :
        (1 / (2 * eta)) * fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) +
        prof.P_end * (1 / (2 * eta)) = 1 / (2 * eta) := by
      have h1 : (1 / (2 * eta)) * fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) +
                prof.P_end * (1 / (2 * eta)) =
                (1 / (2 * eta)) * (fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w) +
                prof.P_end) := by grind
      rw [h1, hm]; grind
    unfold fSmooth
    let S1 := fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi)))
    let S2 := (1 / (2 * eta)) * fsum N (fun k => simpson (prof.cells k).h (prof.cells k).w)
    let S3 := prof.P_end * (1 / (2 * eta))
    let T1 := fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * tr.M_at k xi))
    let T2 := prof.P_end * tr.M1
    have hs' : -S1 - S2 ≤ T1 := hs
    have ha' : -prof.P_end - S3 ≤ T2 := ha
    have hf' : S1 + prof.P_end = 1 / 2 := hf
    have he' : S2 + S3 = 1 / (2 * eta) := htot_eta
    change -1 / 2 - 1 / (2 * eta) ≤ T1 + T2
    have h1 : -(S1 + prof.P_end) - (S2 + S3) ≤ T1 + T2 := by
      clear hcell_lo hcell_hi hrew hm hM1_lo hM1_hi hs ha hf htot_eta
      grind
    rw [hf', he'] at h1
    grind
  have hhi_sum : tr.fSmooth ≤ 1 / 2 := by
    have hs := fsum_le N _ _ hcell_hi
    have ha := Rat.mul_nonneg prof.hP_end_nn (show 0 ≤ -tr.M1 by grind)
    have h1m := prof.one_minus_t_moment_eq_half
    rw [h1m] at hs
    unfold fSmooth
    grind
  have hbil := bilin_bounds n A hA0 hA1 p p
  have hdiag := bilin_symPart_diag n A p.val
  unfold phiSmooth
  grind

/-- Exact coordinate bounds on `∇f_P^{(η)}(p)`: `-1/2 ≤ gSmooth_i ≤ 1/2`. -/
theorem smoothed_grad_f_bounds (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (i : Fin n) :
    -(1 / 2 : Rat) ≤ tr.gSmooth i ∧ tr.gSmooth i ≤ 1 / 2 := by
  have hcell_lo : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * (-((prof.cells k).a + xi))) ≤
      simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i) := by
    intro k
    let c := prof.cells k
    apply simpson_le c.h c.h_nonneg
    · have ht0 : 0 ≤ c.a + 0 := by have := c.a_nonneg; grind
      have ht1 : c.a + 0 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + 0) ht0 ht1 (tr.uL k) i).1
      have hu : tr.uAt k 0 = (tr.uL k).val := funext (tr.uAt_zero k)
      have hw := c.w_nonneg_at 0 (by grind) c.h_nonneg
      change c.w 0 * (-(c.a + 0)) ≤ c.w 0 * rotMatTVec n A (c.a + 0) (tr.uAt k 0) i
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ rotMatTVec n A (c.a + 0) (tr.uL k).val i - (-(c.a + 0)) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h / 2 := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h / 2 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + c.h / 2) ht0 ht1 (tr.uMid k) i).1
      have hu : tr.uAt k (c.h / 2) = (tr.uMid k).val := funext (tr.uAt_mid k)
      have hw := c.w_nonneg_at (c.h / 2) (by have := c.h_nonneg; grind) (by have := c.h_nonneg; grind)
      change c.w (c.h / 2) * (-(c.a + c.h / 2)) ≤
             c.w (c.h / 2) * rotMatTVec n A (c.a + c.h / 2) (tr.uAt k (c.h / 2)) i
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ rotMatTVec n A (c.a + c.h / 2) (tr.uMid k).val i -
        (-(c.a + c.h / 2)) by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h ≤ 1 := c.b_le_one
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + c.h) ht0 ht1 (tr.uR k) i).1
      have hu : tr.uAt k c.h = (tr.uR k).val := funext (tr.uAt_end k)
      have hw := c.w_nonneg_at c.h c.h_nonneg (by grind)
      change c.w c.h * (-(c.a + c.h)) ≤ c.w c.h * rotMatTVec n A (c.a + c.h) (tr.uAt k c.h) i
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ rotMatTVec n A (c.a + c.h) (tr.uR k).val i - (-(c.a + c.h)) by grind)
      grind
  have hcell_hi : ∀ k : Fin N,
      simpson (prof.cells k).h (fun xi =>
        (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i) ≤
      simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * (1 - ((prof.cells k).a + xi))) := by
    intro k
    let c := prof.cells k
    apply simpson_le c.h c.h_nonneg
    · have ht0 : 0 ≤ c.a + 0 := by have := c.a_nonneg; grind
      have ht1 : c.a + 0 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + 0) ht0 ht1 (tr.uL k) i).2
      have hu : tr.uAt k 0 = (tr.uL k).val := funext (tr.uAt_zero k)
      have hw := c.w_nonneg_at 0 (by grind) c.h_nonneg
      change c.w 0 * rotMatTVec n A (c.a + 0) (tr.uAt k 0) i ≤ c.w 0 * (1 - (c.a + 0))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + 0)) - rotMatTVec n A (c.a + 0) (tr.uL k).val i by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h / 2 := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h / 2 ≤ 1 := by have := c.b_le_one; have := c.h_nonneg; grind
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + c.h / 2) ht0 ht1 (tr.uMid k) i).2
      have hu : tr.uAt k (c.h / 2) = (tr.uMid k).val := funext (tr.uAt_mid k)
      have hw := c.w_nonneg_at (c.h / 2) (by have := c.h_nonneg; grind) (by have := c.h_nonneg; grind)
      change c.w (c.h / 2) * rotMatTVec n A (c.a + c.h / 2) (tr.uAt k (c.h / 2)) i ≤
             c.w (c.h / 2) * (1 - (c.a + c.h / 2))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + c.h / 2)) -
        rotMatTVec n A (c.a + c.h / 2) (tr.uMid k).val i by grind)
      grind
    · have ht0 : 0 ≤ c.a + c.h := by have := c.a_nonneg; have := c.h_nonneg; grind
      have ht1 : c.a + c.h ≤ 1 := c.b_le_one
      have hb := (rotMatTVec_bounds n A hA0 hA1 (c.a + c.h) ht0 ht1 (tr.uR k) i).2
      have hu : tr.uAt k c.h = (tr.uR k).val := funext (tr.uAt_end k)
      have hw := c.w_nonneg_at c.h c.h_nonneg (by grind)
      change c.w c.h * rotMatTVec n A (c.a + c.h) (tr.uAt k c.h) i ≤ c.w c.h * (1 - (c.a + c.h))
      rw [hu]
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - (c.a + c.h)) - rotMatTVec n A (c.a + c.h) (tr.uR k).val i by grind)
      grind
  have hatom_b := rotMatTVec_bounds n A hA0 hA1 1 (by grind) (by grind) tr.uEnd i
  have hatom_lo : -prof.P_end ≤ prof.P_end * rotMatTVec n A 1 tr.uEnd.val i := by
    have h1 := Rat.mul_nonneg prof.hP_end_nn (show 0 ≤ rotMatTVec n A 1 tr.uEnd.val i - (-1) by grind)
    have h2 : prof.P_end * (rotMatTVec n A 1 tr.uEnd.val i - (-1)) =
              prof.P_end * rotMatTVec n A 1 tr.uEnd.val i + prof.P_end := by grind
    rw [h2] at h1; grind
  have hatom_hi : prof.P_end * rotMatTVec n A 1 tr.uEnd.val i ≤ 0 := by
    have h1 := Rat.mul_nonneg prof.hP_end_nn (show 0 ≤ -rotMatTVec n A 1 tr.uEnd.val i by grind)
    have h2 : prof.P_end * (-rotMatTVec n A 1 tr.uEnd.val i) =
              -(prof.P_end * rotMatTVec n A 1 tr.uEnd.val i) := by grind
    rw [h2] at h1; grind
  have hneg :
      fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * (-((prof.cells k).a + xi)))) =
      -fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi))) := by
    rw [← fsum_neg]; apply fsum_congr; intro k; unfold simpson; grind
  have hlo := fsum_le N _ _ hcell_lo
  have hhi := fsum_le N _ _ hcell_hi
  rw [hneg] at hlo
  have hf := prof.first_moment_eq_half
  have h1m := prof.one_minus_t_moment_eq_half
  rw [h1m] at hhi
  unfold gSmooth gInt gAtom
  let S1 := fsum N (fun k => simpson (prof.cells k).h (fun xi => (prof.cells k).w xi * ((prof.cells k).a + xi)))
  let T1 := fsum N (fun k => simpson (prof.cells k).h (fun xi =>
    (prof.cells k).w xi * rotMatTVec n A ((prof.cells k).a + xi) (tr.uAt k xi) i))
  let T2 := prof.P_end * rotMatTVec n A 1 tr.uEnd.val i
  have hlo' : -S1 ≤ T1 := hlo
  have hhi' : T1 ≤ 1 / 2 := hhi
  have ha_lo' : -prof.P_end ≤ T2 := hatom_lo
  have ha_hi' : T2 ≤ 0 := hatom_hi
  have hf' : S1 + prof.P_end = 1 / 2 := hf
  change -(1 / 2) ≤ T1 + T2 ∧ T1 + T2 ≤ 1 / 2
  constructor
  · have h1 : -(S1 + prof.P_end) ≤ T1 + T2 := by
      clear hcell_lo hcell_hi hneg hatom_b h1m hlo hhi hatom_lo hatom_hi hf
      grind
    rw [hf'] at h1; grind
  · clear hcell_lo hcell_hi hneg hatom_b h1m hlo hhi hatom_lo hatom_hi hf hf' hlo' ha_lo'
    grind

/-- Exact tangent dual-norm bound on `∇Φ_P^{(η)}(p)`:
although raw coordinates satisfy `∇Φ_i ∈ [-3/2, 1/2]`, shifting by midpoint `-1/2` gives
`|(∇Φ + 1/2)_i| ≤ 1`, hence `|⟨∇Φ_P^{(η)}(p), d⟩| ≤ ‖d‖_1` for every zero-sum `d` (`∑ d_i = 0`). -/
theorem smoothed_grad_tangent_bound (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (d : Fin n → Rat) (hd : fsum n d = 0) :
    (dot n tr.gradPhi d).abs ≤ l1Norm n d := by
  have hbounds : ∀ i, -(3 / 2 : Rat) ≤ tr.gradPhi i ∧ tr.gradPhi i ≤ 1 / 2 := by
    intro i
    have hg := tr.smoothed_grad_f_bounds hA0 hA1 i
    have hS0 : ∀ a b, 0 ≤ symPart n A a b := fun a b => by
      unfold symPart; have := hA0 a b; have := hA0 b a; grind
    have hS1 : ∀ a b, symPart n A a b ≤ 1 := fun a b => by
      unfold symPart; have := hA1 a b; have := hA1 b a; grind
    have hSp := matVec_simplex_bounds n (symPart n A) hS0 hS1 p i
    unfold gradPhi
    grind
  have h := dot_zero_sum_abs_le_half_width n tr.gradPhi d (-(3 / 2 : Rat)) (1 / 2 : Rat) hd hbounds
  have hhw : ((1 / 2 : Rat) - (-(3 / 2 : Rat))) / 2 = 1 := by grind
  rw [hhw] at h
  grind

end PiecewiseAffineTraj

/-! ### Section 4: Grid-Rounded Frank-Wolfe Descent & Polynomial Termination -/

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn := Rat.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ b by grind)
  by_cases h : a * b = 0
  · have ha0 : a ≠ 0 := by grind
    have : b = (a * b) / a := by grind
    rw [h] at this; grind
  · grind

theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  unfold Rat.abs; split <;> split <;> split <;> grind

theorem rat_abs_mul_nonneg {a : Rat} (ha : 0 ≤ a) (b : Rat) : (a * b).abs = a * b.abs := by
  unfold Rat.abs
  by_cases hb : 0 ≤ b
  · have hab := Rat.mul_nonneg ha hb
    simp [hb, hab]
  · have hab : a * b ≤ 0 := by
      have := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
      grind
    by_cases h0 : a * b = 0
    · simp [hb, h0]
      have : a * (-b) = -(a * b) := by grind
      rw [h0] at this; grind
    · have hnot : ¬ 0 ≤ a * b := by grind
      simp [hb, hnot]; grind

/-- Exact `ℓ₁`-smoothness constant `L₁ = η n / 4 + 1 / 2` of `Φ_P^{(η)}`. -/
def L1_smooth (n : Nat) (eta : Rat) : Rat :=
  eta * (n : Rat) / 4 + 1 / 2

theorem L1_smooth_ge_half (n : Nat) (eta : Rat) (heta : 0 < eta) :
    (1 / 2 : Rat) ≤ L1_smooth n eta := by
  unfold L1_smooth
  have hn : (0 : Rat) ≤ (n : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg n)
  have := Rat.mul_nonneg (show (0 : Rat) ≤ eta by grind) hn
  grind

/-- Frank-Wolfe duality gap at `p` against reference strategy `s`: `⟨g, p - s⟩`. -/
def fwGap (n : Nat) (g : Fin n → Rat) (p s : Simplex n) : Rat :=
  dot n g (fun i => p.val i - s.val i)

/-- Every nonempty finite vector has a coordinate attaining its minimum. -/
theorem exists_min_coord : ∀ (n : Nat), 0 < n → ∀ (g : Fin n → Rat),
    ∃ i : Fin n, ∀ j : Fin n, g i ≤ g j
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, g => ⟨⟨0, Nat.zero_lt_one⟩, fun j => by
      have : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      rw [this]; grind⟩
  | m + 2, _, g => by
      have hm : 0 < m + 1 := Nat.succ_pos m
      obtain ⟨i0, hi0⟩ := exists_min_coord (m + 1) hm (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      let i0' : Fin (m + 2) := ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩
      by_cases hcmp : g i0' ≤ g last
      · refine ⟨i0', fun j => ?_⟩
        by_cases hj : j.val < m + 1
        · exact hi0 ⟨j.val, hj⟩
        · have : j = last := Fin.ext (show j.val = m + 1 by have := j.isLt; omega)
          rw [this]; exact hcmp
      · refine ⟨last, fun j => ?_⟩
        by_cases hj : j.val < m + 1
        · have h1 := hi0 ⟨j.val, hj⟩
          have h2 : g last ≤ g i0' := by grind
          exact Rat.le_trans h2 h1
        · have : j = last := Fin.ext (show j.val = m + 1 by have := j.isLt; omega)
          rw [this]; grind

/-- A minimum-gradient vertex maximizes the Frank-Wolfe gap over the entire simplex. -/
theorem fwGap_vertex_maximizes (n : Nat) (g : Fin n → Rat) (p : Simplex n)
    (iStar : Fin n) (hmin : ∀ j : Fin n, g iStar ≤ g j) (q : Simplex n) :
    fwGap n g p q ≤ fwGap n g p (simplexVertex n iStar) := by
  unfold fwGap
  rw [dot_sub_right, dot_sub_right]
  have hv : dot n g (simplexVertex n iStar).val = g iStar := by
    unfold dot simplexVertex
    have hrew : fsum n (fun j => g j * (if j = iStar then (1 : Rat) else 0)) =
                fsum n (fun j => if j = iStar then g iStar else 0) := by
      apply fsum_congr; intro j; split
      · rename_i h; subst h; grind
      · grind
    rw [hrew, fsum_ite_eq]
  have hq : g iStar ≤ dot n g q.val := by
    have h1 : g iStar = fsum n (fun j => g iStar * q.val j) := by
      rw [fsum_mul_left, q.sum_eq_one]; grind
    rw [h1]; unfold dot
    apply fsum_le; intro j
    have := Rat.mul_nonneg (q.nonneg j) (show 0 ≤ g j - g iStar by have := hmin j; grind)
    grind
  rw [hv]; grind

/-- The canonical Frank-Wolfe step size `γ = G / (4 L₁)` automatically lies in `[0, 1]`
whenever `0 ≤ G` (because `G ≤ ‖∇Φ‖_* · ‖p - s‖₁ ≤ 2 ≤ 4 L₁`). -/
theorem fwStepSize_bounds {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p s : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (heta : 0 < eta)
    (hG_nn : 0 ≤ fwGap n tr.gradPhi p s) :
    0 ≤ fwGap n tr.gradPhi p s / (4 * L1_smooth n eta) ∧
    fwGap n tr.gradPhi p s / (4 * L1_smooth n eta) ≤ 1 := by
  let L1 := L1_smooth n eta
  let G := fwGap n tr.gradPhi p s
  have hL1 : (1 / 2 : Rat) ≤ L1 := L1_smooth_ge_half n eta heta
  have hG_le2 : G ≤ 2 := by
    have hd0 := simplex_diff_sum_zero n s p
    have htb := tr.smoothed_grad_tangent_bound hA0 hA1 (fun i => p.val i - s.val i) hd0
    have hl1 := simplex_diff_l1_le_two n s p
    exact Rat.le_trans (rat_le_abs _) (Rat.le_trans htb hl1)
  constructor
  · exact rat_div_nonneg hG_nn (by grind)
  · have hdiff : 0 ≤ (4 * L1 - G) / (4 * L1) := rat_div_nonneg (by grind) (by grind)
    have hrew : (4 * L1 - G) / (4 * L1) = 1 - G / (4 * L1) := by
      have hne : 4 * L1 ≠ 0 := by grind
      grind
    rw [hrew] at hdiff; grind

/-- One grid-rounded Frank-Wolfe step `roundSimplex_gridN((1 - γ) p + γ s)`. -/
def fwRoundedNext {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p s : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (heta : 0 < eta)
    (hG_nn : 0 ≤ fwGap n tr.gradPhi p s)
    (gridN : Nat) (hgridN : 0 < gridN) : Simplex n :=
  let hb := fwStepSize_bounds tr hA0 hA1 heta hG_nn
  roundSimplex n gridN hgridN
    (simplexMix n (fwGap n tr.gradPhi p s / (4 * L1_smooth n eta)) hb.1 hb.2 p s)

/-- Exact-rational single-step descent for grid-rounded Frank-Wolfe:
for step size `γ = G / (4 L₁)` (automatically in `[0, 1]` since `G ≤ 2 ≤ 4 L₁`),
rounding `z = (1 - γ) p + γ s` to the `1/gridN` simplex grid yields
`Φ(p₂) - Φ(p₁) ≤ -G² / (8 L₁) + ε_R (2 + (L₁ / 2) ε_R)` where `ε_R = n / gridN`. -/
theorem fw_rounded_step_bound {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p1 p2 s : Simplex n}
    (tr1 : PiecewiseAffineTraj n N prof A eta p1)
    (tr2 : PiecewiseAffineTraj n N prof A eta p2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta)
    (hG_nn : 0 ≤ fwGap n tr1.gradPhi p1 s)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hp2 : ∀ i, p2.val i = (fwRoundedNext tr1 hA0 hA1 heta hG_nn gridN hgridN).val i) :
    tr2.phiSmooth - tr1.phiSmooth ≤
      -(fwGap n tr1.gradPhi p1 s * fwGap n tr1.gradPhi p1 s) / (8 * L1_smooth n eta) +
      ((n : Rat) / (gridN : Rat)) * (2 + (L1_smooth n eta / 2) * ((n : Rat) / (gridN : Rat))) := by
  let L1 := L1_smooth n eta
  let G := fwGap n tr1.gradPhi p1 s
  let gamma := G / (4 * L1)
  let epsR : Rat := (n : Rat) / (gridN : Rat)
  have hL1 : (1 / 2 : Rat) ≤ L1 := L1_smooth_ge_half n eta heta
  have hG_le2 : G ≤ 2 := by
    have hd0 := simplex_diff_sum_zero n s p1
    have htb := tr1.smoothed_grad_tangent_bound hA0 hA1 (fun i => p1.val i - s.val i) hd0
    have hl1 := simplex_diff_l1_le_two n s p1
    exact Rat.le_trans (rat_le_abs _) (Rat.le_trans htb hl1)
  have hgb := fwStepSize_bounds tr1 hA0 hA1 heta hG_nn
  have hgamma0 : 0 ≤ gamma := hgb.1
  have hgamma1 : gamma ≤ 1 := hgb.2
  let z := simplexMix n gamma hgamma0 hgamma1 p1 s
  let d : Fin n → Rat := fun i => p2.val i - p1.val i
  let e : Fin n → Rat := fun i => p2.val i - z.val i
  have hsm := PiecewiseAffineTraj.smoothed_potential_l1_smooth tr1 tr2 hA0 hA1 heta
  have he_l1 : l1Norm n e ≤ epsR := by
    have hrew : l1Norm n e = l1Norm n (fun i => (roundSimplex n gridN hgridN z).val i - z.val i) := by
      unfold l1Norm; apply fsum_congr; intro i; dsimp only [e]; rw [hp2 i]; rfl
    rw [hrew]
    exact roundSimplex_l1_le n gridN hgridN z
  have hepsR_nn : 0 ≤ epsR := Rat.le_trans (l1Norm_nonneg n e) he_l1
  have hd_decomp : ∀ i, d i = gamma * (s.val i - p1.val i) + e i := by
    intro i; dsimp only [d, e, z, simplexMix]; grind
  have hdot_le : dot n tr1.gradPhi d ≤ -gamma * G + epsR := by
    have hsplit : dot n tr1.gradPhi d =
        gamma * dot n tr1.gradPhi (fun i => s.val i - p1.val i) + dot n tr1.gradPhi e := by
      unfold dot
      rw [← fsum_mul_left, ← fsum_add]
      apply fsum_congr; intro i; rw [hd_decomp i]; grind
    have hflip : dot n tr1.gradPhi (fun i => s.val i - p1.val i) = -G := by
      unfold G fwGap dot; rw [← fsum_neg]; apply fsum_congr; intro i; grind
    have he0 : fsum n e = 0 := simplex_diff_sum_zero n z p2
    have het := tr1.smoothed_grad_tangent_bound hA0 hA1 e he0
    have he_dot : dot n tr1.gradPhi e ≤ epsR :=
      Rat.le_trans (rat_le_abs _) (Rat.le_trans het he_l1)
    rw [hsplit, hflip]
    grind
  have hl1_d : l1Norm n d ≤ 2 * gamma + epsR := by
    have h1 : l1Norm n d ≤ gamma * l1Norm n (fun i => s.val i - p1.val i) + l1Norm n e := by
      unfold l1Norm
      rw [← fsum_mul_left, ← fsum_add]
      apply fsum_le; intro i
      rw [hd_decomp i]
      have htri := rat_abs_add_le (gamma * (s.val i - p1.val i)) (e i)
      rw [rat_abs_mul_nonneg hgamma0] at htri; exact htri
    have hsp := simplex_diff_l1_le_two n p1 s
    have hmul2 := Rat.mul_nonneg hgamma0 (show 0 ≤ 2 - l1Norm n (fun i => s.val i - p1.val i) by grind)
    grind
  have hl1_sq : l1Norm n d * l1Norm n d ≤ (2 * gamma + epsR) * (2 * gamma + epsR) := by
    have hnn := l1Norm_nonneg n d
    have hdiff := Rat.mul_nonneg (show 0 ≤ (2 * gamma + epsR) - l1Norm n d by grind)
                                 (show 0 ≤ (2 * gamma + epsR) + l1Norm n d by grind)
    grind
  have hquad_le : (L1 / 2) * (l1Norm n d * l1Norm n d) ≤
      (L1 / 2) * ((2 * gamma + epsR) * (2 * gamma + epsR)) := by
    have := Rat.mul_nonneg (show 0 ≤ L1 / 2 by grind)
      (show 0 ≤ (2 * gamma + epsR) * (2 * gamma + epsR) - l1Norm n d * l1Norm n d by grind)
    grind
  have hmain_id : -gamma * G + 2 * L1 * (gamma * gamma) = -(G * G) / (8 * L1) := by
    dsimp only [gamma]
    have hne : L1 ≠ 0 := by grind
    grind
  have hcross : 2 * L1 * gamma * epsR ≤ epsR := by
    have h2Lg : 2 * L1 * gamma = G / 2 := by
      dsimp only [gamma]
      have hne : L1 ≠ 0 := by grind
      grind
    rw [h2Lg]
    have := Rat.mul_nonneg hepsR_nn (show 0 ≤ 1 - G / 2 by grind)
    grind
  have hexp : (L1 / 2) * ((2 * gamma + epsR) * (2 * gamma + epsR)) =
      2 * L1 * (gamma * gamma) + 2 * L1 * gamma * epsR + (L1 / 2) * (epsR * epsR) := by grind
  have hL1_eq : (eta * (n : Rat) / 4 + 1 / 2) / 2 = L1 / 2 := rfl
  change tr2.phiSmooth - tr1.phiSmooth ≤ -(G * G) / (8 * L1) + epsR * (2 + (L1 / 2) * epsR)
  have hsm' : tr2.phiSmooth - tr1.phiSmooth ≤ dot n tr1.gradPhi d + (L1 / 2) * (l1Norm n d * l1Norm n d) := by
    dsimp only at hsm
    rw [hL1_eq] at hsm
    have htr : ∀ a b c : Rat, a - b ≤ c → a ≤ b + c := fun _ _ _ h => by grind
    exact htr _ _ _ hsm
  grind

/-- Sufficient grid resolution `n / gridN ≤ δ² / (48 L₁)` guarantees strict per-step descent
`Φ(p₂) - Φ(p₁) ≤ -δ² / (16 L₁)` whenever the Frank-Wolfe gap satisfies `G ≥ δ`. -/
theorem fw_rounded_step_descent {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p1 p2 s : Simplex n}
    (tr1 : PiecewiseAffineTraj n N prof A eta p1)
    (tr2 : PiecewiseAffineTraj n N prof A eta p2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta)
    (delta : Rat) (hdelta : 0 < delta)
    (hG : delta ≤ fwGap n tr1.gradPhi p1 s)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta))
    (hp2 : ∀ i, p2.val i = (fwRoundedNext tr1 hA0 hA1 heta (by grind : 0 ≤ fwGap n tr1.gradPhi p1 s) gridN hgridN).val i) :
    tr2.phiSmooth - tr1.phiSmooth ≤ -(delta * delta) / (16 * L1_smooth n eta) := by
  let L1 := L1_smooth n eta
  let G := fwGap n tr1.gradPhi p1 s
  let epsR : Rat := (n : Rat) / (gridN : Rat)
  have hL1 : (1 / 2 : Rat) ≤ L1 := L1_smooth_ge_half n eta heta
  have hG_nn : 0 ≤ G := by grind
  have hb := fw_rounded_step_bound tr1 tr2 hA0 hA1 heta hG_nn gridN hgridN hp2
  have hG_le2 : G ≤ 2 := by
    have hd0 := simplex_diff_sum_zero n s p1
    have htb := tr1.smoothed_grad_tangent_bound hA0 hA1 (fun i => p1.val i - s.val i) hd0
    have hl1 := simplex_diff_l1_le_two n s p1
    exact Rat.le_trans (rat_le_abs _) (Rat.le_trans htb hl1)
  have hdelta_le2 : delta ≤ 2 := Rat.le_trans hG hG_le2
  have hd_sq_le_G_sq : delta * delta ≤ G * G := by
    have := Rat.mul_nonneg (show 0 ≤ G - delta by grind) (show 0 ≤ G + delta by grind)
    grind
  have hdd_le4 : delta * delta ≤ 4 := by
    have := Rat.mul_nonneg (show 0 ≤ 2 - delta by grind) (show 0 ≤ 2 + delta by grind)
    grind
  have hepsR_nn : 0 ≤ epsR := by
    have hn : (0 : Rat) ≤ (n : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg n)
    have hg : (0 : Rat) < (gridN : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hgridN)
    exact rat_div_nonneg hn hg
  have hL1_epsR : (L1 / 2) * epsR ≤ 1 := by
    have h1 : (L1 / 2) * epsR ≤ (L1 / 2) * ((delta * delta) / (48 * L1)) := by
      have := Rat.mul_nonneg (show 0 ≤ L1 / 2 by grind)
        (show 0 ≤ (delta * delta) / (48 * L1) - epsR by grind)
      grind
    have h2 : (L1 / 2) * ((delta * delta) / (48 * L1)) = (delta * delta) / 96 := by
      have hne : L1 ≠ 0 := by grind
      grind
    rw [h2] at h1; grind
  have herr_le : epsR * (2 + (L1 / 2) * epsR) ≤ (delta * delta) / (16 * L1) := by
    have h1 : epsR * (2 + (L1 / 2) * epsR) ≤ epsR * 3 := by
      have := Rat.mul_nonneg hepsR_nn (show 0 ≤ 3 - (2 + (L1 / 2) * epsR) by grind)
      grind
    have h2 : epsR * 3 ≤ ((delta * delta) / (48 * L1)) * 3 := by
      have := Rat.mul_nonneg (show (0 : Rat) ≤ 3 by grind)
        (show 0 ≤ (delta * delta) / (48 * L1) - epsR by grind)
      grind
    have h3 : ((delta * delta) / (48 * L1)) * 3 = (delta * delta) / (16 * L1) := by
      have hne : L1 ≠ 0 := by grind
      grind
    rw [h3] at h2; exact Rat.le_trans h1 h2
  have hmain_le : -(G * G) / (8 * L1) ≤ -(delta * delta) / (8 * L1) := by
    have hpos : 0 < 8 * L1 := by grind
    have h1 := rat_div_nonneg (show 0 ≤ G * G - delta * delta by grind) hpos
    have h2 : (G * G - delta * delta) / (8 * L1) = -(delta * delta) / (8 * L1) - (-(G * G) / (8 * L1)) := by
      have hne : 8 * L1 ≠ 0 := by grind
      grind
    rw [h2] at h1; grind
  have hcomb : -(delta * delta) / (8 * L1) + (delta * delta) / (16 * L1) =
      -(delta * delta) / (16 * L1) := by
    have hne : L1 ≠ 0 := by grind
    grind
  change tr2.phiSmooth - tr1.phiSmooth ≤ -(delta * delta) / (16 * L1)
  have hb' : tr2.phiSmooth - tr1.phiSmooth ≤ -(G * G) / (8 * L1) + epsR * (2 + (L1 / 2) * epsR) := hb
  grind

/-- Constructive finite dichotomy for a decidable predicate on `{0, ..., T-1}`. -/
theorem exists_lt_or_forall_ge (P : Nat → Prop) [DecidablePred P] :
    ∀ T : Nat, (∃ t, t < T ∧ ¬ P t) ∨ (∀ t, t < T → P t)
  | 0 => Or.inr (fun _ ht => absurd ht (Nat.not_lt_zero _))
  | k + 1 =>
      match exists_lt_or_forall_ge P k with
      | Or.inl ⟨t, ht, hnp⟩ => Or.inl ⟨t, Nat.lt_succ_of_lt ht, hnp⟩
      | Or.inr hall =>
          if hk : P k then
            Or.inr (fun t ht => by
              by_cases hlt : t < k
              · exact hall t hlt
              · have : t = k := by omega
                rw [this]; exact hk)
          else
            Or.inl ⟨k, Nat.lt_succ_self k, hk⟩

/-- Telescoping potential drop over `k` consecutive high-gap iterations. -/
theorem fw_telescope_drop {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat}
    (pSeq : Nat → Simplex n)
    (trSeq : ∀ t, PiecewiseAffineTraj n N prof A eta (pSeq t))
    (sSeq : Nat → Simplex n)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta) (delta : Rat) (hdelta : 0 < delta)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta))
    (hstep : ∀ t, (hgt : delta ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)) →
      ∀ i, (pSeq (t + 1)).val i = (fwRoundedNext (trSeq t) hA0 hA1 heta
        (by grind : 0 ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)) gridN hgridN).val i) :
    ∀ k : Nat, (∀ t, t < k → delta ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)) →
      (trSeq k).phiSmooth ≤
        (trSeq 0).phiSmooth - (k : Rat) * ((delta * delta) / (16 * L1_smooth n eta))
  | 0, _ => by grind
  | k + 1, hall => by
      have hprev := fw_telescope_drop pSeq trSeq sSeq hA0 hA1 heta delta hdelta gridN hgridN hgrid hstep k
        (fun t ht => hall t (Nat.lt_succ_of_lt ht))
      have hk := hall k (Nat.lt_succ_self k)
      have hdec := fw_rounded_step_descent (trSeq k) (trSeq (k + 1)) hA0 hA1 heta delta hdelta hk
        gridN hgridN hgrid (hstep k hk)
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
        rw [← Rat.intCast_natCast, ← Rat.intCast_natCast, Int.natCast_add, Rat.intCast_add]; grind
      rw [hcast]
      grind

/-- **Polynomial-time iteration bound for grid-rounded `ℓ₂`-smoothed Frank-Wolfe**:
for any exact-rational trajectory sequence obeying the rounded Frank-Wolfe update with grid
denominator `gridN ≥ 48 n L₁ / δ² = O(n² / δ³)` and any horizon
`T > (16 L₁)(3/2 + 1/(2η)) / δ² = O(n / δ³)` (for `η = Θ(1/δ)`),
there exists an iterate `t < T` with Frank-Wolfe gap `< δ`. -/
theorem smoothed_fw_poly_termination {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat}
    (pSeq : Nat → Simplex n)
    (trSeq : ∀ t, PiecewiseAffineTraj n N prof A eta (pSeq t))
    (sSeq : Nat → Simplex n)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta) (delta : Rat) (hdelta : 0 < delta)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta))
    (hstep : ∀ t, (hgt : delta ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)) →
      ∀ i, (pSeq (t + 1)).val i = (fwRoundedNext (trSeq t) hA0 hA1 heta
        (by grind : 0 ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)) gridN hgridN).val i)
    (T : Nat)
    (hT : (16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta) < (T : Rat)) :
    ∃ t, t < T ∧ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t) < delta := by
  let P : Nat → Prop := fun t => delta ≤ fwGap n (trSeq t).gradPhi (pSeq t) (sSeq t)
  cases exists_lt_or_forall_ge P T with
  | inl h =>
      obtain ⟨t, ht, hnp⟩ := h
      exact ⟨t, ht, by dsimp only [P] at hnp; grind⟩
  | inr hall =>
      have hdrop := fw_telescope_drop pSeq trSeq sSeq hA0 hA1 heta delta hdelta gridN hgridN hgrid hstep T hall
      have hb0 := (trSeq 0).smoothed_potential_bounds hA0 hA1 heta
      have hbT := (trSeq T).smoothed_potential_bounds hA0 hA1 heta
      have hstep_pos : 0 < (delta * delta) / (16 * L1_smooth n eta) := by
        have hL1 := L1_smooth_ge_half n eta heta
        have hdd : 0 < delta * delta := rat_mul_pos hdelta hdelta
        exact rat_div_pos hdd (by grind)
      have hbound_T : (T : Rat) * ((delta * delta) / (16 * L1_smooth n eta)) ≤
          3 / 2 + 1 / (2 * eta) := by
        have h1 : (trSeq T).phiSmooth ≤ 1 / 2 - (T : Rat) * ((delta * delta) / (16 * L1_smooth n eta)) := by
          grind
        have h2 : -1 - 1 / (2 * eta) ≤ (trSeq T).phiSmooth := hbT.1
        grind
      have hcontr : 3 / 2 + 1 / (2 * eta) <
          (T : Rat) * ((delta * delta) / (16 * L1_smooth n eta)) := by
        have hmul := rat_mul_pos
          (show 0 < (T : Rat) - (16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta) by grind)
          hstep_pos
        have hL1 := L1_smooth_ge_half n eta heta
        have hneL : 16 * L1_smooth n eta ≠ 0 := by grind
        have hned : delta * delta ≠ 0 := by
          have := rat_mul_pos hdelta hdelta; grind
        have hid : ((16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta)) *
            ((delta * delta) / (16 * L1_smooth n eta)) = 3 / 2 + 1 / (2 * eta) := by
          grind
        have hexp : ((T : Rat) - (16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta)) *
            ((delta * delta) / (16 * L1_smooth n eta)) =
            (T : Rat) * ((delta * delta) / (16 * L1_smooth n eta)) - (3 / 2 + 1 / (2 * eta)) := by
          have h1 : ((T : Rat) - (16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta)) *
              ((delta * delta) / (16 * L1_smooth n eta)) =
              (T : Rat) * ((delta * delta) / (16 * L1_smooth n eta)) -
              ((16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta)) *
              ((delta * delta) / (16 * L1_smooth n eta)) := by grind
          rw [h1, hid]
        rw [hexp] at hmul; grind
      exact absurd hbound_T (by grind)

/-! ### Section 5: Exact Bilinear Kernel Expansion & End-to-End Regret Closure -/

/-- Exact maximum coordinate of a nonempty finite rational vector. -/
def maxVec : ∀ (n : Nat), 0 < n → (Fin n → Rat) → Rat
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, v => v ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, v =>
      let prev := maxVec (m + 1) (Nat.succ_pos m) (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      let last := v ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      if prev ≤ last then last else prev

theorem le_maxVec : ∀ (n : Nat) (hn : 0 < n) (v : Fin n → Rat) (i : Fin n),
    v i ≤ maxVec n hn v
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, v, i => by
      have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [this]; unfold maxVec; grind
  | m + 2, _, v, i => by
      unfold maxVec
      by_cases hi : i.val < m + 1
      · have hp := le_maxVec (m + 1) (Nat.succ_pos m) (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨i.val, hi⟩
        dsimp only; split <;> grind
      · have heq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
          Fin.ext (show i.val = m + 1 by have := i.isLt; omega)
        rw [heq]; dsimp only; split <;> grind

theorem maxVec_le : ∀ (n : Nat) (hn : 0 < n) (v : Fin n → Rat) (B : Rat),
    (∀ i : Fin n, v i ≤ B) → maxVec n hn v ≤ B
  | 0, hn, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, v, B, h => by unfold maxVec; exact h ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, v, B, h => by
      unfold maxVec
      have hp := maxVec_le (m + 1) (Nat.succ_pos m)
        (fun k => v ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) B (fun k => h ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      have hl := h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      dsimp only; split <;> grind

/-- Exact symmetric unilateral regret `Reg(p) = max_i (Ap)_i - p^T A p`. -/
def symRegret (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (p : Simplex n) : Rat :=
  maxVec n hn (matVec n A p.val) - bilin n A p.val p.val

theorem symRegret_le_one_sub_quad {n : Nat} (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) (q : Simplex n) :
    symRegret n hn A q ≤ 1 - bilin n A q.val q.val := by
  unfold symRegret
  have hm := maxVec_le n hn (matVec n A q.val) 1 (fun i => (matVec_simplex_bounds n A hA0 hA1 q i).2)
  grind

namespace PiecewiseAffineTraj

variable {n N : Nat} {prof : SplineProfile N} {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}

/-- **Exact-IBP regret reduction at a small-FW-gap point**:
combining exact polynomial IBP (`smoothed_ibp_exact`), smoothed Euler (`smoothed_euler_ge`),
and the `t = 0` smoothing gap (`1/(2η)`) yields
`Reg(p) ≤ ⟨gSmooth, qSurvival⟩ + fwGap(p, qSurvival) + 1 / (2η)`
with **zero** IBP defect and **zero** Clarke subdifferential hypothesis. -/
theorem smoothed_regret_le_grad_q (tr : PiecewiseAffineTraj n N prof A eta p)
    (hn : 0 < n) (heta : 0 < eta) :
    symRegret n hn A p ≤
      dot n tr.gSmooth tr.qSurvival.val +
      fwGap n tr.gradPhi p tr.qSurvival + 1 / (2 * eta) := by
  have hM0 : maxVec n hn (matVec n A p.val) - 1 / (2 * eta) ≤ tr.M0 := by
    have hopt0 : IsSmoothedOpt n eta (rotMatVec n A 0 p.val) tr.uStart := by
      unfold uStart
      have h := tr.hopt0 ⟨0, prof.hN⟩
      rw [prof.ha_start] at h
      exact h
    have hrot0 : ∀ i, rotMatVec n A 0 p.val i = matVec n A p.val i := by
      intro i; unfold rotMatVec; grind
    have hle : ∀ i : Fin n, matVec n A p.val i ≤ tr.M0 + 1 / (2 * eta) := by
      intro i
      have hs := smoothed_support_ge_hard_sub n eta heta (rotMatVec n A 0 p.val) tr.uStart hopt0
        (simplexVertex n i)
      have hdot : dot n (rotMatVec n A 0 p.val) (simplexVertex n i).val = matVec n A p.val i := by
        unfold dot simplexVertex
        have hrew : fsum n (fun j => rotMatVec n A 0 p.val j * (if j = i then (1 : Rat) else 0)) =
                    fsum n (fun j => if j = i then matVec n A p.val i else 0) := by
          apply fsum_congr; intro j; split
          · rename_i h; subst h; rw [hrot0]; grind
          · grind
        rw [hrew, fsum_ite_eq]
      rw [dot_comm] at hs
      rw [hdot] at hs
      unfold M0
      grind
    have hm := maxVec_le n hn (matVec n A p.val) (tr.M0 + 1 / (2 * eta)) hle
    grind
  have hibp := tr.smoothed_ibp_exact
  have heuler := tr.smoothed_euler_ge heta
  have hsym := bilin_symPart_diag n A p.val
  have hgap :
      fwGap n tr.gradPhi p tr.qSurvival =
      dot n tr.gSmooth p.val - dot n tr.gSmooth tr.qSurvival.val -
      bilin n A p.val p.val + dot n (matVec n (symPart n A) p.val) tr.qSurvival.val := by
    unfold fwGap gradPhi
    rw [dot_sub_left, dot_sub_right, dot_sub_right]
    have hdiag : dot n (matVec n (symPart n A) p.val) p.val = bilin n (symPart n A) p.val p.val := by
      rw [dot_comm]; rfl
    rw [hdiag, hsym]
    grind
  unfold symRegret
  grind

/-- The endpoint boundary atom `P_end · R_1^T u(1) = -P_end · A u(1)` has nonpositive inner product
with every `q ∈ Δ_n` whenever `A ≥ 0` and `P_end ≥ 0`. -/
theorem atom_grad_dot_nonpos (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) (q : Simplex n) :
    dot n tr.gAtom q.val ≤ 0 := by
  have hrew : dot n tr.gAtom q.val = -prof.P_end * bilin n A q.val tr.uEnd.val := by
    unfold dot gAtom bilin
    have h1 : fsum n (fun i => prof.P_end * rotMatTVec n A 1 tr.uEnd.val i * q.val i) =
              (-prof.P_end) * fsum n (fun i => q.val i * matVec n A tr.uEnd.val i) := by
      rw [← fsum_mul_left]
      apply fsum_congr; intro i
      unfold rotMatTVec
      grind
    exact h1
  have hbilin_nn : 0 ≤ bilin n A q.val tr.uEnd.val := by
    unfold bilin dot
    apply fsum_nonneg; intro i
    have hmv : 0 ≤ matVec n A tr.uEnd.val i := by
      unfold matVec; apply fsum_nonneg; intro j
      exact Rat.mul_nonneg (hA0 i j) (tr.uEnd.nonneg j)
    exact Rat.mul_nonneg (q.nonneg i) hmv
  rw [hrew]
  have := Rat.mul_nonneg prof.hP_end_nn hbilin_nn
  grind

/-- Dropping the nonpositive endpoint atom gives `⟨gSmooth, qSurvival⟩ ≤ ⟨gInt, qSurvival⟩`. -/
theorem grad_dot_q_le_gInt (tr : PiecewiseAffineTraj n N prof A eta p)
    (hA0 : ∀ i j, 0 ≤ A i j) :
    dot n tr.gSmooth tr.qSurvival.val ≤ dot n tr.gInt tr.qSurvival.val := by
  have hsplit : dot n tr.gSmooth tr.qSurvival.val =
      dot n tr.gInt tr.qSurvival.val + dot n tr.gAtom tr.qSurvival.val :=
    dot_add_left n tr.gInt tr.gAtom tr.qSurvival.val
  have ha := tr.atom_grad_dot_nonpos hA0 tr.qSurvival
  grind

end PiecewiseAffineTraj

/-- Simpson node `ξ_a ∈ {0, h/2, h}` on a spline cell. -/
def quadPt (c : SplineCell) (a : Fin 3) : Rat :=
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => c.h / 2
  | ⟨2, _⟩ => c.h

/-- Simpson weight `ω_a ∈ {h/6, 4h/6, h/6}` on a spline cell. -/
def quadWt (c : SplineCell) (a : Fin 3) : Rat :=
  match a with
  | ⟨0, _⟩ => c.h / 6
  | ⟨1, _⟩ => 4 * c.h / 6
  | ⟨2, _⟩ => c.h / 6

theorem quadWt_nonneg (c : SplineCell) (a : Fin 3) : 0 ≤ quadWt c a := by
  have hh := c.h_nonneg
  match a with
  | ⟨0, _⟩ => unfold quadWt; grind
  | ⟨1, _⟩ => unfold quadWt; grind
  | ⟨2, _⟩ => unfold quadWt; grind

theorem simpson_eq_fsum3 (c : SplineCell) (F : Rat → Rat) :
    simpson c.h F = fsum 3 (fun a => quadWt c a * F (quadPt c a)) := by
  simp only [simpson, fsum, quadWt, quadPt, Fin.castSucc, Fin.last]
  grind

/-- Exact pointwise scalar kernel `K_P(s, t) = 2 w(s)(1 - s) P(t) - 2 P(s) w(t) t`
evaluated on cells `(ck, cl)` at local offsets `(ξ, ζ)`. -/
def kernelVal (ck cl : SplineCell) (xi zeta : Rat) : Rat :=
  2 * ck.w xi * (1 - (ck.a + xi)) * cl.P zeta -
  2 * ck.P xi * cl.w zeta * (cl.a + zeta)

/-- At every Simpson quadrature node `(k, a)`, `tr.uAt k (quadPt c a)` is in `Δ_n`. -/
def PiecewiseAffineTraj.uQuad {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (a : Fin 3) : Simplex n :=
  match a with
  | ⟨0, _⟩ => tr.uL k
  | ⟨1, _⟩ => tr.uMid k
  | ⟨2, _⟩ => tr.uR k

theorem PiecewiseAffineTraj.uAt_quadPt {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p) (k : Fin N) (a : Fin 3) :
    tr.uAt k (quadPt (prof.cells k) a) = (tr.uQuad k a).val := by
  match a with
  | ⟨0, _⟩ => exact funext (tr.uAt_zero k)
  | ⟨1, _⟩ => exact funext (tr.uAt_mid k)
  | ⟨2, _⟩ => exact funext (tr.uAt_end k)

/-- **Exact tensor-Simpson bilinear kernel identity**:
`⟨gInt, qSurvival⟩` equals the exact 3×3-per-cell tensor-Simpson sum of
`K_P(s, t) · (u(s)^T A u(t))` (which is exact for the continuous double integral
because each cell integrand has degree `≤ 3` in `s` and degree `≤ 3` in `t`). -/
theorem PiecewiseAffineTraj.smoothed_bilinear_kernel_exact {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p) :
    dot n tr.gInt tr.qSurvival.val =
      fsum N (fun k => fsum N (fun l =>
        fsum 3 (fun a => fsum 3 (fun b =>
          quadWt (prof.cells k) a * quadWt (prof.cells l) b *
          kernelVal (prof.cells k) (prof.cells l) (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) := by
  let gI : Fin n → Rat := fun i =>
    fsum N (fun k => fsum 3 (fun a =>
      quadWt (prof.cells k) a * (prof.cells k).w (quadPt (prof.cells k) a) *
      ((1 - ((prof.cells k).a + quadPt (prof.cells k) a)) * matTVec n A (tr.uQuad k a).val i -
       ((prof.cells k).a + quadPt (prof.cells k) a) * matVec n A (tr.uQuad k a).val i)))
  let qS : Fin n → Rat := fun i =>
    fsum N (fun l => fsum 3 (fun b =>
      quadWt (prof.cells l) b * (2 * (prof.cells l).P (quadPt (prof.cells l) b)) *
      (tr.uQuad l b).val i))
  have hg_eq : tr.gInt = gI := by
    funext i; unfold PiecewiseAffineTraj.gInt gI
    apply fsum_congr; intro k
    rw [simpson_eq_fsum3]
    apply fsum_congr; intro a
    rw [tr.uAt_quadPt k a]; unfold rotMatTVec; grind
  have hq_eq : tr.qSurvival.val = qS := by
    funext i; unfold PiecewiseAffineTraj.qSurvival qS
    apply fsum_congr; intro l
    rw [simpson_eq_fsum3]
    apply fsum_congr; intro b
    rw [tr.uAt_quadPt l b]; grind
  rw [hg_eq, hq_eq]
  have hexp : dot n gI qS =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          (1 - ((prof.cells k).a + quadPt (prof.cells k) a)) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val -
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          ((prof.cells k).a + quadPt (prof.cells k) a) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad l b).val (tr.uQuad k a).val)))) := by
    unfold dot gI qS
    have hpull : ∀ i : Fin n,
        (fsum N (fun k => fsum 3 (fun a =>
          quadWt (prof.cells k) a * (prof.cells k).w (quadPt (prof.cells k) a) *
          ((1 - ((prof.cells k).a + quadPt (prof.cells k) a)) * matTVec n A (tr.uQuad k a).val i -
           ((prof.cells k).a + quadPt (prof.cells k) a) * matVec n A (tr.uQuad k a).val i)))) *
        (fsum N (fun l => fsum 3 (fun b =>
          quadWt (prof.cells l) b * (2 * (prof.cells l).P (quadPt (prof.cells l) b)) *
          (tr.uQuad l b).val i))) =
        fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
          (quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
              (1 - ((prof.cells k).a + quadPt (prof.cells k) a)) *
              (prof.cells l).P (quadPt (prof.cells l) b))) *
            (matTVec n A (tr.uQuad k a).val i * (tr.uQuad l b).val i) -
          (quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
              ((prof.cells k).a + quadPt (prof.cells k) a) *
              (prof.cells l).P (quadPt (prof.cells l) b))) *
            (matVec n A (tr.uQuad k a).val i * (tr.uQuad l b).val i))))) := by
      intro i
      rw [← fsum_mul_right]
      apply fsum_congr; intro k
      rw [← fsum_mul_left]
      apply fsum_congr; intro l
      rw [← fsum_mul_right]
      apply fsum_congr; intro a
      rw [← fsum_mul_left]
      apply fsum_congr; intro b
      grind
    rw [fsum_congr n _ _ hpull]
    rw [fsum_swap n N]
    apply fsum_congr; intro k
    rw [fsum_swap n N]
    apply fsum_congr; intro l
    rw [fsum_swap n 3]
    apply fsum_congr; intro a
    rw [fsum_swap n 3]
    apply fsum_congr; intro b
    rw [fsum_sub, fsum_mul_left, fsum_mul_left]
    have h1 : fsum n (fun i => matTVec n A (tr.uQuad k a).val i * (tr.uQuad l b).val i) =
              bilin n A (tr.uQuad k a).val (tr.uQuad l b).val :=
      dot_matTVec n A (tr.uQuad k a).val (tr.uQuad l b).val
    have h2 : fsum n (fun i => matVec n A (tr.uQuad k a).val i * (tr.uQuad l b).val i) =
              bilin n A (tr.uQuad l b).val (tr.uQuad k a).val := by
      exact dot_comm n (matVec n A (tr.uQuad k a).val) (tr.uQuad l b).val
    rw [h1, h2]
  rw [hexp]
  -- Split into positive and negative parts, then swap (k,a) ↔ (l,b) in the second sum
  have hsplit :
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          (1 - ((prof.cells k).a + quadPt (prof.cells k) a)) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val -
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          ((prof.cells k).a + quadPt (prof.cells k) a) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad l b).val (tr.uQuad k a).val)))) =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          (1 - ((prof.cells k).a + quadPt (prof.cells k) a)) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) -
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          ((prof.cells k).a + quadPt (prof.cells k) a) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad l b).val (tr.uQuad k a).val)))) := by
    rw [← fsum_sub]
    apply fsum_congr; intro k
    rw [← fsum_sub]
    apply fsum_congr; intro l
    rw [← fsum_sub]
    apply fsum_congr; intro a
    rw [← fsum_sub]
  rw [hsplit]
  have hswap2 :
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).w (quadPt (prof.cells k) a) *
          ((prof.cells k).a + quadPt (prof.cells k) a) *
          (prof.cells l).P (quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad l b).val (tr.uQuad k a).val)))) =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (2 * (prof.cells k).P (quadPt (prof.cells k) a) *
          (prof.cells l).w (quadPt (prof.cells l) b) *
          ((prof.cells l).a + quadPt (prof.cells l) b)) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) := by
    rw [fsum_swap N N]
    apply fsum_congr; intro k
    apply fsum_congr; intro l
    rw [fsum_swap 3 3]
    apply fsum_congr; intro a
    apply fsum_congr; intro b
    grind
  rw [hswap2, ← fsum_sub]
  apply fsum_congr; intro k
  rw [← fsum_sub]
  apply fsum_congr; intro l
  rw [← fsum_sub]
  apply fsum_congr; intro a
  rw [← fsum_sub]
  apply fsum_congr; intro b
  unfold kernelVal
  grind

/-- Exact-rational auxiliary hedging strategy `q_m ∈ Δ_n` built from quadrature density `rho_m ≥ 0`
normalized by `∑_{k,a} ω_{k,a} ρ_m(k, a) = 1`. -/
def hedgingStrategy {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p)
    (rho : Fin N → Fin 3 → Rat)
    (hrho_nn : ∀ k a, 0 ≤ rho k a)
    (hrho_sum : fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a)) = 1) :
    Simplex n where
  val := fun i =>
    fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a * (tr.uQuad k a).val i))
  nonneg := fun i => by
    apply fsum_nonneg; intro k
    apply fsum_nonneg; intro a
    exact Rat.mul_nonneg (Rat.mul_nonneg (quadWt_nonneg (prof.cells k) a) (hrho_nn k a))
      ((tr.uQuad k a).nonneg i)
  sum_eq_one := by
    rw [fsum_swap n N]
    have h1 : fsum N (fun k => fsum n (fun i =>
        fsum 3 (fun a => quadWt (prof.cells k) a * rho k a * (tr.uQuad k a).val i))) =
        fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a)) := by
      apply fsum_congr; intro k
      rw [fsum_swap n 3]
      apply fsum_congr; intro a
      rw [fsum_mul_left, (tr.uQuad k a).sum_eq_one]; grind
    rw [h1, hrho_sum]

theorem bilin_hedgingStrategy {n N : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p)
    (rho : Fin N → Fin 3 → Rat)
    (hrho_nn : ∀ k a, 0 ≤ rho k a)
    (hrho_sum : fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a)) = 1) :
    let q := hedgingStrategy tr rho hrho_nn hrho_sum
    bilin n A q.val q.val =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        (rho k a * rho l b) *
        bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) := by
  intro q
  unfold bilin dot matVec q hedgingStrategy
  have hrow : ∀ i : Fin n,
      fsum n (fun j => A i j *
        fsum N (fun l => fsum 3 (fun b => quadWt (prof.cells l) b * rho l b * (tr.uQuad l b).val j))) =
      fsum N (fun l => fsum 3 (fun b =>
        quadWt (prof.cells l) b * rho l b * matVec n A (tr.uQuad l b).val i)) := by
    intro i
    have h1 : fsum n (fun j => A i j *
        fsum N (fun l => fsum 3 (fun b => quadWt (prof.cells l) b * rho l b * (tr.uQuad l b).val j))) =
        fsum n (fun j => fsum N (fun l => fsum 3 (fun b =>
          quadWt (prof.cells l) b * rho l b * (A i j * (tr.uQuad l b).val j)))) := by
      apply fsum_congr; intro j
      rw [← fsum_mul_left]
      apply fsum_congr; intro l
      rw [← fsum_mul_left]
      apply fsum_congr; intro b; grind
    rw [h1, fsum_swap n N]
    apply fsum_congr; intro l
    rw [fsum_swap n 3]
    apply fsum_congr; intro b
    rw [fsum_mul_left]; rfl
  have houter : ∀ i : Fin n,
      (fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a * (tr.uQuad k a).val i))) *
      (fsum N (fun l => fsum 3 (fun b => quadWt (prof.cells l) b * rho l b * matVec n A (tr.uQuad l b).val i))) =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        (quadWt (prof.cells k) a * quadWt (prof.cells l) b * (rho k a * rho l b)) *
        ((tr.uQuad k a).val i * matVec n A (tr.uQuad l b).val i))))) := by
    intro i
    rw [← fsum_mul_right]
    apply fsum_congr; intro k
    rw [← fsum_mul_left]
    apply fsum_congr; intro l
    rw [← fsum_mul_right]
    apply fsum_congr; intro a
    rw [← fsum_mul_left]
    apply fsum_congr; intro b; grind
  have hrew : fsum n (fun i =>
      (fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho k a * (tr.uQuad k a).val i))) *
      fsum n (fun j => A i j *
        fsum N (fun l => fsum 3 (fun b => quadWt (prof.cells l) b * rho l b * (tr.uQuad l b).val j)))) =
      fsum n (fun i => fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        (quadWt (prof.cells k) a * quadWt (prof.cells l) b * (rho k a * rho l b)) *
        ((tr.uQuad k a).val i * matVec n A (tr.uQuad l b).val i)))))) := by
    apply fsum_congr; intro i; rw [hrow i, houter i]
  rw [hrew, fsum_swap n N]
  apply fsum_congr; intro k
  rw [fsum_swap n N]
  apply fsum_congr; intro l
  rw [fsum_swap n 3]
  apply fsum_congr; intro a
  rw [fsum_swap n 3]
  apply fsum_congr; intro b
  rw [fsum_mul_left]; rfl

/-- Constructive extraction: if `r0 + ∑_m y_m r_m ≤ B` with `y_m ≥ 0`,
then either `r0 ≤ B / (1 + ∑ y_m)` or some `r_m ≤ B / (1 + ∑ y_m)`. -/
theorem exists_candidate_le_weighted_avg (K : Nat) (r0 : Rat) (r y : Fin K → Rat) (B : Rat)
    (hy : ∀ m, 0 ≤ y m)
    (hsum : r0 + fsum K (fun m => y m * r m) ≤ B) :
    r0 ≤ B / (1 + fsum K y) ∨ ∃ m : Fin K, r m ≤ B / (1 + fsum K y) := by
  let vals : Fin (K + 1) → Rat := fun idx =>
    if h : idx.val < K then r ⟨idx.val, h⟩ else r0
  obtain ⟨idxStar, hmin⟩ := exists_min_coord (K + 1) (Nat.succ_pos K) vals
  let mStar := vals idxStar
  have hm0 : mStar ≤ r0 := by
    have h := hmin ⟨K, Nat.lt_succ_self K⟩
    dsimp only [vals] at h
    simp [Nat.lt_irrefl] at h
    exact h
  have hmk : ∀ m : Fin K, mStar ≤ r m := by
    intro m
    have h := hmin ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
    dsimp only [vals] at h
    simp [m.isLt] at h
    exact h
  have hw := weighted_sum_ge_mul_min K y r mStar hy hmk
  have hY_nn : 0 ≤ fsum K y := fsum_nonneg K y hy
  have h1Y_pos : 0 < 1 + fsum K y := by grind
  have hmul_le : (1 + fsum K y) * mStar ≤ B := by grind
  have hm_le : mStar ≤ B / (1 + fsum K y) := by
    have h1 := rat_div_nonneg (show 0 ≤ B - (1 + fsum K y) * mStar by grind) h1Y_pos
    have hne : 1 + fsum K y ≠ 0 := by grind
    have h2 : (B - (1 + fsum K y) * mStar) / (1 + fsum K y) = B / (1 + fsum K y) - mStar := by grind
    rw [h2] at h1; grind
  by_cases hlt : idxStar.val < K
  · right
    refine ⟨⟨idxStar.val, hlt⟩, ?_⟩
    have heq : mStar = r ⟨idxStar.val, hlt⟩ := by
      dsimp only [mStar, vals]; simp [hlt]
    rw [← heq]; exact hm_le
  · left
    have heq : mStar = r0 := by
      dsimp only [mStar, vals]; simp [hlt]
    rw [← heq]; exact hm_le

/-- **Quadratic Bernstein upper bound on `[0, 1]²`**:
if a biquadratic polynomial `F(u, v) = ∑_{i,j < 3} c_{i,j} B_i(u) B_j(v)` has all 9 Bernstein
coefficients bounded above by `M`, then `F(u, v) ≤ M` for all `u, v ∈ [0, 1]`. -/
def bernstein2 (i : Fin 3) (u : Rat) : Rat :=
  match i with
  | ⟨0, _⟩ => (1 - u) * (1 - u)
  | ⟨1, _⟩ => 2 * u * (1 - u)
  | ⟨2, _⟩ => u * u

theorem bernstein2_nonneg (i : Fin 3) (u : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bernstein2 i u := by
  match i with
  | ⟨0, _⟩ => unfold bernstein2; exact Rat.mul_nonneg (by grind) (by grind)
  | ⟨1, _⟩ =>
      unfold bernstein2
      exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) hu0) (by grind)
  | ⟨2, _⟩ => unfold bernstein2; exact Rat.mul_nonneg hu0 hu0

theorem bernstein2_sum_one (u : Rat) : fsum 3 (fun i => bernstein2 i u) = 1 := by
  simp only [fsum, bernstein2, Fin.castSucc, Fin.last]; grind

theorem biquad_bernstein_le (c : Fin 3 → Fin 3 → Rat) (M : Rat)
    (hc : ∀ i j, c i j ≤ M) (u v : Rat)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    fsum 3 (fun i => fsum 3 (fun j => c i j * bernstein2 i u * bernstein2 j v)) ≤ M := by
  have h1 : fsum 3 (fun i => fsum 3 (fun j => c i j * bernstein2 i u * bernstein2 j v)) ≤
            fsum 3 (fun i => fsum 3 (fun j => M * bernstein2 i u * bernstein2 j v)) := by
    apply fsum_le; intro i
    apply fsum_le; intro j
    have hb := Rat.mul_nonneg (bernstein2_nonneg i u hu0 hu1) (bernstein2_nonneg j v hv0 hv1)
    have hdiff := Rat.mul_nonneg (show 0 ≤ M - c i j by have := hc i j; grind) hb
    grind
  have h2 : fsum 3 (fun i => fsum 3 (fun j => M * bernstein2 i u * bernstein2 j v)) = M := by
    have ha : ∀ i : Fin 3,
        fsum 3 (fun j => M * bernstein2 i u * bernstein2 j v) = M * bernstein2 i u := by
      intro i
      rw [fsum_mul_left, bernstein2_sum_one v]; grind
    rw [fsum_congr 3 _ _ ha, fsum_mul_left, bernstein2_sum_one u]; grind
  rw [h2] at h1; exact h1

/-- **Hedged regret closure at any small-FW-gap iterate**:
at any `p` with `fwGap(p, qSurvival) ≤ δ`, choosing the best strategy among
`{p} ∪ {q_m(tr) | m : Fin K}` attains symmetric regret at most
`(Y + I_quad + δ + 1/(2η)) / (1 + Y)`,
where `I_quad = ∑_{k,l,a,b} ω_{k,a} ω_{l,b} (K_P(k,a; l,b) - W(k,a; l,b))_+`. -/
theorem smoothed_fw_hedged_closure {n N K : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat} {p : Simplex n}
    (tr : PiecewiseAffineTraj n N prof A eta p)
    (hn : 0 < n) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta) (delta : Rat)
    (hgap : fwGap n tr.gradPhi p tr.qSurvival ≤ delta)
    (rho : Fin K → Fin N → Fin 3 → Rat)
    (hrho_nn : ∀ m k a, 0 ≤ rho m k a)
    (hrho_sum : ∀ m, fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho m k a)) = 1)
    (y : Fin K → Rat) (hy : ∀ m, 0 ≤ y m)
    (I_ub : Rat)
    (hI : fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
            quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            posPart (kernelVal (prof.cells k) (prof.cells l)
              (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) -
              fsum K (fun m => y m * rho m k a * rho m l b)))))) ≤ I_ub) :
    let Y := fsum K y
    let bound := (Y + I_ub + delta + 1 / (2 * eta)) / (1 + Y)
    symRegret n hn A p ≤ bound ∨
    ∃ m : Fin K, symRegret n hn A (hedgingStrategy tr (rho m) (hrho_nn m) (hrho_sum m)) ≤ bound := by
  intro Y bound
  let q : Fin K → Simplex n := fun m => hedgingStrategy tr (rho m) (hrho_nn m) (hrho_sum m)
  have hRp : symRegret n hn A p ≤ dot n tr.gInt tr.qSurvival.val + delta + 1 / (2 * eta) := by
    have h1 := tr.smoothed_regret_le_grad_q hn heta
    have h2 := tr.grad_dot_q_le_gInt hA0
    grind
  have hRq : fsum K (fun m => y m * symRegret n hn A (q m)) ≤
      Y - fsum K (fun m => y m * bilin n A (q m).val (q m).val) := by
    have h1 : fsum K (fun m => y m * symRegret n hn A (q m)) ≤
              fsum K (fun m => y m * (1 - bilin n A (q m).val (q m).val)) := by
      apply fsum_le; intro m
      have hr := symRegret_le_one_sub_quad hn A hA0 hA1 (q m)
      have := Rat.mul_nonneg (hy m) (show 0 ≤ (1 - bilin n A (q m).val (q m).val) - symRegret n hn A (q m) by grind)
      grind
    have h2 : fsum K (fun m => y m * (1 - bilin n A (q m).val (q m).val)) =
              Y - fsum K (fun m => y m * bilin n A (q m).val (q m).val) := by
      unfold Y; rw [← fsum_sub]
      apply fsum_congr; intro m; grind
    rw [h2] at h1; exact h1
  have hW_sum : fsum K (fun m => y m * bilin n A (q m).val (q m).val) =
      fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
        quadWt (prof.cells k) a * quadWt (prof.cells l) b *
        fsum K (fun m => y m * rho m k a * rho m l b) *
        bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) := by
    have hexp : fsum K (fun m => y m * bilin n A (q m).val (q m).val) =
        fsum K (fun m => fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
          quadWt (prof.cells k) a * quadWt (prof.cells l) b *
          (y m * rho m k a * rho m l b) *
          bilin n A (tr.uQuad k a).val (tr.uQuad l b).val))))) := by
      apply fsum_congr; intro m
      rw [bilin_hedgingStrategy tr (rho m) (hrho_nn m) (hrho_sum m), ← fsum_mul_left]
      apply fsum_congr; intro k
      rw [← fsum_mul_left]
      apply fsum_congr; intro l
      rw [← fsum_mul_left]
      apply fsum_congr; intro a
      rw [← fsum_mul_left]
      apply fsum_congr; intro b; grind
    rw [hexp, fsum_swap K N]
    apply fsum_congr; intro k
    rw [fsum_swap K N]
    apply fsum_congr; intro l
    rw [fsum_swap K 3]
    apply fsum_congr; intro a
    rw [fsum_swap K 3]
    apply fsum_congr; intro b
    rw [← fsum_mul_left, ← fsum_mul_right]
  have hdiff_le : dot n tr.gInt tr.qSurvival.val -
      fsum K (fun m => y m * bilin n A (q m).val (q m).val) ≤ I_ub := by
    rw [tr.smoothed_bilinear_kernel_exact, hW_sum, ← fsum_sub]
    have hcomb :
        fsum N (fun k =>
          fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
            quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            kernelVal (prof.cells k) (prof.cells l) (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) *
            bilin n A (tr.uQuad k a).val (tr.uQuad l b).val))) -
          fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
            quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            fsum K (fun m => y m * rho m k a * rho m l b) *
            bilin n A (tr.uQuad k a).val (tr.uQuad l b).val)))) ≤
        fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
          quadWt (prof.cells k) a * quadWt (prof.cells l) b *
          posPart (kernelVal (prof.cells k) (prof.cells l)
            (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) -
            fsum K (fun m => y m * rho m k a * rho m l b)))))) := by
      apply fsum_le; intro k
      rw [← fsum_sub]
      apply fsum_le; intro l
      rw [← fsum_sub]
      apply fsum_le; intro a
      rw [← fsum_sub]
      apply fsum_le; intro b
      have hw := Rat.mul_nonneg (quadWt_nonneg (prof.cells k) a) (quadWt_nonneg (prof.cells l) b)
      have hB := bilin_bounds n A hA0 hA1 (tr.uQuad k a) (tr.uQuad l b)
      let c := kernelVal (prof.cells k) (prof.cells l)
        (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) -
        fsum K (fun m => y m * rho m k a * rho m l b)
      let B := bilin n A (tr.uQuad k a).val (tr.uQuad l b).val
      have hcB : c * B ≤ posPart c := by
        have h1 : c * B ≤ posPart c * B := by
          have := Rat.mul_nonneg (show 0 ≤ posPart c - c by have := le_posPart c; grind) hB.1
          grind
        have h2 : posPart c * B ≤ posPart c := by
          have := Rat.mul_nonneg (posPart_nonneg c) (show 0 ≤ 1 - B by grind)
          grind
        exact Rat.le_trans h1 h2
      have hmul := Rat.mul_nonneg hw (show 0 ≤ posPart c - c * B by grind)
      grind
    exact Rat.le_trans hcomb hI
  have htotal : symRegret n hn A p + fsum K (fun m => y m * symRegret n hn A (q m)) ≤
      Y + I_ub + delta + 1 / (2 * eta) := by
    grind
  exact exists_candidate_le_weighted_avg K (symRegret n hn A p)
    (fun m => symRegret n hn A (q m)) y (Y + I_ub + delta + 1 / (2 * eta)) hy htotal

/-- **Master End-to-End Theorem (`ℓ₂`-Smoothed Exact-Rational Frank-Wolfe)**:
For any `n > 0` symmetric game `A ∈ [0, 1]^{n×n}`, any normalized quadratic `SplineProfile`,
any smoothing parameter `η > 0`, gap tolerance `δ > 0`, grid denominator
`gridN ≥ 48 n L₁ / δ² = O(n² / δ³)`, horizon
`T > (16 L₁)(3/2 + 1/(2η)) / δ² = O(n / δ³)`, and any exact-rational rounded
Frank-Wolfe trajectory sequence choosing minimum-gradient vertices,
there exists an iterate `t < T` and an explicit candidate strategy `pOut ∈ Δ_n`
(either `pSeq t` or one of the `K` exact-rational hedging strategies `q_m(trSeq t)`)
with symmetric regret
  `Reg(pOut) ≤ (Y + I_ub + δ + 1/(2η)) / (1 + Y)`. -/
theorem smoothed_fw_end_to_end {n N K : Nat} {prof : SplineProfile N}
    {A : Fin n → Fin n → Rat} {eta : Rat}
    (hn : 0 < n) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (heta : 0 < eta) (delta : Rat) (hdelta : 0 < delta)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta))
    (pSeq : Nat → Simplex n)
    (trSeq : ∀ t, PiecewiseAffineTraj n N prof A eta (pSeq t))
    (iStarSeq : Nat → Fin n)
    (hmin : ∀ t j, (trSeq t).gradPhi (iStarSeq t) ≤ (trSeq t).gradPhi j)
    (hstep : ∀ t, (hgt : delta ≤ fwGap n (trSeq t).gradPhi (pSeq t) (simplexVertex n (iStarSeq t))) →
      ∀ i, (pSeq (t + 1)).val i = (fwRoundedNext (trSeq t) hA0 hA1 heta
        (by grind : 0 ≤ fwGap n (trSeq t).gradPhi (pSeq t) (simplexVertex n (iStarSeq t)))
        gridN hgridN).val i)
    (T : Nat)
    (hT : (16 * L1_smooth n eta) * (3 / 2 + 1 / (2 * eta)) / (delta * delta) < (T : Rat))
    (rho : Fin K → Fin N → Fin 3 → Rat)
    (hrho_nn : ∀ m k a, 0 ≤ rho m k a)
    (hrho_sum : ∀ m, fsum N (fun k => fsum 3 (fun a => quadWt (prof.cells k) a * rho m k a)) = 1)
    (y : Fin K → Rat) (hy : ∀ m, 0 ≤ y m)
    (I_ub : Rat)
    (hI : fsum N (fun k => fsum N (fun l => fsum 3 (fun a => fsum 3 (fun b =>
            quadWt (prof.cells k) a * quadWt (prof.cells l) b *
            posPart (kernelVal (prof.cells k) (prof.cells l)
              (quadPt (prof.cells k) a) (quadPt (prof.cells l) b) -
              fsum K (fun m => y m * rho m k a * rho m l b)))))) ≤ I_ub) :
    ∃ t, t < T ∧ ∃ pOut : Simplex n,
      (pOut = pSeq t ∨ ∃ m : Fin K, pOut = hedgingStrategy (trSeq t) (rho m) (hrho_nn m) (hrho_sum m)) ∧
      symRegret n hn A pOut ≤ (fsum K y + I_ub + delta + 1 / (2 * eta)) / (1 + fsum K y) := by
  let sSeq : Nat → Simplex n := fun t => simplexVertex n (iStarSeq t)
  obtain ⟨t, ht, hlt⟩ := smoothed_fw_poly_termination pSeq trSeq sSeq hA0 hA1 heta delta hdelta
    gridN hgridN hgrid hstep T hT
  have hq_gap : fwGap n (trSeq t).gradPhi (pSeq t) (trSeq t).qSurvival ≤ delta := by
    have hmax := fwGap_vertex_maximizes n (trSeq t).gradPhi (pSeq t) (iStarSeq t) (hmin t) (trSeq t).qSurvival
    grind
  have hcl := smoothed_fw_hedged_closure (trSeq t) hn hA0 hA1 heta delta hq_gap
    rho hrho_nn hrho_sum y hy I_ub hI
  cases hcl with
  | inl hp =>
      exact ⟨t, ht, pSeq t, Or.inl rfl, hp⟩
  | inr hq =>
      obtain ⟨m, hm⟩ := hq
      exact ⟨t, ht, hedgingStrategy (trSeq t) (rho m) (hrho_nn m) (hrho_sum m), Or.inr ⟨m, rfl⟩, hm⟩

end SymmetricNash
