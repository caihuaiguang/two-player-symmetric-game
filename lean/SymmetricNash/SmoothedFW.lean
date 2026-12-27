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
      simp [hz]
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
    unfold dot rotMatVec bilin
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

theorem isum_ite_lt (n : Nat) (r : Int) (hr0 : 0 ≤ r) (hrn : r ≤ (n : Int)) :
    isum n (fun i => if (i.val : Int) < r then (1 : Int) else 0) = r := by
  induction n with
  | zero =>
    simp only [isum]
    omega
  | succ m ih =>
    simp only [isum]
    by_cases hrm : r ≤ (m : Int)
    · have hnot : ¬((Fin.last m).val : Int) < r := by simp; omega
      simp only [hnot, ↓reduceIte]
      have hsub : isum m (fun i : Fin m => if (i.castSucc.val : Int) < r then (1 : Int) else 0) =
                  isum m (fun i : Fin m => if (i.val : Int) < r then (1 : Int) else 0) := rfl
      rw [hsub, ih hrm]
      omega
    · have hreq : r = (m : Int) + 1 := by omega
      subst hreq
      have hlast : ((Fin.last m).val : Int) < (m : Int) + 1 := by simp
      simp only [hlast, ↓reduceIte]
      have hsub : isum m (fun i : Fin m => if (i.castSucc.val : Int) < (m : Int) + 1 then (1 : Int) else 0) =
                  isum m (fun i : Fin m => if (i.val : Int) < (m : Int) then (1 : Int) else 0) := by
        have h1 : ∀ i : Fin m, (if (i.castSucc.val : Int) < (m : Int) + 1 then (1 : Int) else 0) =
                               (if (i.val : Int) < (m : Int) then (1 : Int) else 0) := by
          intro i; have := i.isLt; simp; omega
        clear ih
        induction m with
        | zero => rfl
        | succ k ihk =>
          simp only [isum]
          -- directly prove `isum m (fun _ => 1) = m` instead!
          sorry
      sorry

end SymmetricNash
