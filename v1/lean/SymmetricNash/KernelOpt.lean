/-
SymmetricNash/KernelOpt.lean — Theorem 3.4 (Global Pointwise Kernel Optimality).

Formalizes the five-line proof that for any c ∈ (0, 1/2) and any kernel K,
the symmetric nonnegative kernel
  W*(s, t) := max(0, min(K(s, t), K(t, s)))
uniquely minimizes the functional
  J_c(W) := (1 - c) ∑_{s,t} a_s a_t W(s, t) + ∑_{s,t} a_s a_t max(0, K(s, t) - W(s, t))
over all symmetric nonnegative kernels W(s, t) = W(t, s) ≥ 0.
-/
import SymmetricNash.FinSum

namespace SymmetricNash

/-- Positive part `x_+ = max(0, x)` over `Rat`. -/
def posPart (x : Rat) : Rat := if 0 ≤ x then x else 0

/-- Minimum of two rationals. -/
def rmin (a b : Rat) : Rat := if a ≤ b then a else b

@[simp] theorem posPart_nonneg (x : Rat) : 0 ≤ posPart x := by
  unfold posPart; split <;> grind

theorem le_posPart (x : Rat) : x ≤ posPart x := by
  unfold posPart; split <;> grind

theorem rmin_symm (a b : Rat) : rmin a b = rmin b a := by
  unfold rmin; split <;> split <;> grind

theorem rmin_of_le {a b : Rat} (h : a ≤ b) : rmin a b = a := by
  unfold rmin; split <;> grind

theorem rmin_of_ge {a b : Rat} (h : b ≤ a) : rmin a b = b := by
  unfold rmin; split <;> grind

/-- Scalar pair objective `φ_{a,b,c}(x) = 2(1 - c) x + (a - x)_+ + (b - x)_+`. -/
def scalarPairObj (c a b x : Rat) : Rat :=
  2 * (1 - c) * x + posPart (a - x) + posPart (b - x)

/-- Exact difference identity for `φ(x) - φ(a_+)` when `a ≤ b` and `0 < c < 1/2`:
strictly positive whenever `x ≠ a_+`, and zero when `x = a_+`. -/
theorem scalarPairObj_sub_ge (c a b x : Rat)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hab : a ≤ b) (hx : 0 ≤ x) :
    0 ≤ scalarPairObj c a b x - scalarPairObj c a b (posPart a) := by
  have h1m2c : 0 < 1 - 2 * c := by grind
  have h1mc : 0 < 1 - c := by grind
  unfold scalarPairObj posPart
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte]
    have haa : 0 ≤ a - a := by grind
    have hba : 0 ≤ b - a := by grind
    simp only [haa, hba, ↓reduceIte]
    by_cases hxa : x ≤ a
    · have hax : 0 ≤ a - x := by grind
      have hbx : 0 ≤ b - x := by grind
      simp only [hax, hbx, ↓reduceIte]
      have hmul := Rat.mul_nonneg (show 0 ≤ 2 * c by grind) (show 0 ≤ a - x by grind)
      grind
    · have hax : ¬(0 ≤ a - x) := by grind
      simp only [hax, ↓reduceIte]
      by_cases hxb : x ≤ b
      · have hbx : 0 ≤ b - x := by grind
        simp only [hbx, ↓reduceIte]
        have hmul := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) (show 0 ≤ x - a by grind)
        grind
      · have hbx : ¬(0 ≤ b - x) := by grind
        simp only [hbx, ↓reduceIte]
        have hmul1 := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) (show 0 ≤ b - a by grind)
        have hmul2 := Rat.mul_nonneg (show 0 ≤ 2 * (1 - c) by grind) (show 0 ≤ x - b by grind)
        grind
  · simp only [ha, ↓reduceIte]
    have ha0 : ¬(0 ≤ a - 0) := by grind
    have hax : ¬(0 ≤ a - x) := by grind
    simp only [ha0, hax, ↓reduceIte]
    by_cases hb0 : 0 ≤ b
    · have hb0' : 0 ≤ b - 0 := by grind
      simp only [hb0', ↓reduceIte]
      by_cases hxb : x ≤ b
      · have hbx : 0 ≤ b - x := by grind
        simp only [hbx, ↓reduceIte]
        have hmul := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) hx
        grind
      · have hbx : ¬(0 ≤ b - x) := by grind
        simp only [hbx, ↓reduceIte]
        have hmul1 := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) hb0
        have hmul2 := Rat.mul_nonneg (show 0 ≤ 2 * (1 - c) by grind) (show 0 ≤ x - b by grind)
        grind
    · have hb0' : ¬(0 ≤ b - 0) := by grind
      have hbx : ¬(0 ≤ b - x) := by grind
      simp only [hb0', hbx, ↓reduceIte]
      have hmul := Rat.mul_nonneg (show 0 ≤ 2 * (1 - c) by grind) hx
      grind

/-- Core five-line scalar minimization lemma (Theorem 3.4):
for any `a ≤ b`, `0 < c < 1/2`, and `x ≥ 0`, `x* = max(0, a)` minimizes `φ_{a,b,c}(x)` on `[0, ∞)`. -/
theorem scalarPairObj_min (c a b x : Rat)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hab : a ≤ b) (hx : 0 ≤ x) :
    scalarPairObj c a b (posPart a) ≤ scalarPairObj c a b x := by
  have h := scalarPairObj_sub_ge c a b x hc0 hc1 hab hx
  grind

/-- Strict uniqueness of the scalar minimizer `x* = max(0, a)` when `x ≠ max(0, a)`. -/
theorem scalarPairObj_strict_min (c a b x : Rat)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hab : a ≤ b) (hx : 0 ≤ x) (hne : x ≠ posPart a) :
    scalarPairObj c a b (posPart a) < scalarPairObj c a b x := by
  have h1m2c : 0 < 1 - 2 * c := by grind
  have h1mc : 0 < 1 - c := by grind
  unfold scalarPairObj posPart at *
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte] at *
    have haa : 0 ≤ a - a := by grind
    have hba : 0 ≤ b - a := by grind
    simp only [haa, hba, ↓reduceIte]
    by_cases hxa : x ≤ a
    · have hax : 0 ≤ a - x := by grind
      have hbx : 0 ≤ b - x := by grind
      simp only [hax, hbx, ↓reduceIte]
      have hmul := Rat.mul_pos (show 0 < 2 * c by grind) (show 0 < a - x by grind)
      grind
    · have hax : ¬(0 ≤ a - x) := by grind
      simp only [hax, ↓reduceIte]
      by_cases hxb : x ≤ b
      · have hbx : 0 ≤ b - x := by grind
        simp only [hbx, ↓reduceIte]
        have hmul := Rat.mul_pos h1m2c (show 0 < x - a by grind)
        grind
      · have hbx : ¬(0 ≤ b - x) := by grind
        simp only [hbx, ↓reduceIte]
        have hmul1 := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) (show 0 ≤ b - a by grind)
        have hmul2 := Rat.mul_pos (show 0 < 2 * (1 - c) by grind) (show 0 < x - b by grind)
        grind
  · simp only [ha, ↓reduceIte] at hne ⊢
    have hxpos : 0 < x := by grind
    have ha0 : ¬(0 ≤ a - 0) := by grind
    have hax : ¬(0 ≤ a - x) := by grind
    simp only [ha0, hax, ↓reduceIte]
    by_cases hb0 : 0 ≤ b
    · have hb0' : 0 ≤ b - 0 := by grind
      simp only [hb0', ↓reduceIte]
      by_cases hxb : x ≤ b
      · have hbx : 0 ≤ b - x := by grind
        simp only [hbx, ↓reduceIte]
        have hmul := Rat.mul_pos h1m2c hxpos
        grind
      · have hbx : ¬(0 ≤ b - x) := by grind
        simp only [hbx, ↓reduceIte]
        have hmul1 := Rat.mul_nonneg (show 0 ≤ 1 - 2 * c by grind) hb0
        have hmul2 := Rat.mul_pos (show 0 < 2 * (1 - c) by grind) (show 0 < x - b by grind)
        grind
    · have hb0' : ¬(0 ≤ b - 0) := by grind
      have hbx : ¬(0 ≤ b - x) := by grind
      simp only [hb0', hbx, ↓reduceIte]
      have hmul := Rat.mul_pos (show 0 < 2 * (1 - c) by grind) hxpos
      grind

/-- Symmetric pair optimum `pairOpt(k1, k2) = max(0, min(k1, k2))`. -/
def pairOpt (k1 k2 : Rat) : Rat := posPart (rmin k1 k2)

theorem pairOpt_symm (k1 k2 : Rat) : pairOpt k1 k2 = pairOpt k2 k1 := by
  unfold pairOpt; rw [rmin_symm]

theorem pairOpt_nonneg (k1 k2 : Rat) : 0 ≤ pairOpt k1 k2 := posPart_nonneg _

theorem pair_obj_min (c k1 k2 x : Rat)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hx : 0 ≤ x) :
    scalarPairObj c k1 k2 (pairOpt k1 k2) ≤ scalarPairObj c k1 k2 x := by
  by_cases h : k1 ≤ k2
  · rw [pairOpt, rmin_of_le h]
    exact scalarPairObj_min c k1 k2 x hc0 hc1 h hx
  · have hle : k2 ≤ k1 := by grind
    rw [pairOpt, rmin_of_ge hle]
    have hcomm : ∀ z, scalarPairObj c k1 k2 z = scalarPairObj c k2 k1 z := by
      intro z; unfold scalarPairObj; grind
    rw [hcomm, hcomm]
    exact scalarPairObj_min c k2 k1 x hc0 hc1 hle hx

theorem pair_obj_strict_min (c k1 k2 x : Rat)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hx : 0 ≤ x) (hne : x ≠ pairOpt k1 k2) :
    scalarPairObj c k1 k2 (pairOpt k1 k2) < scalarPairObj c k1 k2 x := by
  by_cases h : k1 ≤ k2
  · rw [pairOpt, rmin_of_le h] at *
    exact scalarPairObj_strict_min c k1 k2 x hc0 hc1 h hx hne
  · have hle : k2 ≤ k1 := by grind
    rw [pairOpt, rmin_of_ge hle] at *
    have hcomm : ∀ z, scalarPairObj c k1 k2 z = scalarPairObj c k2 k1 z := by
      intro z; unfold scalarPairObj; grind
    rw [hcomm, hcomm]
    exact scalarPairObj_strict_min c k2 k1 x hc0 hc1 hle hx hne

/-- Weighted 2D kernel functional on any finite grid `Fin M × Fin M` with cell weights `a_i ≥ 0`:
`J_c(K, W) = ∑_{s,t} a_s a_t [ (1 - c) W(s,t) + (K(s,t) - W(s,t))_+ ]`. -/
def kernelFunctional (M : Nat) (a : Fin M → Rat) (c : Rat)
    (K W : Fin M → Fin M → Rat) : Rat :=
  fsum M (fun s => fsum M (fun t =>
    (a s * a t) * ((1 - c) * W s t + posPart (K s t - W s t))))

/-- Pointwise optimal symmetric hedging kernel `W*(s, t) = max(0, min(K(s, t), K(t, s)))`. -/
def optimalKernel (M : Nat) (K : Fin M → Fin M → Rat) (s t : Fin M) : Rat :=
  pairOpt (K s t) (K t s)

theorem optimalKernel_symm (M : Nat) (K : Fin M → Fin M → Rat) (s t : Fin M) :
    optimalKernel M K s t = optimalKernel M K t s :=
  pairOpt_symm (K s t) (K t s)

theorem optimalKernel_nonneg (M : Nat) (K : Fin M → Fin M → Rat) (s t : Fin M) :
    0 ≤ optimalKernel M K s t :=
  pairOpt_nonneg (K s t) (K t s)

/-- Symmetrization identity: for any symmetric `W`, `2 * J_c(K, W)` equals the sum of paired
scalar objectives `∑_{s,t} a_s a_t φ_{K(s,t), K(t,s), c}(W(s,t))`. -/
theorem two_mul_kernelFunctional (M : Nat) (a : Fin M → Rat) (c : Rat)
    (K W : Fin M → Fin M → Rat) (hWsymm : ∀ s t, W s t = W t s) :
    2 * kernelFunctional M a c K W =
      fsum M (fun s => fsum M (fun t =>
        (a s * a t) * scalarPairObj c (K s t) (K t s) (W s t))) := by
  unfold kernelFunctional
  let S1 := fsum M (fun s => fsum M (fun t =>
    (a s * a t) * ((1 - c) * W s t + posPart (K s t - W s t))))
  let S2 := fsum M (fun s => fsum M (fun t =>
    (a s * a t) * ((1 - c) * W s t + posPart (K t s - W s t))))
  have hswap : S1 = S2 := by
    change fsum M (fun s => fsum M (fun t =>
      (a s * a t) * ((1 - c) * W s t + posPart (K s t - W s t)))) = _
    rw [fsum_swap M M (fun s t => (a s * a t) * ((1 - c) * W s t + posPart (K s t - W s t)))]
    apply fsum_congr; intro s; apply fsum_congr; intro t
    rw [hWsymm t s]
    grind
  have hadd : S1 + S2 =
      fsum M (fun s => fsum M (fun t =>
        (a s * a t) * scalarPairObj c (K s t) (K t s) (W s t))) := by
    change fsum M _ + fsum M _ = _
    rw [← fsum_add]
    apply fsum_congr; intro s
    rw [← fsum_add]
    apply fsum_congr; intro t
    unfold scalarPairObj
    grind
  have htwo : 2 * S1 = S1 + S2 := by grind
  exact htwo.trans hadd

/-- **Theorem 3.4 (Global Pointwise Kernel Optimality)**:
For any `c ∈ (0, 1/2)`, any nonnegative grid weights `a_s ≥ 0`, any kernel `K`, and any
symmetric nonnegative kernel `W`, `J_c(K, W*) ≤ J_c(K, W)`. -/
theorem global_kernel_optimality (M : Nat) (a : Fin M → Rat) (c : Rat)
    (K W : Fin M → Fin M → Rat)
    (ha : ∀ s, 0 ≤ a s) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hWnn : ∀ s t, 0 ≤ W s t) (hWsymm : ∀ s t, W s t = W t s) :
    kernelFunctional M a c K (optimalKernel M K) ≤ kernelFunctional M a c K W := by
  have h1 := two_mul_kernelFunctional M a c K (optimalKernel M K) (optimalKernel_symm M K)
  have h2 := two_mul_kernelFunctional M a c K W hWsymm
  have hle :
      fsum M (fun s => fsum M (fun t =>
        (a s * a t) * scalarPairObj c (K s t) (K t s) (optimalKernel M K s t))) ≤
      fsum M (fun s => fsum M (fun t =>
        (a s * a t) * scalarPairObj c (K s t) (K t s) (W s t))) := by
    apply fsum_le; intro s
    apply fsum_le; intro t
    have hprod : 0 ≤ a s * a t := Rat.mul_nonneg (ha s) (ha t)
    have hpt := pair_obj_min c (K s t) (K t s) (W s t) hc0 hc1 (hWnn s t)
    have hsub : 0 ≤ scalarPairObj c (K s t) (K t s) (W s t) -
        scalarPairObj c (K s t) (K t s) (optimalKernel M K s t) := by
      unfold optimalKernel; grind
    have hdiff := Rat.mul_nonneg hprod hsub
    grind
  grind

/-- **Uniqueness part of Theorem 3.4**:
When grid weights are strictly positive (`a_s > 0`), any symmetric nonnegative kernel `W`
achieving `J_c(K, W) = J_c(K, W*)` equals `W*` everywhere. -/
theorem global_kernel_uniqueness (M : Nat) (a : Fin M → Rat) (c : Rat)
    (K W : Fin M → Fin M → Rat)
    (ha : ∀ s, 0 < a s) (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hWnn : ∀ s t, 0 ≤ W s t) (hWsymm : ∀ s t, W s t = W t s)
    (heq : kernelFunctional M a c K W = kernelFunctional M a c K (optimalKernel M K)) :
    ∀ s t, W s t = optimalKernel M K s t := by
  intro s0 t0
  apply Classical.byContradiction
  intro hne
  have h1 := two_mul_kernelFunctional M a c K (optimalKernel M K) (optimalKernel_symm M K)
  have h2 := two_mul_kernelFunctional M a c K W hWsymm
  have hle_row : ∀ s,
      fsum M (fun t => (a s * a t) * scalarPairObj c (K s t) (K t s) (optimalKernel M K s t)) ≤
      fsum M (fun t => (a s * a t) * scalarPairObj c (K s t) (K t s) (W s t)) := by
    intro s
    apply fsum_le; intro t
    have hprod : 0 ≤ a s * a t := Rat.mul_nonneg (by have := ha s; grind) (by have := ha t; grind)
    have hpt := pair_obj_min c (K s t) (K t s) (W s t) hc0 hc1 (hWnn s t)
    have hsub : 0 ≤ scalarPairObj c (K s t) (K t s) (W s t) -
        scalarPairObj c (K s t) (K t s) (optimalKernel M K s t) := by
      unfold optimalKernel; grind
    have hdiff := Rat.mul_nonneg hprod hsub
    grind
  have hlt_row :
      fsum M (fun t => (a s0 * a t) * scalarPairObj c (K s0 t) (K t s0) (optimalKernel M K s0 t)) <
      fsum M (fun t => (a s0 * a t) * scalarPairObj c (K s0 t) (K t s0) (W s0 t)) := by
    apply fsum_lt_of_le_of_exists_lt
    · intro t
      have hprod : 0 ≤ a s0 * a t := Rat.mul_nonneg (by have := ha s0; grind) (by have := ha t; grind)
      have hpt := pair_obj_min c (K s0 t) (K t s0) (W s0 t) hc0 hc1 (hWnn s0 t)
      have hsub : 0 ≤ scalarPairObj c (K s0 t) (K t s0) (W s0 t) -
          scalarPairObj c (K s0 t) (K t s0) (optimalKernel M K s0 t) := by
        unfold optimalKernel; grind
      have hdiff := Rat.mul_nonneg hprod hsub
      grind
    · refine ⟨t0, ?_⟩
      have hpos : 0 < a s0 * a t0 := Rat.mul_pos (ha s0) (ha t0)
      have hpt := pair_obj_strict_min c (K s0 t0) (K t0 s0) (W s0 t0) hc0 hc1 (hWnn s0 t0) hne
      have hsub : 0 < scalarPairObj c (K s0 t0) (K t0 s0) (W s0 t0) -
          scalarPairObj c (K s0 t0) (K t0 s0) (optimalKernel M K s0 t0) := by
        unfold optimalKernel; grind
      have hdiff := Rat.mul_pos hpos hsub
      grind
  have hlt := fsum_lt_of_le_of_exists_lt M _ _ hle_row ⟨s0, hlt_row⟩
  grind

end SymmetricNash
