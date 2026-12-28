/-
SymmetricNash/PolyFW.lean — Unconditional End-to-End Smoothed Frank-Wolfe Algorithm
and `< 1/5` Symmetric Approximate Nash Equilibrium Theorem over the 3-Piece Polynomial Profile.

Zero external certificate assumptions (`hI` eliminated via `PolyProfileCert.master_bilinear_kernel_bound`),
zero external trajectory assumptions (`trSeq` eliminated via `ActiveSetSweep.activeSetSweep`),
pure Lean 4 stdlib, zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import SymmetricNash.FinSum
import SymmetricNash.KernelClosure
import SymmetricNash.Poly
import SymmetricNash.PolyProfileCert
import SymmetricNash.ActiveSetSweep
import SymmetricNash.SmoothedFW

namespace SymmetricNash

open Poly
open PolyProfileCert

/-! ## Section 1: Elementary Profile Integral & Rounding Helpers -/

/-- Pointwise equality on `[a, b]` implies equal polynomial integrals on `[a, b]`. -/
theorem int_eq_of_pointwise_on (p q : Poly) (a b : Rat) (hab : a ≤ b)
    (hpq : ∀ x : Rat, a ≤ x → x ≤ b → eval p x = eval q x) :
    int p a b = int q a b := by
  have h1 := int_le_of_pointwise p q a b hab (fun x hx0 hx1 => by rw [hpq x hx0 hx1]; grind)
  have h2 := int_le_of_pointwise q p a b hab (fun x hx0 hx1 => by rw [hpq x hx0 hx1]; grind)
  grind

/-- Exact positive natural number strictly greater than any rational `q`. -/
def ratCeilPos (q : Rat) : Nat := (q.floor + 1).toNat + 1

theorem ratCeilPos_pos (q : Rat) : 0 < ratCeilPos q :=
  Nat.succ_pos _

theorem ratCeilPos_gt (q : Rat) : q < (ratCeilPos q : Rat) := by
  have h1 : q < ((q.floor + 1 : Int) : Rat) := Rat.lt_floor_add_one q
  have h2 : q.floor + 1 ≤ ((q.floor + 1).toNat : Int) := by omega
  have h3 : ((q.floor + 1 : Int) : Rat) ≤ (((q.floor + 1).toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h2
  have h4 : (((q.floor + 1).toNat : Int) : Rat) = ((q.floor + 1).toNat : Rat) :=
    Rat.intCast_natCast _
  have h6 : (ratCeilPos q : Rat) = ((q.floor + 1).toNat : Rat) + 1 := by
    unfold ratCeilPos; grind
  grind

theorem eval_P1_global_0 : eval P1_global 0 = 1 := by
  rw [eval_P1_global]
  have h : (0 : Rat) / L1 = 0 := by unfold L1; grind
  rw [h, P1_at_0]

theorem eval_P_join_L1 : eval P2_global L1 = eval P1_global L1 := by
  rw [eval_P2_global, eval_P1_global]
  have h1 : (L1 - L1) / L2 = 0 := by unfold L1 L2; grind
  have h2 : L1 / L1 = 1 := by unfold L1; grind
  rw [h1, h2, P_join_half]

theorem eval_P_join_T1 : eval P3_global T1_KNOT = eval P2_global T1_KNOT := by
  rw [eval_P3_global, eval_P2_global]
  have h1 : (T1_KNOT - T1_KNOT) / L3 = 0 := by unfold T1_KNOT L3; grind
  have h2 : (T1_KNOT - L1) / L2 = 1 := by unfold T1_KNOT L1 L2; grind
  rw [h1, h2, P_join_t1]

theorem eval_P3_global_1_pos : (0 : Rat) < eval P3_global 1 := by
  rw [eval_P3_global]
  have h : (1 - T1_KNOT) / L3 = 1 := by unfold T1_KNOT L3; grind
  rw [h]; exact P3_at_1_pos

/-- Strict positivity of the global density `w_r(t) > 0` on each piece `r ∈ {0, 1, 2}`. -/
theorem pieceW_pos (r : Fin 3) {t : Rat} (h0 : pieceLo r ≤ t) (h1 : t ≤ pieceHi r) :
    0 < eval (pieceW r) t := by
  rcases r with ⟨i, hi⟩
  match i with
  | 0 => exact w1_global_pos h0 h1
  | 1 =>
    have hP : 0 < eval P2_global t := P2_global_pos h0 h1
    have hlo : GAMMA_0 * eval P2_global t ≤ eval w2_global t * t := w2_global_lo h0 h1
    have hgt : 0 < GAMMA_0 * eval P2_global t := Rat.mul_pos (by unfold GAMMA_0; grind) hP
    have ht_pos : 0 < t := by unfold pieceLo L1 at h0; grind
    by_cases hw : 0 < eval w2_global t
    · exact hw
    · have hle : eval w2_global t * t ≤ 0 := by
        have := Rat.mul_nonneg (show 0 ≤ -eval w2_global t by grind) (show 0 ≤ t by grind)
        grind
      grind
  | 2 =>
    have hP : 0 < eval P3_global t := P3_global_pos h0 h1
    have hlo : GAMMA_0 * eval P3_global t ≤ eval w3_global t * t := w3_global_lo h0 h1
    have hgt : 0 < GAMMA_0 * eval P3_global t := Rat.mul_pos (by unfold GAMMA_0; grind) hP
    have ht_pos : 0 < t := by unfold pieceLo T1_KNOT at h0; grind
    by_cases hw : 0 < eval w3_global t
    · exact hw
    · have hle : eval w3_global t * t ≤ 0 := by
        have := Rat.mul_nonneg (show 0 ≤ -eval w3_global t by grind) (show 0 ≤ t by grind)
        grind
      grind

/-- Exact integral of `w = -P'` across all 3 pieces: `∫_0^1 w(t) dt = 1 - P_3(1)`. -/
theorem int_w_total :
    int w1_global 0 L1 + int w2_global L1 T1_KNOT + int w3_global T1_KNOT 1 =
      1 - eval P3_global 1 := by
  have h1 : int w1_global 0 L1 = eval P1_global 0 - eval P1_global L1 := by
    unfold w1_global; rw [int_neg, int_deriv]; grind
  have h2 : int w2_global L1 T1_KNOT = eval P2_global L1 - eval P2_global T1_KNOT := by
    unfold w2_global; rw [int_neg, int_deriv]; grind
  have h3 : int w3_global T1_KNOT 1 = eval P3_global T1_KNOT - eval P3_global 1 := by
    unfold w3_global; rw [int_neg, int_deriv]; grind
  rw [h1, h2, h3, eval_P1_global_0, eval_P_join_L1, eval_P_join_T1]
  grind

/-- Exact single-piece identity `∫_a^b t (-P'(t)) dt = a P(a) - b P(b) + ∫_a^b P(t) dt`. -/
theorem int_tw_piece (P : Poly) (a b : Rat) :
    int (mul (neg (deriv P)) [0, 1]) a b = a * eval P a - b * eval P b + int P a b := by
  have hibp := int_ibp P [0, 1] a b
  have ha : eval [0, 1] a = a := by simp [eval]; grind
  have hb : eval [0, 1] b = b := by simp [eval]; grind
  have hd : int (mul P (deriv [0, 1])) a b = int P a b := by
    apply int_congr; intro x
    rw [eval_mul]
    have hdx : eval (deriv [0, 1]) x = 1 := by simp [deriv, add, eval]; grind
    rw [hdx]; grind
  rw [ha, hb, hd] at hibp
  grind

/-- Exact first moment of `w`: `∫_0^1 t w(t) dt = 1/2 - P_3(1)`. -/
theorem int_tw_total :
    int (mul w1_global [0, 1]) 0 L1 +
    int (mul w2_global [0, 1]) L1 T1_KNOT +
    int (mul w3_global [0, 1]) T1_KNOT 1 = 1 / 2 - eval P3_global 1 := by
  unfold w1_global w2_global w3_global
  rw [int_tw_piece P1_global 0 L1, int_tw_piece P2_global L1 T1_KNOT, int_tw_piece P3_global T1_KNOT 1]
  have hp := int_P_total
  rw [eval_P_join_L1, eval_P_join_T1]
  grind

/-- Exact complementary first moment: `∫_0^1 (1 - t) w(t) dt = 1/2`. -/
theorem int_oneSubT_w_total :
    int (mul w1_global [1, -1]) 0 L1 +
    int (mul w2_global [1, -1]) L1 T1_KNOT +
    int (mul w3_global [1, -1]) T1_KNOT 1 = 1 / 2 := by
  have hpiece : ∀ (w : Poly) (a b : Rat),
      int (mul w [1, -1]) a b = int w a b - int (mul w [0, 1]) a b := by
    intro w a b
    rw [← int_sub]
    apply int_congr; intro x
    rw [eval_mul, eval_sub, eval_mul]
    have h1 : eval [1, -1] x = 1 - x := by simp [eval]; grind
    have h2 : eval [0, 1] x = x := by simp [eval]; grind
    rw [h1, h2]; grind
  rw [hpiece w1_global 0 L1, hpiece w2_global L1 T1_KNOT, hpiece w3_global T1_KNOT 1]
  have hw := int_w_total
  have htw := int_tw_total
  grind

/-- Exchange of finite sum `fsum n` and list sum `sum1 xs`. -/
theorem fsum_sum1 {α : Type} (n : Nat) (xs : List α) (f : α → Fin n → Rat) :
    fsum n (fun i => sum1 xs (fun x => f x i)) = sum1 xs (fun x => fsum n (f x)) := by
  induction xs with
  | nil => simp only [sum1_nil]; exact fsum_zero n
  | cons x rest ih =>
    simp only [sum1_cons]
    rw [fsum_add, ih]

/-! ## Section 2: Parametric Active-Set Sweep Bridge to Smoothed Optimality -/

/-- Parametric linear shift `α_i = η (A p)_i` for the active-set sweep. -/
def sweepAlpha (n : Nat) (A : Fin n → Fin n → Rat) (eta : Rat) (p : Simplex n) (i : Fin n) : Rat :=
  eta * matVec n A p.val i

/-- Parametric linear slope `β_i = 2 η (S p)_i` for the active-set sweep. -/
def sweepBeta (n : Nat) (A : Fin n → Fin n → Rat) (eta : Rat) (p : Simplex n) (i : Fin n) : Rat :=
  2 * eta * matVec n (symPart n A) p.val i

/-- Exact parametric identity: `α_i - t β_i = η (R_t p)_i`. -/
theorem sweep_lin_eq_eta_rot (n : Nat) (A : Fin n → Fin n → Rat) (eta t : Rat)
    (p : Simplex n) (i : Fin n) :
    sweepAlpha n A eta p i - t * sweepBeta n A eta p i = eta * rotMatVec n A t p.val i := by
  have hsh := rotMatVec_shift n A 0 t p.val i
  have h0 : (0 : Rat) + t = t := by grind
  have hr0 : rotMatVec n A 0 p.val i = matVec n A p.val i := by
    unfold rotMatVec; grind
  rw [h0, hr0] at hsh
  unfold sweepAlpha sweepBeta
  rw [hsh]; grind

/-- KKT simplex projection `u_i = max(0, η v_i - τ)` implies smoothed optimality `IsSmoothedOpt`. -/
theorem kkt_implies_isSmoothedOpt (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u : Simplex n) (tau : Rat)
    (hkkt : ∀ i, u.val i = max 0 (eta * v i - tau)) :
    IsSmoothedOpt n eta v u := by
  intro w
  have hne : eta ≠ 0 := by grind
  have hdiff0 : fsum n (fun i => w.val i - u.val i) = 0 := simplex_diff_sum_zero n u w
  have hshift : dot n (fun i => v i - u.val i / eta) (fun i => w.val i - u.val i) =
      fsum n (fun i => (v i - u.val i / eta - tau / eta) * (w.val i - u.val i)) := by
    have h0 : fsum n (fun i => (tau / eta) * (w.val i - u.val i)) = 0 := by
      rw [fsum_mul_left, hdiff0]; grind
    unfold dot
    have hsub : fsum n (fun i => (v i - u.val i / eta) * (w.val i - u.val i)) -
        fsum n (fun i => (tau / eta) * (w.val i - u.val i)) =
        fsum n (fun i => (v i - u.val i / eta - tau / eta) * (w.val i - u.val i)) := by
      rw [← fsum_sub]; apply fsum_congr; intro i; grind
    grind
  rw [hshift]
  have hzero : fsum n (fun _ : Fin n => (0 : Rat)) = 0 := fsum_zero n
  rw [← hzero]
  apply fsum_le; intro i
  have hi := hkkt i
  have hwi := w.nonneg i
  by_cases hpos : 0 ≤ eta * v i - tau
  · have hu : u.val i = eta * v i - tau := by grind
    rw [hu]
    have hz : v i - (eta * v i - tau) / eta - tau / eta = 0 := by grind
    rw [hz]; grind
  · have hu : u.val i = 0 := by grind
    rw [hu]
    have hneg : v i - 0 / eta - tau / eta ≤ 0 := by
      have hq := rat_div_nonneg (show 0 ≤ tau - eta * v i by grind) heta
      have hid : -(v i - 0 / eta - tau / eta) = (tau - eta * v i) / eta := by grind
      grind
    have hprod := Rat.mul_nonneg (show 0 ≤ -(v i - 0 / eta - tau / eta) by grind) (show 0 ≤ w.val i - 0 by grind)
    grind

/-- Uniqueness of the `l2`-smoothed simplex maximizer from strong concavity. -/
theorem isSmoothedOpt_unique (n : Nat) (eta : Rat) (heta : 0 < eta)
    (v : Fin n → Rat) (u1 u2 : Simplex n)
    (h1 : IsSmoothedOpt n eta v u1) (h2 : IsSmoothedOpt n eta v u2) :
    ∀ i, u1.val i = u2.val i := by
  have hsc1 := smoothed_strong_concavity n eta heta v u1 h1 u2
  have hsc2 := smoothed_strong_concavity n eta heta v u2 h2 u1
  have hsq_le : l2Sq n (fun i => u2.val i - u1.val i) / (2 * eta) ≤ 0 := by
    have hnn := rat_div_nonneg (l2Sq_nonneg n (fun i => u1.val i - u2.val i)) (by grind : 0 < 2 * eta)
    grind
  have hl2_le : l2Sq n (fun i => u2.val i - u1.val i) ≤ 0 := by
    have hmul := Rat.mul_nonneg (show 0 ≤ 2 * eta by grind)
      (show 0 ≤ -(l2Sq n (fun i => u2.val i - u1.val i) / (2 * eta)) by grind)
    have hid : (2 * eta) * (l2Sq n (fun i => u2.val i - u1.val i) / (2 * eta)) =
        l2Sq n (fun i => u2.val i - u1.val i) := by grind
    grind
  intro i
  apply Classical.byContradiction
  intro hne
  have hpos_i : 0 < (u2.val i - u1.val i) * (u2.val i - u1.val i) := by
    by_cases hlt : u1.val i < u2.val i
    · exact Rat.mul_pos (by grind) (by grind)
    · have hgt : 0 < u1.val i - u2.val i := by grind
      have := Rat.mul_pos hgt hgt
      grind
  have hl2_pos : 0 < l2Sq n (fun j => u2.val j - u1.val j) := by
    unfold l2Sq dot
    rw [← fsum_zero n]
    exact fsum_lt_of_le_of_exists_lt n (fun _ => 0)
      (fun j => (u2.val j - u1.val j) * (u2.val j - u1.val j))
      (fun j => sq_nonneg _) ⟨i, hpos_i⟩
  grind

/-- Exact pointwise smoothed optimizer `u^*(t) = Proj_{Δ_n}(η R_t p)`. -/
def polyUOpt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (t : Rat) : Simplex n :=
  let v : Fin n → Rat := fun i => eta * rotMatVec n A t p.val i
  let tau := projectSimplexTau n hn v
  { val := fun i => max 0 (v i - tau)
    nonneg := fun i => by grind
    sum_eq_one := projectSimplexTau_spec n hn v }

/-- Exact pointwise smoothed support value `M_t^{(η)}(p) = ψ_η(R_t p, u^*(t))`. -/
def polyMOpt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (t : Rat) : Rat :=
  smoothedObj n eta (rotMatVec n A t p.val) (polyUOpt n hn A eta p t).val

theorem polyUOpt_isSmoothedOpt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (eta : Rat) (heta : 0 < eta) (p : Simplex n) (t : Rat) :
    IsSmoothedOpt n eta (rotMatVec n A t p.val) (polyUOpt n hn A eta p t) := by
  exact kkt_implies_isSmoothedOpt n eta heta (rotMatVec n A t p.val)
    (polyUOpt n hn A eta p t) (projectSimplexTau n hn (fun i => eta * rotMatVec n A t p.val i))
    (fun _ => rfl)

theorem segValid_isSmoothedOpt {n : Nat} {A : Fin n → Fin n → Rat} {eta : Rat}
    (heta : 0 < eta) {p : Simplex n} {s : AffineSeg n}
    (hv : SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s)
    {t : Rat} (ha : s.a ≤ t) (hb : t ≤ s.b) :
    IsSmoothedOpt n eta (rotMatVec n A t p.val) (hv.evalSimplex t ha hb) := by
  apply kkt_implies_isSmoothedOpt n eta heta (rotMatVec n A t p.val) (hv.evalSimplex t ha hb) (s.evalTau t)
  intro i
  change s.evalU t i = max 0 (eta * rotMatVec n A t p.val i - s.evalTau t)
  rw [← sweep_lin_eq_eta_rot n A eta t p i]
  exact hv.hkkt t ha hb i

theorem segValid_evalU_eq_polyUOpt {n : Nat} (hn : 0 < n) {A : Fin n → Fin n → Rat} {eta : Rat}
    (heta : 0 < eta) {p : Simplex n} {s : AffineSeg n}
    (hv : SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s)
    {t : Rat} (ha : s.a ≤ t) (hb : t ≤ s.b) :
    ∀ i, s.evalU t i = (polyUOpt n hn A eta p t).val i := by
  exact isSmoothedOpt_unique n eta heta (rotMatVec n A t p.val)
    (hv.evalSimplex t ha hb) (polyUOpt n hn A eta p t)
    (segValid_isSmoothedOpt heta hv ha hb)
    (polyUOpt_isSmoothedOpt n hn A eta heta p t)

/-- Exact global-`t` quadratic polynomial representing `M_t^{(η)}(p)` on an affine segment `s`. -/
def segMPoly (n : Nat) (A : Fin n → Fin n → Rat) (eta : Rat) (p : Simplex n)
    (s : AffineSeg n) : Poly :=
  [ dot n s.c0 (matVec n A p.val) - l2Sq n s.c0 / (2 * eta),
    -2 * dot n (matVec n (symPart n A) p.val) s.c0,
    -dot n (matVec n (symPart n A) p.val) s.c1 ]

/-- Exact polynomial derivative identity: `M'(t) = -2 ⟨S p, u(t)⟩` for all `t : Rat`. -/
theorem eval_deriv_segMPoly (n : Nat) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (s : AffineSeg n) (t : Rat) :
    eval (deriv (segMPoly n A eta p s)) t =
      -2 * dot n (matVec n (symPart n A) p.val) (s.evalU t) := by
  unfold segMPoly
  simp only [deriv, add, eval]
  have hdot : dot n (matVec n (symPart n A) p.val) (s.evalU t) =
      dot n (matVec n (symPart n A) p.val) s.c0 +
      t * dot n (matVec n (symPart n A) p.val) s.c1 := by
    unfold dot AffineSeg.evalU
    rw [← fsum_mul_left, ← fsum_add]
    apply fsum_congr; intro i; grind
  rw [hdot]; grind

/-- Exact quadratic identity: for any KKT-valid segment `s`, `eval (segMPoly s) t = ψ_η(R_t p, u(t))`
for all `t : Rat`. -/
theorem eval_segMPoly_eq_smoothedObj {n : Nat} {A : Fin n → Fin n → Rat} {eta : Rat}
    (heta : 0 < eta) {p : Simplex n} {s : AffineSeg n}
    (hv : SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s) (t : Rat) :
    eval (segMPoly n A eta p s) t =
      smoothedObj n eta (rotMatVec n A t p.val) (s.evalU t) := by
  have hne : eta ≠ 0 := by grind
  have hzero0 : fsum n (fun i => s.c1 i * (matVec n A p.val i - s.c0 i / eta)) = 0 := by
    have hcon : fsum n (fun i => s.c1 i * (matVec n A p.val i - s.c0 i / eta)) =
        fsum n (fun i => (s.tau0 / eta) * s.c1 i) := by
      apply fsum_congr; intro i
      cases hact : s.active i
      · rw [hv.hinact_c1 i hact]; grind
      · rw [hv.hact_c0 i hact]; unfold sweepAlpha; grind
    rw [hcon, fsum_mul_left, hv.hc1_sum]; grind
  have hzero1 : fsum n (fun i => s.c1 i * (2 * matVec n (symPart n A) p.val i + s.c1 i / eta)) = 0 := by
    have hcon : fsum n (fun i => s.c1 i * (2 * matVec n (symPart n A) p.val i + s.c1 i / eta)) =
        fsum n (fun i => (-s.sigma / eta) * s.c1 i) := by
      apply fsum_congr; intro i
      cases hact : s.active i
      · rw [hv.hinact_c1 i hact]; grind
      · rw [hv.hact_c1 i hact]; unfold sweepBeta; grind
    rw [hcon, fsum_mul_left, hv.hc1_sum]; grind
  have hrot : ∀ i, rotMatVec n A t p.val i =
      matVec n A p.val i - 2 * t * matVec n (symPart n A) p.val i := by
    intro i
    have hsh := rotMatVec_shift n A 0 t p.val i
    have h0 : (0 : Rat) + t = t := by grind
    have hr0 : rotMatVec n A 0 p.val i = matVec n A p.val i := by unfold rotMatVec; grind
    rw [h0, hr0] at hsh; exact hsh
  have hexp_dot : dot n (s.evalU t) (rotMatVec n A t p.val) =
      dot n s.c0 (matVec n A p.val) +
      t * (dot n s.c1 (matVec n A p.val) - 2 * dot n (matVec n (symPart n A) p.val) s.c0) -
      2 * (t * t) * dot n (matVec n (symPart n A) p.val) s.c1 := by
    unfold dot AffineSeg.evalU
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub, ← fsum_mul_left, ← fsum_add, ← fsum_sub]
    apply fsum_congr; intro i
    rw [hrot i]; grind
  have hexp_l2 : l2Sq n (s.evalU t) / (2 * eta) =
      l2Sq n s.c0 / (2 * eta) +
      t * fsum n (fun i => s.c1 i * (s.c0 i / eta)) +
      (t * t) * fsum n (fun i => s.c1 i * (s.c1 i / eta)) / 2 := by
    unfold l2Sq dot AffineSeg.evalU
    have hdiv1 : fsum n (fun i => (s.c0 i + t * s.c1 i) * (s.c0 i + t * s.c1 i)) / (2 * eta) =
        fsum n (fun i => ((s.c0 i + t * s.c1 i) * (s.c0 i + t * s.c1 i)) / (2 * eta)) := by
      have hm : fsum n (fun i => ((s.c0 i + t * s.c1 i) * (s.c0 i + t * s.c1 i)) / (2 * eta)) =
          (1 / (2 * eta)) * fsum n (fun i => (s.c0 i + t * s.c1 i) * (s.c0 i + t * s.c1 i)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hm]; grind
    have hdiv2 : fsum n (fun i => s.c0 i * s.c0 i) / (2 * eta) =
        fsum n (fun i => (s.c0 i * s.c0 i) / (2 * eta)) := by
      have hm : fsum n (fun i => (s.c0 i * s.c0 i) / (2 * eta)) =
          (1 / (2 * eta)) * fsum n (fun i => s.c0 i * s.c0 i) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [hm]; grind
    have hdiv3 : (t * t) * fsum n (fun i => s.c1 i * (s.c1 i / eta)) / 2 =
        fsum n (fun i => ((t * t) / 2) * (s.c1 i * (s.c1 i / eta))) := by
      rw [fsum_mul_left]; grind
    rw [hdiv1, hdiv2, hdiv3, ← fsum_mul_left, ← fsum_add, ← fsum_add]
    apply fsum_congr; intro i; grind
  have hlin_eq : dot n s.c1 (matVec n A p.val) - fsum n (fun i => s.c1 i * (s.c0 i / eta)) = 0 := by
    unfold dot
    rw [← fsum_sub]
    have hcon : fsum n (fun i => s.c1 i * matVec n A p.val i - s.c1 i * (s.c0 i / eta)) =
        fsum n (fun i => s.c1 i * (matVec n A p.val i - s.c0 i / eta)) := by
      apply fsum_congr; intro i; grind
    rw [hcon, hzero0]
  have hquad_eq : 2 * dot n (matVec n (symPart n A) p.val) s.c1 +
      fsum n (fun i => s.c1 i * (s.c1 i / eta)) = 0 := by
    unfold dot
    rw [← fsum_mul_left, ← fsum_add]
    have hcon : fsum n (fun i => 2 * (matVec n (symPart n A) p.val i * s.c1 i) +
        s.c1 i * (s.c1 i / eta)) =
        fsum n (fun i => s.c1 i * (2 * matVec n (symPart n A) p.val i + s.c1 i / eta)) := by
      apply fsum_congr; intro i; grind
    rw [hcon, hzero1]
  unfold smoothedObj segMPoly
  simp only [eval]
  rw [hexp_dot, hexp_l2]
  grind

/-- On `[s.a, s.b]`, `eval (segMPoly s) t` equals the exact pointwise optimum `polyMOpt t`. -/
theorem eval_segMPoly_eq_polyMOpt {n : Nat} (hn : 0 < n) {A : Fin n → Fin n → Rat} {eta : Rat}
    (heta : 0 < eta) {p : Simplex n} {s : AffineSeg n}
    (hv : SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s)
    {t : Rat} (ha : s.a ≤ t) (hb : t ≤ s.b) :
    eval (segMPoly n A eta p s) t = polyMOpt n hn A eta p t := by
  rw [eval_segMPoly_eq_smoothedObj heta hv t]
  unfold polyMOpt smoothedObj l2Sq dot
  have hu := segValid_evalU_eq_polyUOpt hn heta hv ha hb
  have h1 : fsum n (fun i => s.evalU t i * rotMatVec n A t p.val i) =
      fsum n (fun i => (polyUOpt n hn A eta p t).val i * rotMatVec n A t p.val i) := by
    apply fsum_congr; intro i; rw [hu i]
  have h2 : fsum n (fun i => s.evalU t i * s.evalU t i) =
      fsum n (fun i => (polyUOpt n hn A eta p t).val i * (polyUOpt n hn A eta p t).val i) := by
    apply fsum_congr; intro i; rw [hu i]
  rw [h1, h2]

/-! ## Section 3: Exact 3-Piece Polynomial Potential, Gradient, IBP, Euler, and `ℓ₁`-Smoothness -/

/-- Full active-set sweep partition of `[0, 1]` for strategy `p`. -/
def polyAllSegs (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) : List (AffineSeg n) :=
  activeSetSweep n hn (sweepAlpha n A eta p) (sweepBeta n A eta p)

/-- Clipped trajectory segments on piece `r ∈ {0, 1, 2}`. -/
def polyPieceSegs (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (r : Fin 3) : List (AffineSeg n) :=
  clipSegs (pieceLo r) (pieceHi r) (polyAllSegs n hn A eta p)

theorem polyAllSegs_covers (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) :
    Covers (·.a) (·.b) 0 (polyAllSegs n hn A eta p) 1 :=
  (activeSetSweep_spec n hn (sweepAlpha n A eta p) (sweepBeta n A eta p)).1

theorem polyAllSegs_valid (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) :
    ∀ s ∈ polyAllSegs n hn A eta p,
      SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s :=
  (activeSetSweep_spec n hn (sweepAlpha n A eta p) (sweepBeta n A eta p)).2.1

theorem pieceLo_le_pieceHi (r : Fin 3) :
    0 ≤ pieceLo r ∧ pieceLo r ≤ pieceHi r ∧ pieceHi r ≤ 1 := by
  rcases r with ⟨i, hi⟩
  match i with
  | 0 => unfold pieceLo pieceHi L1; grind
  | 1 => unfold pieceLo pieceHi L1 T1_KNOT; grind
  | 2 => unfold pieceLo pieceHi T1_KNOT; grind

theorem polyPieceSegs_covers (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (r : Fin 3) :
    Covers (·.a) (·.b) (pieceLo r) (polyPieceSegs n hn A eta p r) (pieceHi r) := by
  have hb := pieceLo_le_pieceHi r
  exact clipSegs_covers (polyAllSegs_covers n hn A eta p) hb.1 hb.2.1 hb.2.2

theorem polyPieceSegs_valid (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (r : Fin 3) :
    ∀ s ∈ polyPieceSegs n hn A eta p r,
      SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s :=
  clipSegs_valid (pieceLo r) (pieceHi r) (polyAllSegs_valid n hn A eta p)

/-- Exact polynomial coordinate integral `∫_{s.a}^{s.b} F(t) u_s(t)_i dt`. -/
def segIntU {n : Nat} (F : Poly) (s : AffineSeg n) (i : Fin n) : Rat :=
  s.c0 i * int F s.a s.b + s.c1 i * int (mul F [0, 1]) s.a s.b

/-- Sum of `segIntU` over a segment list. -/
def listIntU {n : Nat} (F : Poly) (segs : List (AffineSeg n)) (i : Fin n) : Rat :=
  sum1 segs (fun s => segIntU F s i)

theorem segIntU_eq_int {n : Nat} (F : Poly) (s : AffineSeg n) (i : Fin n) :
    segIntU F s i = int (mul F [s.c0 i, s.c1 i]) s.a s.b := by
  unfold segIntU
  have hrew : int (mul F [s.c0 i, s.c1 i]) s.a s.b =
      int (add (Poly.scale (s.c0 i) F) (Poly.scale (s.c1 i) (mul F [0, 1]))) s.a s.b := by
    apply int_congr; intro x
    rw [eval_mul, eval_add, eval_scale, eval_scale, eval_mul]
    have h1 : eval [s.c0 i, s.c1 i] x = s.c0 i + x * s.c1 i := by simp [eval]; grind
    have h2 : eval [0, 1] x = x := by simp [eval]; grind
    rw [h1, h2]; grind
  rw [hrew, int_add, int_scale, int_scale]

theorem segIntU_nonneg {n : Nat} {alpha beta : Fin n → Rat} (F : Poly) (s : AffineSeg n)
    (hv : SegValid n alpha beta s) (hF : ∀ t, s.a ≤ t → t ≤ s.b → 0 ≤ eval F t) (i : Fin n) :
    0 ≤ segIntU F s i := by
  rw [segIntU_eq_int]
  apply int_nonneg_of_pointwise _ s.a s.b hv.hab
  intro t ht0 ht1
  rw [eval_mul]
  have hlin : eval [s.c0 i, s.c1 i] t = s.evalU t i := by
    unfold AffineSeg.evalU; simp [eval]; grind
  rw [hlin]
  exact Rat.mul_nonneg (hF t ht0 ht1) (hv.evalU_nonneg ht0 ht1 i)

theorem listIntU_nonneg {n : Nat} {alpha beta : Fin n → Rat} (F : Poly)
    {u v : Rat} {segs : List (AffineSeg n)}
    (hcov : Covers (·.a) (·.b) u segs v)
    (hval : ∀ s ∈ segs, SegValid n alpha beta s)
    (hF : ∀ t, u ≤ t → t ≤ v → 0 ≤ eval F t) (i : Fin n) :
    0 ≤ listIntU F segs i := by
  unfold listIntU
  have h0 : ∀ l : List (AffineSeg n), sum1 l (fun _ => (0 : Rat)) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ rest ih => rw [sum1_cons, ih]; grind
  rw [← h0 segs]
  apply sum1_le; intro s hs
  have hb := hcov.mem_bounds s hs
  exact segIntU_nonneg F s (hval s hs) (fun t ht0 ht1 => hF t (by grind) (by grind)) i

theorem fsum_segIntU {n : Nat} {alpha beta : Fin n → Rat} (F : Poly) (s : AffineSeg n)
    (hv : SegValid n alpha beta s) :
    fsum n (segIntU F s) = int F s.a s.b := by
  unfold segIntU
  rw [fsum_add, fsum_mul_right, fsum_mul_right, hv.hc0_sum, hv.hc1_sum]
  grind

theorem fsum_listIntU {n : Nat} {alpha beta : Fin n → Rat} (F : Poly)
    {u v : Rat} {segs : List (AffineSeg n)}
    (hcov : Covers (·.a) (·.b) u segs v)
    (hval : ∀ s ∈ segs, SegValid n alpha beta s) :
    fsum n (listIntU F segs) = int F u v := by
  unfold listIntU
  rw [fsum_sum1]
  have hcon : sum1 segs (fun s => fsum n (segIntU F s)) = sum1 segs (fun s => int F s.a s.b) := by
    apply sum1_congr; intro s hs; exact fsum_segIntU F s (hval s hs)
  rw [hcon]
  exact hcov.sum1_telescope (fun a b => int F a b) (fun a => int_self F a)
    (fun a m b _ _ => int_split F a m b)

theorem segIntU_zero {n : Nat} (F : Poly) (i : Fin n) (s : AffineSeg n) (h : s.a = s.b) :
    segIntU F s i = 0 := by
  unfold segIntU; rw [h, int_self, int_self]; grind

theorem segIntU_split {n : Nat} (F : Poly) (i : Fin n) (s : AffineSeg n) (m : Rat)
    (_ : s.a ≤ m) (_ : m ≤ s.b) :
    segIntU F { s with b := m } i + segIntU F { s with a := m } i = segIntU F s i := by
  unfold segIntU
  have h1 := int_split F s.a m s.b
  have h2 := int_split (mul F [0, 1]) s.a m s.b
  dsimp only; grind

/-- **Partition-refinement invariance**: any two valid KKT partitions of `[u, v]` for the
same `(A, η, p)` produce identical exact polynomial coordinate integrals `listIntU`. -/
theorem listIntU_eq_of_covers_valid {n : Nat} (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (eta : Rat) (heta : 0 < eta) (p : Simplex n) (F : Poly)
    {u v : Rat} {xs ys : List (AffineSeg n)}
    (hx : Covers (·.a) (·.b) u xs v) (hy : Covers (·.a) (·.b) u ys v)
    (hvx : ∀ s ∈ xs, SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s)
    (hvy : ∀ s ∈ ys, SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s)
    (i : Fin n) :
    listIntU F xs i = listIntU F ys i := by
  unfold listIntU
  rw [← mergeSegs_sum_left (fun s => segIntU F s i) (segIntU_zero F i) (segIntU_split F i) hx hy]
  rw [← mergeSegs_sum_right (fun s => segIntU F s i) (segIntU_zero F i) (segIntU_split F i) hx hy]
  have hms := mergeSegs_spec hx hy hvx hvy
  apply sum1_congr; intro pair hp
  have ⟨ha_eq, hb_eq, hv1, hv2⟩ := hms.2 pair hp
  rw [segIntU_eq_int, segIntU_eq_int, ← ha_eq, ← hb_eq]
  apply int_eq_of_pointwise_on _ _ pair.1.a pair.1.b hv1.hab
  intro t ht0 ht1
  rw [eval_mul, eval_mul]
  have h1 : eval [pair.1.c0 i, pair.1.c1 i] t = pair.1.evalU t i := by
    unfold AffineSeg.evalU; simp [eval]; grind
  have h2 : eval [pair.2.c0 i, pair.2.c1 i] t = pair.2.evalU t i := by
    unfold AffineSeg.evalU; simp [eval]; grind
  have hu1 := segValid_evalU_eq_polyUOpt hn heta hv1 ht0 ht1 i
  have hu2 := segValid_evalU_eq_polyUOpt hn heta hv2 (by rw [← ha_eq]; exact ht0) (by rw [← hb_eq]; exact ht1) i
  rw [h1, h2, hu1, hu2]

/-- Integral part of the smoothed 3-piece potential `∫_0^1 w(t) M_t^{(η)}(p) dt`. -/
def polyFInt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) : Rat :=
  sum1 (polyPieceSegs n hn A eta p 0) (fun s => int (mul w1_global (segMPoly n A eta p s)) s.a s.b) +
  sum1 (polyPieceSegs n hn A eta p 1) (fun s => int (mul w2_global (segMPoly n A eta p s)) s.a s.b) +
  sum1 (polyPieceSegs n hn A eta p 2) (fun s => int (mul w3_global (segMPoly n A eta p s)) s.a s.b)

/-- Full smoothed 3-piece potential including the `t = 1` endpoint atom `P_3(1) M_1^{(η)}(p)`. -/
def polyF (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) : Rat :=
  polyFInt n hn A eta p + eval P3_global 1 * polyMOpt n hn A eta p 1

/-- Smoothed potential `Φ_P^{(η)}(p) = F_P^{(η)}(p) - (1/2) p^T S p`. -/
def polyPhi (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) : Rat :=
  polyF n hn A eta p - bilin n (symPart n A) p.val p.val / 2

/-- Moment vector `v_1 = ∫_0^1 (1 - t) w(t) u(t) dt`. -/
def polyV1 (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  listIntU (mul w1_global [1, -1]) (polyPieceSegs n hn A eta p 0) i +
  listIntU (mul w2_global [1, -1]) (polyPieceSegs n hn A eta p 1) i +
  listIntU (mul w3_global [1, -1]) (polyPieceSegs n hn A eta p 2) i

/-- Moment vector `v_2 = ∫_0^1 t w(t) u(t) dt`. -/
def polyV2 (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  listIntU (mul w1_global [0, 1]) (polyPieceSegs n hn A eta p 0) i +
  listIntU (mul w2_global [0, 1]) (polyPieceSegs n hn A eta p 1) i +
  listIntU (mul w3_global [0, 1]) (polyPieceSegs n hn A eta p 2) i

/-- Integral gradient part `g_int = A^T v_1 - A v_2 = ∫_0^1 w(t) R_t^T u(t) dt`. -/
def polyGInt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  matTVec n A (polyV1 n hn A eta p) i - matVec n A (polyV2 n hn A eta p) i

/-- Endpoint atom gradient `g_atom = P_3(1) R_1^T u^*(1) = -P_3(1) A u^*(1)`. -/
def polyGAtom (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  eval P3_global 1 * rotMatTVec n A 1 (polyUOpt n hn A eta p 1).val i

/-- Exact gradient `∇F_P^{(η)}(p) = g_int + g_atom`. -/
def polyGF (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  polyGInt n hn A eta p i + polyGAtom n hn A eta p i

/-- Exact gradient `∇Φ_P^{(η)}(p) = ∇F_P^{(η)}(p) - S p`. -/
def polyGradPhi (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  polyGF n hn A eta p i - matVec n (symPart n A) p.val i

/-- Survival-weighted strategy coordinates `q_P = 2 ∫_0^1 P(t) u(t) dt`. -/
def polyQSurvivalVal (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (i : Fin n) : Rat :=
  2 * (listIntU P1_global (polyPieceSegs n hn A eta p 0) i +
       listIntU P2_global (polyPieceSegs n hn A eta p 1) i +
       listIntU P3_global (polyPieceSegs n hn A eta p 2) i)

/-- Survival-weighted strategy `q_P ∈ Δ_n`. -/
def polyQSurvival (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) : Simplex n where
  val := polyQSurvivalVal n hn A eta p
  nonneg := fun i => by
    unfold polyQSurvivalVal
    have h0 : 0 ≤ listIntU P1_global (polyPieceSegs n hn A eta p 0) i :=
      listIntU_nonneg P1_global (polyPieceSegs_covers n hn A eta p 0)
        (polyPieceSegs_valid n hn A eta p 0)
        (fun t ht0 ht1 => by have := P1_global_pos ht0 ht1; grind) i
    have h1 : 0 ≤ listIntU P2_global (polyPieceSegs n hn A eta p 1) i :=
      listIntU_nonneg P2_global (polyPieceSegs_covers n hn A eta p 1)
        (polyPieceSegs_valid n hn A eta p 1)
        (fun t ht0 ht1 => by have := P2_global_pos ht0 ht1; grind) i
    have h2 : 0 ≤ listIntU P3_global (polyPieceSegs n hn A eta p 2) i :=
      listIntU_nonneg P3_global (polyPieceSegs_covers n hn A eta p 2)
        (polyPieceSegs_valid n hn A eta p 2)
        (fun t ht0 ht1 => by have := P3_global_pos ht0 ht1; grind) i
    grind
  sum_eq_one := by
    unfold polyQSurvivalVal
    rw [fsum_mul_left, fsum_add, fsum_add]
    rw [fsum_listIntU P1_global (polyPieceSegs_covers n hn A eta p 0) (polyPieceSegs_valid n hn A eta p 0)]
    rw [fsum_listIntU P2_global (polyPieceSegs_covers n hn A eta p 1) (polyPieceSegs_valid n hn A eta p 1)]
    rw [fsum_listIntU P3_global (polyPieceSegs_covers n hn A eta p 2) (polyPieceSegs_valid n hn A eta p 2)]
    change 2 * (int P1_global 0 L1 + int P2_global L1 T1_KNOT + int P3_global T1_KNOT 1) = 1
    rw [int_P_total]; grind

/-- Polynomial representing `⟨R_t^T u_s(t), d⟩ = (1 - t) ⟨u_s(t), A d⟩ - t ⟨u_s(t), A^T d⟩`. -/
def segRotDotPoly (n : Nat) (A : Fin n → Fin n → Rat) (s : AffineSeg n) (d : Fin n → Rat) : Poly :=
  sub (mul [1, -1] [dot n s.c0 (matVec n A d), dot n s.c1 (matVec n A d)])
      (mul [0, 1] [dot n s.c0 (matTVec n A d), dot n s.c1 (matTVec n A d)])

theorem eval_segRotDotPoly (n : Nat) (A : Fin n → Fin n → Rat) (s : AffineSeg n)
    (d : Fin n → Rat) (t : Rat) :
    eval (segRotDotPoly n A s d) t = dot n (rotMatTVec n A t (s.evalU t)) d := by
  rw [dot_rotMatTVec]
  unfold segRotDotPoly
  rw [eval_sub, eval_mul, eval_mul]
  have h1 : eval [1, -1] t = 1 - t := by simp [eval]; grind
  have h2 : eval [0, 1] t = t := by simp [eval]; grind
  have h3 : eval [dot n s.c0 (matVec n A d), dot n s.c1 (matVec n A d)] t =
      dot n (s.evalU t) (matVec n A d) := by
    simp [eval, Rat.add_zero]; unfold dot AffineSeg.evalU
    rw [← fsum_mul_left, ← fsum_add]; apply fsum_congr; intro i; grind
  have h4 : eval [dot n s.c0 (matTVec n A d), dot n s.c1 (matTVec n A d)] t =
      dot n (s.evalU t) (matTVec n A d) := by
    simp [eval, Rat.add_zero]; unfold dot AffineSeg.evalU
    rw [← fsum_mul_left, ← fsum_add]; apply fsum_congr; intro i; grind
  rw [h1, h2, h3, h4]
  unfold dot rotMatVec
  rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_sub]
  apply fsum_congr; intro i; grind

theorem dot_segIntU (n : Nat) (F : Poly) (s : AffineSeg n) (v : Fin n → Rat) :
    dot n (segIntU F s) v = int (mul F [dot n s.c0 v, dot n s.c1 v]) s.a s.b := by
  have h1 : dot n (segIntU F s) v =
      dot n s.c0 v * int F s.a s.b + dot n s.c1 v * int (mul F [0, 1]) s.a s.b := by
    unfold dot segIntU
    rw [← fsum_mul_right, ← fsum_mul_right, ← fsum_add]
    apply fsum_congr; intro i; grind
  rw [h1]
  have h2 : int (mul F [dot n s.c0 v, dot n s.c1 v]) s.a s.b =
      int (add (Poly.scale (dot n s.c0 v) F) (Poly.scale (dot n s.c1 v) (mul F [0, 1]))) s.a s.b := by
    apply int_congr; intro x
    rw [eval_mul, eval_add, eval_scale, eval_scale, eval_mul]
    have ha : eval [dot n s.c0 v, dot n s.c1 v] x = dot n s.c0 v + x * dot n s.c1 v := by
      simp [eval]; grind
    have hb : eval [0, 1] x = x := by simp [eval]; grind
    rw [ha, hb]; grind
  rw [h2, int_add, int_scale, int_scale]

theorem dot_listIntU (n : Nat) (F : Poly) (segs : List (AffineSeg n)) (v : Fin n → Rat) :
    dot n (listIntU F segs) v =
      sum1 segs (fun s => int (mul F [dot n s.c0 v, dot n s.c1 v]) s.a s.b) := by
  unfold dot listIntU
  have h1 : fsum n (fun i => sum1 segs (fun s => segIntU F s i) * v i) =
      fsum n (fun i => sum1 segs (fun s => segIntU F s i * v i)) := by
    apply fsum_congr; intro i
    induction segs with
    | nil => simp [sum1_nil]
    | cons x rest ih => simp only [sum1_cons]; grind
  rw [h1, fsum_sum1]
  apply sum1_congr; intro s _
  exact dot_segIntU n F s v

/-- Exact integral representation of `⟨g_int, d⟩` across all 3 pieces. -/
theorem dot_polyGInt_eq (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (d : Fin n → Rat) :
    dot n (polyGInt n hn A eta p) d =
      sum1 (polyPieceSegs n hn A eta p 0) (fun s => int (mul w1_global (segRotDotPoly n A s d)) s.a s.b) +
      sum1 (polyPieceSegs n hn A eta p 1) (fun s => int (mul w2_global (segRotDotPoly n A s d)) s.a s.b) +
      sum1 (polyPieceSegs n hn A eta p 2) (fun s => int (mul w3_global (segRotDotPoly n A s d)) s.a s.b) := by
  have hmat : dot n (matVec n A (polyV2 n hn A eta p)) d =
      dot n (polyV2 n hn A eta p) (matTVec n A d) := by
    rw [dot_comm]
    change bilin n A d (polyV2 n hn A eta p) = _
    rw [← dot_matTVec, dot_comm]
  unfold polyGInt
  rw [dot_sub_left, dot_matTVec, hmat]
  change dot n (polyV1 n hn A eta p) (matVec n A d) -
      dot n (polyV2 n hn A eta p) (matTVec n A d) = _
  unfold polyV1 polyV2
  rw [dot_add_left, dot_add_left, dot_add_left, dot_add_left]
  rw [dot_listIntU, dot_listIntU, dot_listIntU, dot_listIntU, dot_listIntU, dot_listIntU]
  have hcomb : ∀ (w : Poly) (segs : List (AffineSeg n)),
      sum1 segs (fun s => int (mul (mul w [1, -1]) [dot n s.c0 (matVec n A d), dot n s.c1 (matVec n A d)]) s.a s.b) -
      sum1 segs (fun s => int (mul (mul w [0, 1]) [dot n s.c0 (matTVec n A d), dot n s.c1 (matTVec n A d)]) s.a s.b) =
      sum1 segs (fun s => int (mul w (segRotDotPoly n A s d)) s.a s.b) := by
    intro w segs
    rw [← sum1_sub]
    apply sum1_congr; intro s _
    rw [← int_sub]
    apply int_congr; intro x
    unfold segRotDotPoly
    rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, eval_mul, eval_sub, eval_mul, eval_mul]
    grind
  have hc0 := hcomb w1_global (polyPieceSegs n hn A eta p 0)
  have hc1 := hcomb w2_global (polyPieceSegs n hn A eta p 1)
  have hc2 := hcomb w3_global (polyPieceSegs n hn A eta p 2)
  grind

/-- **Exact Polynomial Integration by Parts** (zero defect, exact atom cancellation):
`F_P^{(η)}(p) + ⟨S p, q_P⟩ = M_0^{(η)}(p)`. -/
theorem polyF_ibp_exact (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (heta : 0 < eta) (p : Simplex n) :
    polyF n hn A eta p + dot n (matVec n (symPart n A) p.val) (polyQSurvival n hn A eta p).val =
      polyMOpt n hn A eta p 0 := by
  have hpiece : ∀ (r : Fin 3),
      sum1 (polyPieceSegs n hn A eta p r)
        (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) +
      2 * dot n (matVec n (symPart n A) p.val)
        (listIntU (pieceP r) (polyPieceSegs n hn A eta p r)) =
      eval (pieceP r) (pieceLo r) * polyMOpt n hn A eta p (pieceLo r) -
      eval (pieceP r) (pieceHi r) * polyMOpt n hn A eta p (pieceHi r) := by
    intro r
    have hcov := polyPieceSegs_covers n hn A eta p r
    have hval := polyPieceSegs_valid n hn A eta p r
    rw [dot_comm, dot_listIntU, ← sum1_scale, ← sum1_add]
    have hcon : sum1 (polyPieceSegs n hn A eta p r) (fun s =>
          int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b +
          2 * int (mul (pieceP r) [dot n s.c0 (matVec n (symPart n A) p.val),
                                   dot n s.c1 (matVec n (symPart n A) p.val)]) s.a s.b) =
        sum1 (polyPieceSegs n hn A eta p r) (fun s =>
          eval (pieceP r) s.a * polyMOpt n hn A eta p s.a -
          eval (pieceP r) s.b * polyMOpt n hn A eta p s.b) := by
      apply sum1_congr; intro s hs
      have hvs := hval s hs
      have hw_def : pieceW r = neg (deriv (pieceP r)) := by
        rcases r with ⟨i, hi⟩
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      rw [hw_def, int_ibp]
      have hMa := eval_segMPoly_eq_polyMOpt hn heta hvs Rat.le_refl hvs.hab
      have hMb := eval_segMPoly_eq_polyMOpt hn heta hvs hvs.hab Rat.le_refl
      rw [hMa, hMb]
      have hderiv_int : int (mul (pieceP r) (deriv (segMPoly n A eta p s))) s.a s.b +
          2 * int (mul (pieceP r) [dot n s.c0 (matVec n (symPart n A) p.val),
                                   dot n s.c1 (matVec n (symPart n A) p.val)]) s.a s.b = 0 := by
        rw [← int_scale, ← int_add]
        have hz : int (add (mul (pieceP r) (deriv (segMPoly n A eta p s)))
            (Poly.scale 2 (mul (pieceP r) [dot n s.c0 (matVec n (symPart n A) p.val),
                                           dot n s.c1 (matVec n (symPart n A) p.val)]))) s.a s.b =
            int [] s.a s.b := by
          apply int_congr; intro x
          rw [eval_add, eval_mul, eval_deriv_segMPoly, eval_scale, eval_mul]
          have hlin : eval [dot n s.c0 (matVec n (symPart n A) p.val),
                            dot n s.c1 (matVec n (symPart n A) p.val)] x =
              dot n (matVec n (symPart n A) p.val) (s.evalU x) := by
            simp [eval, Rat.add_zero]; unfold dot AffineSeg.evalU
            rw [← fsum_mul_left, ← fsum_add]; apply fsum_congr; intro i; grind
          rw [hlin]; simp [eval]; grind
        rw [hz, int_zero]
      grind
    rw [hcon]
    exact hcov.sum1_telescope
      (fun a b => eval (pieceP r) a * polyMOpt n hn A eta p a -
                  eval (pieceP r) b * polyMOpt n hn A eta p b)
      (fun a => by grind)
      (fun a m b _ _ => by grind)
  have h0 := hpiece 0
  have h1 := hpiece 1
  have h2 := hpiece 2
  dsimp only [pieceP, pieceW, pieceLo, pieceHi] at h0 h1 h2
  have hq : dot n (matVec n (symPart n A) p.val) (polyQSurvival n hn A eta p).val =
      2 * dot n (matVec n (symPart n A) p.val) (listIntU P1_global (polyPieceSegs n hn A eta p 0)) +
      2 * dot n (matVec n (symPart n A) p.val) (listIntU P2_global (polyPieceSegs n hn A eta p 1)) +
      2 * dot n (matVec n (symPart n A) p.val) (listIntU P3_global (polyPieceSegs n hn A eta p 2)) := by
    change dot n (matVec n (symPart n A) p.val) (polyQSurvivalVal n hn A eta p) = _
    unfold polyQSurvivalVal dot
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_mul_left, ← fsum_add, ← fsum_add]
    apply fsum_congr; intro i; grind
  unfold polyF polyFInt
  rw [hq]
  rw [eval_P1_global_0] at h0
  rw [eval_P_join_L1] at h1
  rw [eval_P_join_T1] at h2
  have hlin : ∀ (a0 a1 a2 b0 b1 b2 p1 p2 p3 m0 m1 m2 m3 : Rat),
      a0 + b0 = 1 * m0 - p1 * m1 →
      a1 + b1 = p1 * m1 - p2 * m2 →
      a2 + b2 = p2 * m2 - p3 * m3 →
      ((a0 + a1) + a2) + p3 * m3 + ((b0 + b1) + b2) = m0 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; grind
  exact hlin _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2

/-- **Smoothed Euler inequality**: `F_P^{(η)}(p) ≤ ⟨∇F_P^{(η)}(p), p⟩`. -/
theorem polyF_le_dot_polyGF (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (heta : 0 < eta) (p : Simplex n) :
    polyF n hn A eta p ≤ dot n (polyGF n hn A eta p) p.val := by
  have hpiece : ∀ (r : Fin 3),
      sum1 (polyPieceSegs n hn A eta p r)
        (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) ≤
      sum1 (polyPieceSegs n hn A eta p r)
        (fun s => int (mul (pieceW r) (segRotDotPoly n A s p.val)) s.a s.b) := by
    intro r
    have hcov := polyPieceSegs_covers n hn A eta p r
    have hval := polyPieceSegs_valid n hn A eta p r
    apply sum1_le; intro s hs
    have hb := hcov.mem_bounds s hs
    have hvs := hval s hs
    apply int_le_of_pointwise _ _ s.a s.b hvs.hab
    intro t ht0 ht1
    rw [eval_mul, eval_mul, eval_segMPoly_eq_smoothedObj heta hvs t, eval_segRotDotPoly, dot_rotMatTVec]
    have htr0 : pieceLo r ≤ t := by grind
    have htr1 : t ≤ pieceHi r := by grind
    have hw : 0 ≤ eval (pieceW r) t := by
      have := pieceW_pos r htr0 htr1; grind
    have hl2 : 0 ≤ l2Sq n (s.evalU t) / (2 * eta) :=
      rat_div_nonneg (l2Sq_nonneg n _) (by grind)
    unfold smoothedObj
    have hmul := Rat.mul_nonneg hw hl2
    grind
  have hatom : eval P3_global 1 * polyMOpt n hn A eta p 1 ≤
      dot n (polyGAtom n hn A eta p) p.val := by
    have hdot : dot n (polyGAtom n hn A eta p) p.val =
        eval P3_global 1 * dot n (polyUOpt n hn A eta p 1).val (rotMatVec n A 1 p.val) := by
      rw [← dot_rotMatTVec]
      unfold polyGAtom dot
      rw [← fsum_mul_left]
      apply fsum_congr; intro i; grind
    rw [hdot]
    unfold polyMOpt smoothedObj
    have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
    have hl2 : 0 ≤ l2Sq n (polyUOpt n hn A eta p 1).val / (2 * eta) :=
      rat_div_nonneg (l2Sq_nonneg n _) (by grind)
    have := Rat.mul_nonneg hP3 hl2
    grind
  have h0 := hpiece 0
  have h1 := hpiece 1
  have h2 := hpiece 2
  dsimp only [pieceW] at h0 h1 h2
  unfold polyF polyFInt polyGF
  rw [dot_add_left, dot_polyGInt_eq]
  have hadd : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Rat),
      x0 ≤ y0 → x1 ≤ y1 → x2 ≤ y2 → x3 ≤ y3 →
      ((x0 + x1) + x2) + x3 ≤ ((y0 + y1) + y2) + y3 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _; grind
  exact hadd _ _ _ _ _ _ _ _ h0 h1 h2 hatom

/-- Endpoint atom nonpositivity: `⟨g_atom, q⟩ ≤ 0` for all `q ∈ Δ_n` when `A ≥ 0`. -/
theorem polyGAtom_dot_nonpos (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (eta : Rat) (p q : Simplex n) :
    dot n (polyGAtom n hn A eta p) q.val ≤ 0 := by
  have hrew : dot n (polyGAtom n hn A eta p) q.val =
      -eval P3_global 1 * bilin n A q.val (polyUOpt n hn A eta p 1).val := by
    unfold polyGAtom bilin dot
    rw [← fsum_mul_left]
    apply fsum_congr; intro i
    unfold rotMatTVec; grind
  have hbilin : 0 ≤ bilin n A q.val (polyUOpt n hn A eta p 1).val := by
    unfold bilin dot
    apply fsum_nonneg; intro i
    apply Rat.mul_nonneg (q.nonneg i)
    unfold matVec; apply fsum_nonneg; intro j
    exact Rat.mul_nonneg (hA0 i j) ((polyUOpt n hn A eta p 1).nonneg j)
  have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
  rw [hrew]
  have := Rat.mul_nonneg hP3 hbilin
  grind

/-- **Exact-IBP Regret Reduction**:
`Reg(p) ≤ ⟨g_int, q_P⟩ + fwGap(∇Φ(p), p, q_P) + 1 / (2η)` with zero IBP defect. -/
theorem poly_regret_le_gradInt_q (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (eta : Rat) (heta : 0 < eta) (p : Simplex n) :
    symRegret n hn A p ≤
      dot n (polyGInt n hn A eta p) (polyQSurvival n hn A eta p).val +
      fwGap n (polyGradPhi n hn A eta p) p (polyQSurvival n hn A eta p) +
      1 / (2 * eta) := by
  have hM0 : maxVec n hn (matVec n A p.val) - 1 / (2 * eta) ≤ polyMOpt n hn A eta p 0 := by
    have hopt0 := polyUOpt_isSmoothedOpt n hn A eta heta p 0
    have hrot0 : ∀ i, rotMatVec n A 0 p.val i = matVec n A p.val i := by
      intro i; unfold rotMatVec; grind
    have hle : ∀ i : Fin n, matVec n A p.val i ≤ polyMOpt n hn A eta p 0 + 1 / (2 * eta) := by
      intro i
      have hs := smoothed_support_ge_hard_sub n eta heta (rotMatVec n A 0 p.val)
        (polyUOpt n hn A eta p 0) hopt0 (simplexVertex n i)
      have hdot : dot n (rotMatVec n A 0 p.val) (simplexVertex n i).val = matVec n A p.val i := by
        unfold dot simplexVertex
        have hrew : fsum n (fun j => rotMatVec n A 0 p.val j * (if j = i then (1 : Rat) else 0)) =
            fsum n (fun j => if j = i then matVec n A p.val i else 0) := by
          apply fsum_congr; intro j; split
          · rename_i h; subst h; rw [hrot0]; grind
          · grind
        rw [hrew, fsum_ite_eq]
      rw [dot_comm, hdot] at hs
      unfold polyMOpt; grind
    have hm := maxVec_le n hn (matVec n A p.val) (polyMOpt n hn A eta p 0 + 1 / (2 * eta)) hle
    grind
  have hibp := polyF_ibp_exact n hn A eta heta p
  have heuler := polyF_le_dot_polyGF n hn A eta heta p
  have hatom := polyGAtom_dot_nonpos n hn A hA0 eta p (polyQSurvival n hn A eta p)
  have hsym := bilin_symPart_diag n A p.val
  have hgap :
      fwGap n (polyGradPhi n hn A eta p) p (polyQSurvival n hn A eta p) =
      dot n (polyGF n hn A eta p) p.val -
      dot n (polyGF n hn A eta p) (polyQSurvival n hn A eta p).val -
      bilin n A p.val p.val +
      dot n (matVec n (symPart n A) p.val) (polyQSurvival n hn A eta p).val := by
    unfold fwGap polyGradPhi
    rw [dot_sub_left, dot_sub_right, dot_sub_right]
    have hdiag : dot n (matVec n (symPart n A) p.val) p.val = bilin n (symPart n A) p.val p.val := by
      rw [dot_comm]; rfl
    rw [hdiag, hsym]; grind
  have hgf_q : dot n (polyGF n hn A eta p) (polyQSurvival n hn A eta p).val =
      dot n (polyGInt n hn A eta p) (polyQSurvival n hn A eta p).val +
      dot n (polyGAtom n hn A eta p) (polyQSurvival n hn A eta p).val := by
    unfold polyGF; exact dot_add_left n _ _ _
  unfold symRegret
  grind

/-- **Exact `ℓ₁`-Smoothness of `Φ_P^{(η)}`**:
`Φ(p₂) - Φ(p₁) - ⟨∇Φ(p₁), p₂ - p₁⟩ ≤ (L₁ / 2) ‖p₂ - p₁‖₁²` with `L₁ = η n / 4 + 1/2`. -/
theorem polyPhi_l1_smooth (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta : Rat) (heta : 0 < eta) (p1 p2 : Simplex n) :
    polyPhi n hn A eta p2 - polyPhi n hn A eta p1 -
      dot n (polyGradPhi n hn A eta p1) (fun i => p2.val i - p1.val i) ≤
      (L1_smooth n eta / 2) *
        (l1Norm n (fun i => p2.val i - p1.val i) * l1Norm n (fun i => p2.val i - p1.val i)) := by
  let d : Fin n → Rat := fun i => p2.val i - p1.val i
  let C : Rat := (eta * (n : Rat) / 8) * (l1Norm n d * l1Norm n d)
  have hpiece : ∀ (r : Fin 3),
      sum1 (polyPieceSegs n hn A eta p2 r) (fun s => int (mul (pieceW r) (segMPoly n A eta p2 s)) s.a s.b) -
      sum1 (polyPieceSegs n hn A eta p1 r) (fun s => int (mul (pieceW r) (segMPoly n A eta p1 s)) s.a s.b) -
      sum1 (polyPieceSegs n hn A eta p1 r) (fun s => int (mul (pieceW r) (segRotDotPoly n A s d)) s.a s.b) ≤
      C * int (pieceW r) (pieceLo r) (pieceHi r) := by
    intro r
    let xs1 := polyPieceSegs n hn A eta p1 r
    let xs2 := polyPieceSegs n hn A eta p2 r
    have hcov1 := polyPieceSegs_covers n hn A eta p1 r
    have hcov2 := polyPieceSegs_covers n hn A eta p2 r
    have hval1 := polyPieceSegs_valid n hn A eta p1 r
    have hval2 := polyPieceSegs_valid n hn A eta p2 r
    have hms := mergeSegs_spec hcov1 hcov2 hval1 hval2
    have hM2 := mergeSegs_sum_right
      (fun s => int (mul (pieceW r) (segMPoly n A eta p2 s)) s.a s.b)
      (fun s h => by rw [h, int_self])
      (fun s m _ _ => by dsimp only; exact int_split _ s.a m s.b) hcov1 hcov2
    have hM1 := mergeSegs_sum_left
      (fun s => int (mul (pieceW r) (segMPoly n A eta p1 s)) s.a s.b)
      (fun s h => by rw [h, int_self])
      (fun s m _ _ => by dsimp only; exact int_split _ s.a m s.b) hcov1 hcov2
    have hG1 := mergeSegs_sum_left
      (fun s => int (mul (pieceW r) (segRotDotPoly n A s d)) s.a s.b)
      (fun s h => by rw [h, int_self])
      (fun s m _ _ => by dsimp only; exact int_split _ s.a m s.b) hcov1 hcov2
    rw [← hM2, ← hM1, ← hG1, ← sum1_sub, ← sum1_sub]
    have hle : sum1 (mergeSegs xs1 xs2) (fun pair =>
          int (mul (pieceW r) (segMPoly n A eta p2 pair.2)) pair.2.a pair.2.b -
          int (mul (pieceW r) (segMPoly n A eta p1 pair.1)) pair.1.a pair.1.b -
          int (mul (pieceW r) (segRotDotPoly n A pair.1 d)) pair.1.a pair.1.b) ≤
        sum1 (mergeSegs xs1 xs2) (fun pair =>
          C * int (pieceW r) pair.1.a pair.1.b) := by
      apply sum1_le; intro pair hp
      have ⟨ha_eq, hb_eq, hv1, hv2⟩ := hms.2 pair hp
      have hbp := hms.1.mem_bounds pair hp
      have hpr := pieceLo_le_pieceHi r
      rw [← ha_eq, ← hb_eq, ← int_sub, ← int_sub, ← int_scale]
      apply int_le_of_pointwise _ _ pair.1.a pair.1.b hv1.hab
      intro t ht0 ht1
      rw [eval_sub, eval_sub, eval_mul, eval_mul, eval_mul, eval_scale]
      rw [eval_segMPoly_eq_smoothedObj heta hv2 t, eval_segMPoly_eq_smoothedObj heta hv1 t,
          eval_segRotDotPoly]
      have ht_lo : 0 ≤ t := by grind
      have ht_hi : t ≤ 1 := by grind
      have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta t heta ht_lo ht_hi p1 p2
        (hv1.evalSimplex t ht0 ht1)
        (hv2.evalSimplex t (by rw [← ha_eq]; exact ht0) (by rw [← hb_eq]; exact ht1))
        (segValid_isSmoothedOpt heta hv1 ht0 ht1)
      dsimp only [SegValid.evalSimplex] at hsm
      have htr0 : pieceLo r ≤ t := by grind
      have htr1 : t ≤ pieceHi r := by grind
      have hw : 0 ≤ eval (pieceW r) t := by
        have := pieceW_pos r htr0 htr1; grind
      have hC_ge : smoothedObj n eta (rotMatVec n A t p2.val) (pair.2.evalU t) -
          smoothedObj n eta (rotMatVec n A t p1.val) (pair.1.evalU t) -
          dot n (rotMatTVec n A t (pair.1.evalU t)) d ≤ C := hsm
      have hmul := Rat.mul_nonneg hw (show 0 ≤ C -
          (smoothedObj n eta (rotMatVec n A t p2.val) (pair.2.evalU t) -
           smoothedObj n eta (rotMatVec n A t p1.val) (pair.1.evalU t) -
           dot n (rotMatTVec n A t (pair.1.evalU t)) d) by grind)
      grind
    have htel : sum1 (mergeSegs xs1 xs2) (fun pair => C * int (pieceW r) pair.1.a pair.1.b) =
        C * int (pieceW r) (pieceLo r) (pieceHi r) := by
      rw [sum1_scale]
      congr 1
      exact hms.1.sum1_telescope (fun a b => int (pieceW r) a b)
        (fun a => int_self _ a) (fun a m b _ _ => int_split _ a m b)
    rw [htel] at hle; exact hle
  have hatom : eval P3_global 1 * polyMOpt n hn A eta p2 1 -
      eval P3_global 1 * polyMOpt n hn A eta p1 1 -
      dot n (polyGAtom n hn A eta p1) d ≤
      C * eval P3_global 1 := by
    have hdot : dot n (polyGAtom n hn A eta p1) d =
        eval P3_global 1 * dot n (rotMatTVec n A 1 (polyUOpt n hn A eta p1 1).val) d := by
      unfold polyGAtom dot
      rw [← fsum_mul_left]
      apply fsum_congr; intro i; grind
    rw [hdot]
    have hsm := smoothed_rot_l1_smooth n A hA0 hA1 eta 1 heta (by decide) Rat.le_refl p1 p2
      (polyUOpt n hn A eta p1 1) (polyUOpt n hn A eta p2 1)
      (polyUOpt_isSmoothedOpt n hn A eta heta p1 1)
    have hC_ge : smoothedObj n eta (rotMatVec n A 1 p2.val) (polyUOpt n hn A eta p2 1).val -
        smoothedObj n eta (rotMatVec n A 1 p1.val) (polyUOpt n hn A eta p1 1).val -
        dot n (rotMatTVec n A 1 (polyUOpt n hn A eta p1 1).val) d ≤ C := hsm
    have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
    unfold polyMOpt
    have hmul := Rat.mul_nonneg hP3 (show 0 ≤ C -
        (smoothedObj n eta (rotMatVec n A 1 p2.val) (polyUOpt n hn A eta p2 1).val -
         smoothedObj n eta (rotMatVec n A 1 p1.val) (polyUOpt n hn A eta p1 1).val -
         dot n (rotMatTVec n A 1 (polyUOpt n hn A eta p1 1).val) d) by grind)
    grind
  have hF_smooth : polyF n hn A eta p2 - polyF n hn A eta p1 -
      dot n (polyGF n hn A eta p1) d ≤ C := by
    have h0 := hpiece 0
    have h1 := hpiece 1
    have h2 := hpiece 2
    dsimp only [pieceW, pieceLo, pieceHi] at h0 h1 h2
    have hCsum : C * int w1_global 0 L1 + C * int w2_global L1 T1_KNOT +
        C * int w3_global T1_KNOT 1 + C * eval P3_global 1 = C := by
      have hfac : ∀ (c w1 w2 w3 p3 : Rat), w1 + w2 + w3 = 1 - p3 →
          c * w1 + c * w2 + c * w3 + c * p3 = c := by
        intro _ _ _ _ _ _; grind
      exact hfac C _ _ _ _ int_w_total
    have hcomb : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 g0 g1 g2 g3 r0 r1 r2 r3 : Rat),
        a0 - b0 - g0 ≤ r0 → a1 - b1 - g1 ≤ r1 → a2 - b2 - g2 ≤ r2 → a3 - b3 - g3 ≤ r3 →
        (((a0 + a1) + a2) + a3) - (((b0 + b1) + b2) + b3) - (((g0 + g1) + g2) + g3) ≤
          r0 + r1 + r2 + r3 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; grind
    unfold polyF polyFInt polyGF
    rw [dot_add_left, dot_polyGInt_eq]
    have hstep := hcomb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 hatom
    rw [hCsum] at hstep
    exact hstep
  have hquad_diff :
      -(bilin n (symPart n A) p2.val p2.val / 2) + bilin n (symPart n A) p1.val p1.val / 2 +
      dot n (matVec n (symPart n A) p1.val) d =
      -(1 / 2 : Rat) * bilin n (symPart n A) d d := by
    have hsym_bil : bilin n (symPart n A) p1.val p2.val = bilin n (symPart n A) p2.val p1.val := by
      have hT : (fun i j => symPart n A j i) = symPart n A := by
        funext i j; unfold symPart; grind
      have hb := bilin_transpose n (symPart n A) p1.val p2.val
      rw [hT] at hb; exact hb
    have hdot_eq : dot n (matVec n (symPart n A) p1.val) d =
        bilin n (symPart n A) p2.val p1.val - bilin n (symPart n A) p1.val p1.val := by
      rw [dot_comm]; unfold d; rw [dot_sub_left]; rfl
    have hdd : bilin n (symPart n A) d d =
        bilin n (symPart n A) p2.val p2.val - bilin n (symPart n A) p2.val p1.val -
        bilin n (symPart n A) p1.val p2.val + bilin n (symPart n A) p1.val p1.val := by
      unfold bilin dot matVec d
      have hinner : ∀ i, fsum n (fun j => symPart n A i j * (p2.val j - p1.val j)) =
          fsum n (fun j => symPart n A i j * p2.val j) -
          fsum n (fun j => symPart n A i j * p1.val j) := by
        intro i; rw [← fsum_sub]; apply fsum_congr; intro j; grind
      have h1 : fsum n (fun i => (p2.val i - p1.val i) *
            fsum n (fun j => symPart n A i j * (p2.val j - p1.val j))) =
          fsum n (fun i => p2.val i * fsum n (fun j => symPart n A i j * p2.val j)) -
          fsum n (fun i => p2.val i * fsum n (fun j => symPart n A i j * p1.val j)) -
          fsum n (fun i => p1.val i * fsum n (fun j => symPart n A i j * p2.val j)) +
          fsum n (fun i => p1.val i * fsum n (fun j => symPart n A i j * p1.val j)) := by
        rw [← fsum_sub, ← fsum_sub, ← fsum_add]
        apply fsum_congr; intro i; rw [hinner i]; grind
      exact h1
    rw [hdot_eq, hdd, hsym_bil]; grind
  have hS_le := symPart_quad_diff_le n A hA0 hA1 d (simplex_diff_sum_zero n p1 p2)
  unfold polyPhi polyGradPhi L1_smooth
  rw [dot_sub_left]
  grind

/-- Exact range of the smoothed 3-piece potential: `-1 - 1/(2η) ≤ Φ_P^{(η)}(p) ≤ 1/2`. -/
theorem polyPhi_bounds (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta : Rat) (heta : 0 < eta) (p : Simplex n) :
    -1 - 1 / (2 * eta) ≤ polyPhi n hn A eta p ∧ polyPhi n hn A eta p ≤ 1 / 2 := by
  have hpiece : ∀ (r : Fin 3),
      -int (mul (pieceW r) [0, 1]) (pieceLo r) (pieceHi r) -
        (1 / (2 * eta)) * int (pieceW r) (pieceLo r) (pieceHi r) ≤
      sum1 (polyPieceSegs n hn A eta p r)
        (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) ∧
      sum1 (polyPieceSegs n hn A eta p r)
        (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) ≤
      int (mul (pieceW r) [1, -1]) (pieceLo r) (pieceHi r) := by
    intro r
    have hcov := polyPieceSegs_covers n hn A eta p r
    have hval := polyPieceSegs_valid n hn A eta p r
    have hpr := pieceLo_le_pieceHi r
    constructor
    · have hlo : sum1 (polyPieceSegs n hn A eta p r) (fun s =>
            -int (mul (pieceW r) [0, 1]) s.a s.b - (1 / (2 * eta)) * int (pieceW r) s.a s.b) ≤
          sum1 (polyPieceSegs n hn A eta p r)
            (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) := by
        apply sum1_le; intro s hs
        have hb := hcov.mem_bounds s hs
        have hvs := hval s hs
        rw [← int_neg, ← int_scale, ← int_sub]
        apply int_le_of_pointwise _ _ s.a s.b hvs.hab
        intro t ht0 ht1
        rw [eval_sub, eval_neg, eval_mul, eval_scale, eval_mul, eval_segMPoly_eq_smoothedObj heta hvs t]
        have ht_lo : 0 ≤ t := by grind
        have ht_hi : t ≤ 1 := by grind
        have hMlo := smoothed_support_ge_lower n eta heta (rotMatVec n A t p.val)
          (hvs.evalSimplex t ht0 ht1) (segValid_isSmoothedOpt heta hvs ht0 ht1) (-t)
          (fun i => (rotMatVec_bounds n A hA0 hA1 t ht_lo ht_hi p i).1)
        dsimp only [SegValid.evalSimplex] at hMlo
        have htr0 : pieceLo r ≤ t := by grind
        have htr1 : t ≤ pieceHi r := by grind
        have hw : 0 ≤ eval (pieceW r) t := by
          have := pieceW_pos r htr0 htr1; grind
        have hx : eval [0, 1] t = t := by simp [eval]; grind
        rw [hx]
        have hmul := Rat.mul_nonneg hw (show 0 ≤ smoothedObj n eta (rotMatVec n A t p.val) (s.evalU t) - (-t - 1 / (2 * eta)) by grind)
        grind
      have htel := hcov.sum1_telescope
        (fun a b => -int (mul (pieceW r) [0, 1]) a b - (1 / (2 * eta)) * int (pieceW r) a b)
        (fun a => by rw [int_self, int_self]; grind)
        (fun a m b _ _ => by
          have h1 := int_split (mul (pieceW r) [0, 1]) a m b
          have h2 := int_split (pieceW r) a m b
          grind)
      rw [htel] at hlo; exact hlo
    · have hhi : sum1 (polyPieceSegs n hn A eta p r)
            (fun s => int (mul (pieceW r) (segMPoly n A eta p s)) s.a s.b) ≤
          sum1 (polyPieceSegs n hn A eta p r)
            (fun s => int (mul (pieceW r) [1, -1]) s.a s.b) := by
        apply sum1_le; intro s hs
        have hb := hcov.mem_bounds s hs
        have hvs := hval s hs
        apply int_le_of_pointwise _ _ s.a s.b hvs.hab
        intro t ht0 ht1
        rw [eval_mul, eval_mul, eval_segMPoly_eq_smoothedObj heta hvs t]
        have ht_lo : 0 ≤ t := by grind
        have ht_hi : t ≤ 1 := by grind
        have hMhi := smoothed_support_le_upper n eta heta (rotMatVec n A t p.val)
          (hvs.evalSimplex t ht0 ht1) (1 - t)
          (fun i => (rotMatVec_bounds n A hA0 hA1 t ht_lo ht_hi p i).2)
        dsimp only [SegValid.evalSimplex] at hMhi
        have htr0 : pieceLo r ≤ t := by grind
        have htr1 : t ≤ pieceHi r := by grind
        have hw : 0 ≤ eval (pieceW r) t := by
          have := pieceW_pos r htr0 htr1; grind
        have hx : eval [1, -1] t = 1 - t := by simp [eval]; grind
        rw [hx]
        have hmul := Rat.mul_nonneg hw (show 0 ≤ (1 - t) - smoothedObj n eta (rotMatVec n A t p.val) (s.evalU t) by grind)
        grind
      have htel := hcov.sum1_telescope
        (fun a b => int (mul (pieceW r) [1, -1]) a b)
        (fun a => int_self _ a)
        (fun a m b _ _ => int_split _ a m b)
      rw [htel] at hhi; exact hhi
  have hatom_lo : -eval P3_global 1 - (1 / (2 * eta)) * eval P3_global 1 ≤
      eval P3_global 1 * polyMOpt n hn A eta p 1 := by
    have hMlo := smoothed_support_ge_lower n eta heta (rotMatVec n A 1 p.val)
      (polyUOpt n hn A eta p 1) (polyUOpt_isSmoothedOpt n hn A eta heta p 1) (-1)
      (fun i => (rotMatVec_bounds n A hA0 hA1 1 (by decide) Rat.le_refl p i).1)
    have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
    unfold polyMOpt
    have := Rat.mul_nonneg hP3 (show 0 ≤ smoothedObj n eta (rotMatVec n A 1 p.val) (polyUOpt n hn A eta p 1).val - (-1 - 1 / (2 * eta)) by grind)
    grind
  have hatom_hi : eval P3_global 1 * polyMOpt n hn A eta p 1 ≤ 0 := by
    have hMhi := smoothed_support_le_upper n eta heta (rotMatVec n A 1 p.val)
      (polyUOpt n hn A eta p 1) 0
      (fun i => by have := (rotMatVec_bounds n A hA0 hA1 1 (by decide) Rat.le_refl p i).2; grind)
    have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
    unfold polyMOpt
    have := Rat.mul_nonneg hP3 (show 0 ≤ -smoothedObj n eta (rotMatVec n A 1 p.val) (polyUOpt n hn A eta p 1).val by grind)
    grind
  have hbil : 0 ≤ bilin n (symPart n A) p.val p.val ∧ bilin n (symPart n A) p.val p.val ≤ 1 := by
    rw [bilin_symPart_diag]
    exact bilin_bounds n A hA0 hA1 p p
  have h0 := hpiece 0
  have h1 := hpiece 1
  have h2 := hpiece 2
  dsimp only [pieceW, pieceLo, pieceHi] at h0 h1 h2
  have hlo_comb : ∀ (f0 f1 f2 f3 tw0 tw1 tw2 w0 w1 w2 p3 c bil : Rat),
      -tw0 - c * w0 ≤ f0 → -tw1 - c * w1 ≤ f1 → -tw2 - c * w2 ≤ f2 →
      -p3 - c * p3 ≤ f3 →
      w0 + w1 + w2 = 1 - p3 → tw0 + tw1 + tw2 = 1 / 2 - p3 → bil ≤ 1 →
      -1 - c ≤ (((f0 + f1) + f2) + f3) - bil / 2 := by
    intro f0 f1 f2 f3 tw0 tw1 tw2 w0 w1 w2 p3 c bil h0 h1 h2 h3 hw htw hb
    have hcw : c * w0 + c * w1 + c * w2 + c * p3 = c := by
      have hf : c * w0 + c * w1 + c * w2 + c * p3 = c * ((w0 + w1 + w2) + p3) := by grind
      rw [hf, hw]; grind
    grind
  have hhi_comb : ∀ (f0 f1 f2 f3 u0 u1 u2 bil : Rat),
      f0 ≤ u0 → f1 ≤ u1 → f2 ≤ u2 → f3 ≤ 0 →
      u0 + u1 + u2 = 1 / 2 → 0 ≤ bil →
      (((f0 + f1) + f2) + f3) - bil / 2 ≤ 1 / 2 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; grind
  unfold polyPhi polyF polyFInt
  exact ⟨hlo_comb _ _ _ _ _ _ _ _ _ _ _ _ _ h0.1 h1.1 h2.1 hatom_lo int_w_total int_tw_total hbil.2,
         hhi_comb _ _ _ _ _ _ _ _ h0.2 h1.2 h2.2 hatom_hi int_oneSubT_w_total hbil.1⟩

/-- Exact coordinate bounds on `∇Φ_P^{(η)}(p)`: `-3/2 ≤ (∇Φ)_i ≤ 1/2`. -/
theorem polyGradPhi_bounds (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta : Rat) (p : Simplex n) (i : Fin n) :
    -(3 / 2 : Rat) ≤ polyGradPhi n hn A eta p i ∧ polyGradPhi n hn A eta p i ≤ 1 / 2 := by
  have hv1_nn : ∀ j, 0 ≤ polyV1 n hn A eta p j := by
    intro j; unfold polyV1
    have h0 := listIntU_nonneg (mul w1_global [1, -1]) (polyPieceSegs_covers n hn A eta p 0)
      (polyPieceSegs_valid n hn A eta p 0) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 0 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [1, -1] t = 1 - t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceHi] at ht1; unfold L1 at ht1; exact Rat.mul_nonneg (by grind) (by grind)) j
    have h1 := listIntU_nonneg (mul w2_global [1, -1]) (polyPieceSegs_covers n hn A eta p 1)
      (polyPieceSegs_valid n hn A eta p 1) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 1 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [1, -1] t = 1 - t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceHi] at ht1; unfold T1_KNOT at ht1; exact Rat.mul_nonneg (by grind) (by grind)) j
    have h2 := listIntU_nonneg (mul w3_global [1, -1]) (polyPieceSegs_covers n hn A eta p 2)
      (polyPieceSegs_valid n hn A eta p 2) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 2 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [1, -1] t = 1 - t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceHi] at ht1; exact Rat.mul_nonneg (by grind) (by grind)) j
    grind
  have hv2_nn : ∀ j, 0 ≤ polyV2 n hn A eta p j := by
    intro j; unfold polyV2
    have h0 := listIntU_nonneg (mul w1_global [0, 1]) (polyPieceSegs_covers n hn A eta p 0)
      (polyPieceSegs_valid n hn A eta p 0) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 0 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [0, 1] t = t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceLo] at ht0; exact Rat.mul_nonneg (by grind) (by grind)) j
    have h1 := listIntU_nonneg (mul w2_global [0, 1]) (polyPieceSegs_covers n hn A eta p 1)
      (polyPieceSegs_valid n hn A eta p 1) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 1 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [0, 1] t = t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceLo] at ht0; unfold L1 at ht0; exact Rat.mul_nonneg (by grind) (by grind)) j
    have h2 := listIntU_nonneg (mul w3_global [0, 1]) (polyPieceSegs_covers n hn A eta p 2)
      (polyPieceSegs_valid n hn A eta p 2) (fun t ht0 ht1 => by
        rw [eval_mul]; have hw := pieceW_pos 2 ht0 ht1; dsimp only [pieceW] at hw
        have hl : eval [0, 1] t = t := by simp [eval]; grind
        rw [hl]; dsimp only [pieceLo] at ht0; unfold T1_KNOT at ht0; exact Rat.mul_nonneg (by grind) (by grind)) j
    grind
  have hv1_sum : fsum n (polyV1 n hn A eta p) = 1 / 2 := by
    unfold polyV1; rw [fsum_add, fsum_add]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 0) (polyPieceSegs_valid n hn A eta p 0)]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 1) (polyPieceSegs_valid n hn A eta p 1)]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 2) (polyPieceSegs_valid n hn A eta p 2)]
    exact int_oneSubT_w_total
  have hv2_sum : fsum n (polyV2 n hn A eta p) = 1 / 2 - eval P3_global 1 := by
    unfold polyV2; rw [fsum_add, fsum_add]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 0) (polyPieceSegs_valid n hn A eta p 0)]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 1) (polyPieceSegs_valid n hn A eta p 1)]
    rw [fsum_listIntU _ (polyPieceSegs_covers n hn A eta p 2) (polyPieceSegs_valid n hn A eta p 2)]
    exact int_tw_total
  have hmt1_lo : 0 ≤ matTVec n A (polyV1 n hn A eta p) i := by
    unfold matTVec; apply fsum_nonneg; intro j; exact Rat.mul_nonneg (hA0 j i) (hv1_nn j)
  have hmt1_hi : matTVec n A (polyV1 n hn A eta p) i ≤ 1 / 2 := by
    rw [← hv1_sum]; unfold matTVec
    apply fsum_le; intro j
    have := Rat.mul_nonneg (show 0 ≤ 1 - A j i by have := hA1 j i; grind) (hv1_nn j)
    grind
  have hm2_lo : 0 ≤ matVec n A (polyV2 n hn A eta p) i := by
    unfold matVec; apply fsum_nonneg; intro j; exact Rat.mul_nonneg (hA0 i j) (hv2_nn j)
  have hm2_hi : matVec n A (polyV2 n hn A eta p) i ≤ 1 / 2 - eval P3_global 1 := by
    rw [← hv2_sum]; unfold matVec
    apply fsum_le; intro j
    have := Rat.mul_nonneg (show 0 ≤ 1 - A i j by have := hA1 i j; grind) (hv2_nn j)
    grind
  have hatom : -eval P3_global 1 ≤ polyGAtom n hn A eta p i ∧ polyGAtom n hn A eta p i ≤ 0 := by
    unfold polyGAtom
    have hrt := rotMatTVec_bounds n A hA0 hA1 1 (by decide) Rat.le_refl (polyUOpt n hn A eta p 1) i
    have hP3 : 0 ≤ eval P3_global 1 := by have := eval_P3_global_1_pos; grind
    have h1 := Rat.mul_nonneg hP3 (show 0 ≤ rotMatTVec n A 1 (polyUOpt n hn A eta p 1).val i + 1 by grind)
    have h2 := Rat.mul_nonneg hP3 (show 0 ≤ -rotMatTVec n A 1 (polyUOpt n hn A eta p 1).val i by grind)
    grind
  have hSp : 0 ≤ matVec n (symPart n A) p.val i ∧ matVec n (symPart n A) p.val i ≤ 1 := by
    have hm := matVec_simplex_bounds n A hA0 hA1 p i
    have hmt := matTVec_simplex_bounds n A hA0 hA1 p i
    have hS : matVec n (symPart n A) p.val i = (matVec n A p.val i + matTVec n A p.val i) / 2 := by
      unfold matVec matTVec symPart
      rw [← fsum_add]
      have hm2 : fsum n (fun j => (A i j + A j i) / 2 * p.val j) =
          (1 / 2 : Rat) * fsum n (fun j => A i j * p.val j + A j i * p.val j) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
      rw [hm2]; grind
    rw [hS]; grind
  unfold polyGradPhi polyGF polyGInt
  grind

/-- Exact tangent dual-norm bound: `|⟨∇Φ_P^{(η)}(p), d⟩| ≤ ‖d‖₁` whenever `∑ d_i = 0`. -/
theorem polyGradPhi_tangent_bound (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta : Rat) (p : Simplex n) (d : Fin n → Rat) (hd : fsum n d = 0) :
    (dot n (polyGradPhi n hn A eta p) d).abs ≤ l1Norm n d := by
  have h := dot_zero_sum_abs_le_half_width n (polyGradPhi n hn A eta p) d (-(3 / 2 : Rat)) (1 / 2 : Rat)
    hd (polyGradPhi_bounds n hn A hA0 hA1 eta p)
  have hhw : ((1 / 2 : Rat) - (-(3 / 2 : Rat))) / 2 = 1 := by grind
  rw [hhw] at h; grind

/-! ## Section 4: Executable Grid-Rounded Frank–Wolfe Loop and Termination -/

/-- Executable coordinate-wise argmin on a nonempty finite vector. -/
def argminCoord : (n : Nat) → 0 < n → (Fin n → Rat) → Fin n
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | m + 2, _, g =>
      let i0 := argminCoord (m + 1) (Nat.succ_pos m) (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      let i0' : Fin (m + 2) := ⟨i0.val, Nat.lt_succ_of_lt i0.isLt⟩
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      if g i0' ≤ g last then i0' else last

theorem argminCoord_min : ∀ (n : Nat) (hn : 0 < n) (g : Fin n → Rat) (j : Fin n),
    g (argminCoord n hn g) ≤ g j
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, g, j => by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      rw [hj]; simp [argminCoord]
  | m + 2, _, g, j => by
      have ih := argminCoord_min (m + 1) (Nat.succ_pos m) (fun k => g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      simp only [argminCoord]
      split
      · rename_i hcmp
        by_cases hj : j.val < m + 1
        · exact ih ⟨j.val, hj⟩
        · have hlast : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
            Fin.ext (show j.val = m + 1 by have := j.isLt; omega)
          rw [hlast]; exact hcmp
      · rename_i hcmp
        by_cases hj : j.val < m + 1
        · have h1 := ih ⟨j.val, hj⟩
          grind
        · have hlast : j = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
            Fin.ext (show j.val = m + 1 by have := j.isLt; omega)
          rw [hlast]; grind

/-- Clamped canonical Frank–Wolfe step size `clamp_{[0,1]}(G / (4 L₁))`. -/
def clamp01 (x : Rat) : Rat :=
  if x < 0 then 0 else if 1 < x then 1 else x

theorem clamp01_bounds (x : Rat) : 0 ≤ clamp01 x ∧ clamp01 x ≤ 1 := by
  unfold clamp01; split <;> try split
  all_goals grind

theorem clamp01_eq_of_bounds {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  unfold clamp01; split <;> try split
  all_goals grind

/-- One executable grid-rounded Frank–Wolfe step on `Φ_P^{(η)}`. -/
def polyFWStep (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (gridN : Nat) (hgridN : 0 < gridN) (p : Simplex n) : Simplex n :=
  let g := polyGradPhi n hn A eta p
  let s := simplexVertex n (argminCoord n hn g)
  let gamma := clamp01 (fwGap n g p s / (4 * L1_smooth n eta))
  let hb := clamp01_bounds (fwGap n g p s / (4 * L1_smooth n eta))
  roundSimplex n gridN hgridN (simplexMix n gamma hb.1 hb.2 p s)

/-- Executable Frank–Wolfe loop: stops early once `fwGap < delta`, otherwise steps up to `k` times. -/
def polyFWLoop (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta delta : Rat)
    (gridN : Nat) (hgridN : 0 < gridN) : Nat → Simplex n → Simplex n
  | 0, p => p
  | k + 1, p =>
      let g := polyGradPhi n hn A eta p
      let s := simplexVertex n (argminCoord n hn g)
      if fwGap n g p s < delta then p
      else polyFWLoop n hn A eta delta gridN hgridN k (polyFWStep n hn A eta gridN hgridN p)

/-- Certified simplex grid denominator `N_grid = ⌈48 n L₁ / δ²⌉₊`. -/
def polyFWGridN (n : Nat) (eta delta : Rat) : Nat :=
  ratCeilPos (((n : Rat) * 48 * L1_smooth n eta) / (delta * delta))

/-- Certified Frank–Wolfe iteration budget `T = ⌈16 L₁ (3/2 + 1/(2η)) / δ²⌉₊`. -/
def polyFWIters (n : Nat) (eta delta : Rat) : Nat :=
  ratCeilPos ((16 * L1_smooth n eta * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta))

/-- Executable Frank–Wolfe solver returning a certified `δ`-stationary strategy `p* ∈ Δ_n`. -/
def polyFWRun (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta delta : Rat) : Simplex n :=
  let gridN := polyFWGridN n eta delta
  polyFWLoop n hn A eta delta gridN (ratCeilPos_pos _) (polyFWIters n eta delta)
    (simplexVertex n ⟨0, hn⟩)

theorem polyFWStep_descent (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta delta : Rat) (heta : 0 < eta) (hdelta : 0 < delta)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta))
    (p : Simplex n)
    (hG : delta ≤ fwGap n (polyGradPhi n hn A eta p) p
                    (simplexVertex n (argminCoord n hn (polyGradPhi n hn A eta p)))) :
    polyPhi n hn A eta (polyFWStep n hn A eta gridN hgridN p) - polyPhi n hn A eta p ≤
      -(delta * delta) / (16 * L1_smooth n eta) := by
  let L1 := L1_smooth n eta
  let g := polyGradPhi n hn A eta p
  let s := simplexVertex n (argminCoord n hn g)
  let G := fwGap n g p s
  let gammaRaw := G / (4 * L1)
  let epsR : Rat := (n : Rat) / (gridN : Rat)
  have hL1 : (1 / 2 : Rat) ≤ L1 := L1_smooth_ge_half n eta heta
  have hG_nn : 0 ≤ G := by grind
  have hG_le2 : G ≤ 2 := by
    have hd0 := simplex_diff_sum_zero n s p
    have htb := polyGradPhi_tangent_bound n hn A hA0 hA1 eta p (fun i => p.val i - s.val i) hd0
    have hl1 := simplex_diff_l1_le_two n s p
    exact Rat.le_trans (rat_le_abs _) (Rat.le_trans htb hl1)
  have hgamma0 : 0 ≤ gammaRaw := rat_div_nonneg hG_nn (by grind)
  have hgamma1 : gammaRaw ≤ 1 := by
    have hdiff : 0 ≤ (4 * L1 - G) / (4 * L1) := rat_div_nonneg (by grind) (by grind)
    have hrew : (4 * L1 - G) / (4 * L1) = 1 - gammaRaw := by
      dsimp only [gammaRaw]
      have hne : 4 * L1 ≠ 0 := by grind
      grind
    rw [hrew] at hdiff; grind
  have hcl : clamp01 gammaRaw = gammaRaw := clamp01_eq_of_bounds hgamma0 hgamma1
  let hb := clamp01_bounds gammaRaw
  let z := simplexMix n (clamp01 gammaRaw) hb.1 hb.2 p s
  let p2 := polyFWStep n hn A eta gridN hgridN p
  let d : Fin n → Rat := fun i => p2.val i - p.val i
  let e : Fin n → Rat := fun i => p2.val i - z.val i
  have hsm := polyPhi_l1_smooth n hn A hA0 hA1 eta heta p p2
  have he_l1 : l1Norm n e ≤ epsR := roundSimplex_l1_le n gridN hgridN z
  have hepsR_nn : 0 ≤ epsR := Rat.le_trans (l1Norm_nonneg n e) he_l1
  have hd_decomp : ∀ i, d i = gammaRaw * (s.val i - p.val i) + e i := by
    intro i; dsimp only [d, e, z, simplexMix]; rw [hcl]; grind
  have hdot_le : dot n g d ≤ -gammaRaw * G + epsR := by
    have hsplit : dot n g d =
        gammaRaw * dot n g (fun i => s.val i - p.val i) + dot n g e := by
      unfold dot; rw [← fsum_mul_left, ← fsum_add]
      apply fsum_congr; intro i; rw [hd_decomp i]; grind
    have hflip : dot n g (fun i => s.val i - p.val i) = -G := by
      unfold G fwGap dot; rw [← fsum_neg]; apply fsum_congr; intro i; grind
    have he0 : fsum n e = 0 := simplex_diff_sum_zero n z p2
    have het := polyGradPhi_tangent_bound n hn A hA0 hA1 eta p e he0
    have he_dot : dot n g e ≤ epsR := Rat.le_trans (rat_le_abs _) (Rat.le_trans het he_l1)
    rw [hsplit, hflip]; grind
  have hl1_d : l1Norm n d ≤ 2 * gammaRaw + epsR := by
    have h1 : l1Norm n d ≤ gammaRaw * l1Norm n (fun i => s.val i - p.val i) + l1Norm n e := by
      unfold l1Norm; rw [← fsum_mul_left, ← fsum_add]
      apply fsum_le; intro i; rw [hd_decomp i]
      have htri := rat_abs_add_le (gammaRaw * (s.val i - p.val i)) (e i)
      rw [rat_abs_mul_nonneg hgamma0] at htri; exact htri
    have hsp := simplex_diff_l1_le_two n p s
    have hmul2 := Rat.mul_nonneg hgamma0 (show 0 ≤ 2 - l1Norm n (fun i => s.val i - p.val i) by grind)
    grind
  have hl1_sq : l1Norm n d * l1Norm n d ≤ (2 * gammaRaw + epsR) * (2 * gammaRaw + epsR) := by
    have hnn := l1Norm_nonneg n d
    have := Rat.mul_nonneg (show 0 ≤ (2 * gammaRaw + epsR) - l1Norm n d by grind)
                           (show 0 ≤ (2 * gammaRaw + epsR) + l1Norm n d by grind)
    grind
  have hquad_le : (L1 / 2) * (l1Norm n d * l1Norm n d) ≤
      (L1 / 2) * ((2 * gammaRaw + epsR) * (2 * gammaRaw + epsR)) := by
    have := Rat.mul_nonneg (show 0 ≤ L1 / 2 by grind)
      (show 0 ≤ (2 * gammaRaw + epsR) * (2 * gammaRaw + epsR) - l1Norm n d * l1Norm n d by grind)
    grind
  have hmain_id : -gammaRaw * G + 2 * L1 * (gammaRaw * gammaRaw) = -(G * G) / (8 * L1) := by
    dsimp only [gammaRaw]
    have hne : L1 ≠ 0 := by grind
    grind
  have hcross : 2 * L1 * gammaRaw * epsR ≤ epsR := by
    have h2Lg : 2 * L1 * gammaRaw = G / 2 := by
      dsimp only [gammaRaw]
      have hne : L1 ≠ 0 := by grind
      grind
    rw [h2Lg]
    have := Rat.mul_nonneg hepsR_nn (show 0 ≤ 1 - G / 2 by grind)
    grind
  have hexp : (L1 / 2) * ((2 * gammaRaw + epsR) * (2 * gammaRaw + epsR)) =
      2 * L1 * (gammaRaw * gammaRaw) + 2 * L1 * gammaRaw * epsR + (L1 / 2) * (epsR * epsR) := by grind
  have hbound : polyPhi n hn A eta p2 - polyPhi n hn A eta p ≤
      -(G * G) / (8 * L1) + epsR * (2 + (L1 / 2) * epsR) := by
    have hsm' : polyPhi n hn A eta p2 - polyPhi n hn A eta p ≤
        dot n g d + (L1 / 2) * (l1Norm n d * l1Norm n d) := by
      change polyPhi n hn A eta p2 - polyPhi n hn A eta p - dot n g d ≤
          (L1 / 2) * (l1Norm n d * l1Norm n d) at hsm
      grind
    grind
  have hdelta_le2 : delta ≤ 2 := Rat.le_trans hG hG_le2
  have hd_sq_le : delta * delta ≤ G * G := by
    have := Rat.mul_nonneg (show 0 ≤ G - delta by grind) (show 0 ≤ G + delta by grind)
    grind
  have hdd_le4 : delta * delta ≤ 4 := by
    have := Rat.mul_nonneg (show 0 ≤ 2 - delta by grind) (show 0 ≤ 2 + delta by grind)
    grind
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
    have h1 := rat_div_nonneg (show 0 ≤ G * G - delta * delta by grind) (show 0 < 8 * L1 by grind)
    have h2 : (G * G - delta * delta) / (8 * L1) = -(delta * delta) / (8 * L1) - (-(G * G) / (8 * L1)) := by
      have hne : 8 * L1 ≠ 0 := by grind
      grind
    rw [h2] at h1; grind
  have hcomb : -(delta * delta) / (8 * L1) + (delta * delta) / (16 * L1) = -(delta * delta) / (16 * L1) := by
    have hne : L1 ≠ 0 := by grind
    grind
  grind

theorem polyFWLoop_spec (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta delta : Rat) (heta : 0 < eta) (hdelta : 0 < delta)
    (gridN : Nat) (hgridN : 0 < gridN)
    (hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1_smooth n eta)) :
    ∀ (k : Nat) (p : Simplex n),
      let out := polyFWLoop n hn A eta delta gridN hgridN k p
      (∀ q : Simplex n, fwGap n (polyGradPhi n hn A eta out) out q < delta) ∨
      polyPhi n hn A eta out ≤
        polyPhi n hn A eta p - (k : Rat) * ((delta * delta) / (16 * L1_smooth n eta))
  | 0, p => Or.inr (by simp [polyFWLoop]; grind)
  | k + 1, p => by
      dsimp only [polyFWLoop]
      split
      · rename_i hlt
        left; intro q
        have hmax := fwGap_vertex_maximizes n (polyGradPhi n hn A eta p) p
          (argminCoord n hn (polyGradPhi n hn A eta p))
          (argminCoord_min n hn (polyGradPhi n hn A eta p)) q
        grind
      · rename_i hge
        have hG : delta ≤ fwGap n (polyGradPhi n hn A eta p) p
            (simplexVertex n (argminCoord n hn (polyGradPhi n hn A eta p))) := by grind
        have hstep := polyFWStep_descent n hn A hA0 hA1 eta delta heta hdelta gridN hgridN hgrid p hG
        match polyFWLoop_spec n hn A hA0 hA1 eta delta heta hdelta gridN hgridN hgrid k
                (polyFWStep n hn A eta gridN hgridN p) with
        | Or.inl hok => exact Or.inl hok
        | Or.inr hdrop =>
            right
            have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
              rw [← Rat.intCast_natCast, ← Rat.intCast_natCast]
              have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
              rw [this, Rat.intCast_add]; rfl
            rw [hcast]; grind

/-- **Unconditional Termination of Executable Grid-Rounded Frank–Wolfe**:
for every `A ∈ [0,1]^{n×n}`, `η > 0`, `δ > 0`, `polyFWRun` returns a strategy `p* ∈ Δ_n`
whose Frank–Wolfe duality gap is strictly less than `δ` against all `q ∈ Δ_n`. -/
theorem polyFWRun_gap_lt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta delta : Rat) (heta : 0 < eta) (hdelta : 0 < delta) :
    let pStar := polyFWRun n hn A eta delta
    ∀ q : Simplex n, fwGap n (polyGradPhi n hn A eta pStar) pStar q < delta := by
  let L1 := L1_smooth n eta
  have hL1 : (1 / 2 : Rat) ≤ L1 := L1_smooth_ge_half n eta heta
  have hdd : 0 < delta * delta := Rat.mul_pos hdelta hdelta
  have hn_nn : (0 : Rat) ≤ (n : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_le_intCast.mpr (Int.natCast_nonneg n)
  let gridN := polyFWGridN n eta delta
  have hgridN : 0 < gridN := ratCeilPos_pos _
  have hgridN_gt : ((n : Rat) * 48 * L1) / (delta * delta) < (gridN : Rat) := ratCeilPos_gt _
  have hgridN_pos : (0 : Rat) < (gridN : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hgridN)
  have hgrid : (n : Rat) / (gridN : Rat) ≤ (delta * delta) / (48 * L1) := by
    have hmul : (n : Rat) * (48 * L1) ≤ (delta * delta) * (gridN : Rat) := by
      have h1 := Rat.mul_pos hdd (show 0 < (gridN : Rat) - ((n : Rat) * 48 * L1) / (delta * delta) by grind)
      have hne : delta * delta ≠ 0 := by grind
      have h2 : (delta * delta) * (((n : Rat) * 48 * L1) / (delta * delta)) = (n : Rat) * (48 * L1) := by grind
      grind
    have hden_pos : 0 < (gridN : Rat) * (48 * L1) := Rat.mul_pos hgridN_pos (by grind)
    have hdiv := rat_div_nonneg (show 0 ≤ (delta * delta) * (gridN : Rat) - (n : Rat) * (48 * L1) by grind) hden_pos
    have hne1 : (gridN : Rat) ≠ 0 := by grind
    have hne2 : 48 * L1 ≠ 0 := by grind
    have hrew : ((delta * delta) * (gridN : Rat) - (n : Rat) * (48 * L1)) / ((gridN : Rat) * (48 * L1)) =
        (delta * delta) / (48 * L1) - (n : Rat) / (gridN : Rat) := by grind
    rw [hrew] at hdiv; grind
  let T := polyFWIters n eta delta
  have hT_gt : (16 * L1 * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta) < (T : Rat) :=
    ratCeilPos_gt _
  let p0 := simplexVertex n ⟨0, hn⟩
  let pStar := polyFWRun n hn A eta delta
  match polyFWLoop_spec n hn A hA0 hA1 eta delta heta hdelta gridN hgridN hgrid T p0 with
  | Or.inl hok => exact hok
  | Or.inr hdrop =>
      exfalso
      have hlo := (polyPhi_bounds n hn A hA0 hA1 eta heta pStar).1
      have hhi := (polyPhi_bounds n hn A hA0 hA1 eta heta p0).2
      have hstep_pos : 0 < (delta * delta) / (16 * L1) := rat_div_pos hdd (by grind)
      have hmul := Rat.mul_pos
        (show 0 < (T : Rat) - (16 * L1 * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta) by grind)
        hstep_pos
      have hne1 : delta * delta ≠ 0 := by grind
      have hne2 : 16 * L1 ≠ 0 := by grind
      have hcancel :
          ((16 * L1 * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta)) * ((delta * delta) / (16 * L1)) =
          (3 / 2 : Rat) + 1 / (2 * eta) := by grind
      have hT_step : (3 / 2 : Rat) + 1 / (2 * eta) < (T : Rat) * ((delta * delta) / (16 * L1)) := by
        have hsub : ((T : Rat) - (16 * L1 * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta)) *
            ((delta * delta) / (16 * L1)) =
            (T : Rat) * ((delta * delta) / (16 * L1)) -
            ((16 * L1 * ((3 / 2 : Rat) + 1 / (2 * eta))) / (delta * delta)) * ((delta * delta) / (16 * L1)) := by
          grind
        rw [hcancel] at hsub
        grind
      change polyPhi n hn A eta pStar ≤
          polyPhi n hn A eta p0 - (T : Rat) * ((delta * delta) / (16 * L1)) at hdrop
      grind

/-! ## Section 5: Exact Bilinear Kernel Closure, Prefix Candidates, and Unconditional `< 1/5` -/

/-- Exact bilinear polynomial `B_{x,y}(s, t) = u_x(s)^T A u_y(t)` on a segment pair `(x, y)`. -/
def segBilinPoly2 (n : Nat) (A : Fin n → Fin n → Rat) (x y : AffineSeg n) : Poly2 :=
  [([1], [bilin n A x.c0 y.c0]),
   ([0, 1], [bilin n A x.c1 y.c0]),
   ([1], [0, bilin n A x.c0 y.c1]),
   ([0, 1], [0, bilin n A x.c1 y.c1])]

theorem bilin_add_left (n : Nat) (A : Fin n → Fin n → Rat) (x1 x2 y : Fin n → Rat) :
    bilin n A (fun i => x1 i + x2 i) y = bilin n A x1 y + bilin n A x2 y :=
  dot_add_left n x1 x2 (matVec n A y)

theorem bilin_add_right (n : Nat) (A : Fin n → Fin n → Rat) (x y1 y2 : Fin n → Rat) :
    bilin n A x (fun i => y1 i + y2 i) = bilin n A x y1 + bilin n A x y2 := by
  unfold bilin dot matVec
  have hmv : ∀ i, fsum n (fun j => A i j * (y1 j + y2 j)) =
      fsum n (fun j => A i j * y1 j) + fsum n (fun j => A i j * y2 j) := by
    intro i; rw [← fsum_add]; apply fsum_congr; intro j; grind
  rw [← fsum_add]; apply fsum_congr; intro i; rw [hmv i]; grind

theorem bilin_scale_left (n : Nat) (A : Fin n → Fin n → Rat) (c : Rat) (x y : Fin n → Rat) :
    bilin n A (fun i => c * x i) y = c * bilin n A x y := by
  unfold bilin dot; rw [← fsum_mul_left]; apply fsum_congr; intro i; grind

theorem bilin_scale_right (n : Nat) (A : Fin n → Fin n → Rat) (c : Rat) (x y : Fin n → Rat) :
    bilin n A x (fun i => c * y i) = c * bilin n A x y := by
  unfold bilin dot matVec
  rw [← fsum_mul_left]; apply fsum_congr; intro i
  have hmv : fsum n (fun j => A i j * (c * y j)) = c * fsum n (fun j => A i j * y j) := by
    rw [← fsum_mul_left]; apply fsum_congr; intro j; grind
  rw [hmv]; grind

theorem eval2_segBilinPoly2 (n : Nat) (A : Fin n → Fin n → Rat) (x y : AffineSeg n) (s t : Rat) :
    Poly2.eval2 (segBilinPoly2 n A x y) s t = bilin n A (x.evalU s) (y.evalU t) := by
  have hx : x.evalU s = fun i => x.c0 i + s * x.c1 i := rfl
  have hy : y.evalU t = fun i => y.c0 i + t * y.c1 i := rfl
  rw [hx, hy, bilin_add_left, bilin_add_right, bilin_add_right,
      bilin_scale_left, bilin_scale_left, bilin_scale_right, bilin_scale_right]
  unfold segBilinPoly2
  simp [Poly2.eval2, eval]; grind

theorem eval2_segBilinPoly2_bounds {n : Nat} {alpha beta : Fin n → Rat}
    (A : Fin n → Fin n → Rat) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    {x y : AffineSeg n} (hvx : SegValid n alpha beta x) (hvy : SegValid n alpha beta y)
    {s t : Rat} (hs0 : x.a ≤ s) (hs1 : s ≤ x.b) (ht0 : y.a ≤ t) (ht1 : t ≤ y.b) :
    0 ≤ Poly2.eval2 (segBilinPoly2 n A x y) s t ∧ Poly2.eval2 (segBilinPoly2 n A x y) s t ≤ 1 := by
  rw [eval2_segBilinPoly2]
  exact bilin_bounds n A hA0 hA1 (hvx.evalSimplex s hs0 hs1) (hvy.evalSimplex t ht0 ht1)

theorem bilin_segIntU (n : Nat) (A : Fin n → Fin n → Rat) (F G : Poly) (x y : AffineSeg n) :
    bilin n A (segIntU F x) (segIntU G y) =
      Poly2.intRect (Poly2.mul2 [(F, G)] (segBilinPoly2 n A x y)) x.a x.b y.a y.b := by
  have hx : segIntU F x = fun i => int F x.a x.b * x.c0 i + int (mul F [0, 1]) x.a x.b * x.c1 i := by
    funext i; unfold segIntU; grind
  have hy : segIntU G y = fun i => int G y.a y.b * y.c0 i + int (mul G [0, 1]) y.a y.b * y.c1 i := by
    funext i; unfold segIntU; grind
  rw [hx, hy, bilin_add_left, bilin_add_right, bilin_add_right,
      bilin_scale_left, bilin_scale_left, bilin_scale_left, bilin_scale_left,
      bilin_scale_right, bilin_scale_right, bilin_scale_right, bilin_scale_right]
  have hF1 : int (mul F [1]) x.a x.b = int F x.a x.b := by
    apply int_congr; intro u; rw [eval_mul]; simp [eval]; grind
  have hGc : ∀ c : Rat, int (mul G [c]) y.a y.b = c * int G y.a y.b := by
    intro c
    have hrew : int (mul G [c]) y.a y.b = int (Poly.scale c G) y.a y.b := by
      apply int_congr; intro u; rw [eval_mul, eval_scale]; simp [eval]; grind
    rw [hrew, int_scale]
  have hG0c : ∀ c : Rat, int (mul G [0, c]) y.a y.b = c * int (mul G [0, 1]) y.a y.b := by
    intro c
    have hrew : int (mul G [0, c]) y.a y.b = int (Poly.scale c (mul G [0, 1])) y.a y.b := by
      apply int_congr; intro u; rw [eval_mul, eval_scale, eval_mul]; simp [eval]; grind
    rw [hrew, int_scale]
  simp only [segBilinPoly2, Poly2.mul2, Poly2.add2, List.map, List.append_nil, Poly2.intRect]
  rw [hF1, hGc, hGc, hG0c, hG0c]
  grind

theorem bilin_listIntU (n : Nat) (A : Fin n → Fin n → Rat) (F G : Poly)
    (xs ys : List (AffineSeg n)) :
    bilin n A (listIntU F xs) (listIntU G ys) =
      sum2 xs ys (fun x y =>
        Poly2.intRect (Poly2.mul2 [(F, G)] (segBilinPoly2 n A x y)) x.a x.b y.a y.b) := by
  have hinner : ∀ (u : Fin n → Rat) (ls : List (AffineSeg n)),
      bilin n A u (listIntU G ls) = sum1 ls (fun y => bilin n A u (segIntU G y)) := by
    intro u ls
    induction ls with
    | nil =>
      change bilin n A u (fun _ => 0) = 0
      unfold bilin dot matVec
      have h0 : ∀ m (f : Fin m → Rat), (∀ i, f i = 0) → fsum m f = 0 := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ k ih => intro f hf; simp [fsum, ih _ (fun i => hf i.castSucc), hf (Fin.last k)]; grind
      exact h0 n _ (fun i => by rw [h0 n _ (fun j => by grind)]; grind)
    | cons y rest ih =>
      have hlist : listIntU G (y :: rest) = fun i => segIntU G y i + listIntU G rest i := by
        funext i; unfold listIntU; exact sum1_cons _ _ _
      rw [hlist, bilin_add_right, ih, sum1_cons]
  induction xs with
  | nil =>
    change bilin n A (fun _ => 0) (listIntU G ys) = 0
    unfold bilin dot
    have h0 : ∀ m (f : Fin m → Rat), (∀ i, f i = 0) → fsum m f = 0 := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ k ih => intro f hf; simp [fsum, ih _ (fun i => hf i.castSucc), hf (Fin.last k)]; grind
    exact h0 n _ (fun i => by grind)
  | cons x rest ih =>
    have hlist : listIntU F (x :: rest) = fun i => segIntU F x i + listIntU F rest i := by
      funext i; unfold listIntU; exact sum1_cons _ _ _
    rw [hlist, bilin_add_left, ih, hinner]
    change sum1 ys _ + sum2 rest ys _ = sum1 (x :: rest) _
    rw [sum1_cons]
    congr 1
    apply sum1_congr; intro y _
    exact bilin_segIntU n A F G x y

/-- Prefix bucket `j` on `[α_j, α_{j+1}] = [j/(2K), (j+1)/(2K)] ⊆ [0, 1/2]`. -/
def polyBucket1 (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K j : Nat) : List (AffineSeg n) :=
  clipSegs (alphaGrid K j) (alphaGrid K (j + 1)) (polyAllSegs n hn A eta p)

/-- Flattened Piece-1 segments refined at all prefix breakpoints `α_j = j/(2K)`. -/
def polyFlat1 (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K : Nat) : List (AffineSeg n) :=
  rangeList K (polyBucket1 n hn A eta p K)

theorem polyBucket1_covers (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) {K : Nat} (hK : 0 < K) {j : Nat} (hj : j < K) :
    Covers (·.a) (·.b) (alphaGrid K j) (polyBucket1 n hn A eta p K j) (alphaGrid K (j + 1)) := by
  have hb0 := (alphaGrid_bounds hK (k := j) (by omega)).1
  have hab := alphaGrid_mono hK (i := j) (j := j + 1) (by omega)
  have hb1 := (alphaGrid_bounds hK (k := j + 1) (by omega)).2
  unfold L1 at hb1
  exact clipSegs_covers (polyAllSegs_covers n hn A eta p) hb0 hab (by grind)

theorem polyBucket1_valid (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K j : Nat) :
    ∀ s ∈ polyBucket1 n hn A eta p K j,
      SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s :=
  clipSegs_valid _ _ (polyAllSegs_valid n hn A eta p)

theorem polyFlat1_covers (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) {K : Nat} (hK : 0 < K) :
    Covers (·.a) (·.b) 0 (polyFlat1 n hn A eta p K) L1 := by
  have h := covers_rangeList_alpha (polyBucket1 n hn A eta p K)
    (fun j hj => polyBucket1_covers n hn A eta p hK hj) K (Nat.le_refl K)
  rw [alphaGrid_top hK] at h; exact h

theorem polyFlat1_valid (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K : Nat) :
    ∀ s ∈ polyFlat1 n hn A eta p K,
      SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s := by
  intro s hs
  obtain ⟨j, _, hmem⟩ := mem_rangeList.mp hs
  exact polyBucket1_valid n hn A eta p K j s hmem

theorem Z1_val_pos {t : Rat} (h0 : 0 < t) (h1 : t ≤ L1) : 0 < Z1_val t := by
  have hPL1 : 0 < eval P1_global L1 := P1_global_pos (t := L1) (by unfold L1; grind) Rat.le_refl
  have hge : ∀ x, 0 ≤ x → x ≤ t → eval P1_global L1 ≤ eval P1_global x := by
    intro x hx0 hx1
    have hderiv : int (deriv P1_global) x L1 = eval P1_global L1 - eval P1_global x :=
      int_deriv P1_global x L1
    have hw_neg : int (deriv P1_global) x L1 = -int w1_global x L1 := by
      have hcon : int (deriv P1_global) x L1 = int (neg w1_global) x L1 := by
        apply int_congr; intro u; unfold w1_global; rw [eval_neg, eval_neg]; grind
      rw [hcon, int_neg]
    have hw_nn : 0 ≤ int w1_global x L1 :=
      int_nonneg_of_pointwise w1_global x L1 (by grind) (fun u hu0 hu1 => by
        have := w1_global_pos (t := u) (by grind) (by grind); grind)
    grind
  have hint : int (Poly.const (eval P1_global L1)) 0 t ≤ int P1_global 0 t :=
    int_le_of_pointwise _ _ 0 t (by grind) (fun x hx0 hx1 => by rw [eval_const]; exact hge x hx0 hx1)
  rw [int_const] at hint
  have hmul : 0 < eval P1_global L1 * t := Rat.mul_pos hPL1 h0
  unfold Z1_val; grind

/-- Executable discrete prefix candidate strategy `q_{α_k} = (1 / Z_1(α_k)) ∫_0^{α_k} P_1(s) u(s) ds`
for `0 < k ≤ K` (and `p` for `k = 0`, where `prefixWeight K 0 = 0`). -/
def polyPrefixCand (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K k : Nat) : Simplex n :=
  if hk : 0 < k ∧ k ≤ K then
    have hK : 0 < K := Nat.lt_of_lt_of_le hk.1 hk.2
    have hα_pos : 0 < alphaGrid K k := by
      unfold alphaGrid
      have hk_pos : (0 : Rat) < (k : Rat) := by
        rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hk.1)
      have hK_pos : (0 : Rat) < (K : Rat) := by
        rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hK)
      exact rat_div_pos hk_pos (by grind)
    have hα_le : alphaGrid K k ≤ L1 := (alphaGrid_bounds hK hk.2).2
    have hZ_pos : 0 < Z1_val (alphaGrid K k) := Z1_val_pos hα_pos hα_le
    let pref := rangeList k (polyBucket1 n hn A eta p K)
    have hcov : Covers (·.a) (·.b) 0 pref (alphaGrid K k) :=
      covers_rangeList_alpha (polyBucket1 n hn A eta p K)
        (fun j hj => polyBucket1_covers n hn A eta p hK hj) k hk.2
    have hval : ∀ s ∈ pref, SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s := by
      intro s hs; obtain ⟨j, _, hm⟩ := mem_rangeList.mp hs
      exact polyBucket1_valid n hn A eta p K j s hm
    { val := fun i => listIntU P1_global pref i / Z1_val (alphaGrid K k)
      nonneg := fun i =>
        rat_div_nonneg
          (listIntU_nonneg P1_global hcov hval
            (fun t ht0 ht1 => by have := P1_global_pos (t := t) ht0 (by grind); grind) i)
          hZ_pos
      sum_eq_one := by
        have hsum : fsum n (fun i => listIntU P1_global pref i / Z1_val (alphaGrid K k)) =
            fsum n (listIntU P1_global pref) / Z1_val (alphaGrid K k) := by
          have hmul : fsum n (fun i => listIntU P1_global pref i * (1 / Z1_val (alphaGrid K k))) =
              fsum n (listIntU P1_global pref) * (1 / Z1_val (alphaGrid K k)) :=
            fsum_mul_right n (listIntU P1_global pref) (1 / Z1_val (alphaGrid K k))
          have hcon : fsum n (fun i => listIntU P1_global pref i / Z1_val (alphaGrid K k)) =
              fsum n (fun i => listIntU P1_global pref i * (1 / Z1_val (alphaGrid K k))) := by
            apply fsum_congr; intro i; grind
          rw [hcon, hmul]; grind
        rw [hsum, fsum_listIntU P1_global hcov hval]
        change Z1_val (alphaGrid K k) / Z1_val (alphaGrid K k) = 1
        have hne : Z1_val (alphaGrid K k) ≠ 0 := by grind
        grind }
  else p

/-- **Exact Bilinear Kernel Closure on Active-Set Sweep Trajectories**:
`⟨g_int, q_P⟩ - ∑_{k < K} y_k (q_{α_k}^T A q_{α_k}) ≤ I_ub_cert + (Y_upper K - Y_disc K)`. -/
theorem poly_bilinear_kernel_closure (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta : Rat) (heta : 0 < eta) (p : Simplex n) (K : Nat) (hK : 0 < K) :
    dot n (polyGInt n hn A eta p) (polyQSurvival n hn A eta p).val -
      sumRange K (fun k =>
        prefixWeight K k *
          bilin n A (polyPrefixCand n hn A eta p K k).val
                    (polyPrefixCand n hn A eta p K k).val) ≤
      I_ub_cert + (Y_upper K - Y_disc K) := by
  let b1 := polyBucket1 n hn A eta p K
  let flat1 := polyFlat1 n hn A eta p K
  let s2 := polyPieceSegs n hn A eta p 1
  let s3 := polyPieceSegs n hn A eta p 2
  let B := segBilinPoly2 n A
  have hb1 : ∀ j, j < K → Covers (·.a) (·.b) (alphaGrid K j) (b1 j) (alphaGrid K (j + 1)) :=
    fun j hj => polyBucket1_covers n hn A eta p hK hj
  have hs2 : Covers (·.a) (·.b) L1 s2 T1_KNOT := polyPieceSegs_covers n hn A eta p 1
  have hs3 : Covers (·.a) (·.b) T1_KNOT s3 1 := polyPieceSegs_covers n hn A eta p 2
  have hall_valid : ∀ s ∈ flat1 ++ s2 ++ s3,
      SegValid n (sweepAlpha n A eta p) (sweepBeta n A eta p) s := by
    intro s hs
    rcases List.mem_append.mp hs with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact polyFlat1_valid n hn A eta p K s h1
      · exact polyPieceSegs_valid n hn A eta p 1 s h2
    · exact polyPieceSegs_valid n hn A eta p 2 s h3
  have hB : ∀ x ∈ rangeList K b1 ++ s2 ++ s3, ∀ y ∈ rangeList K b1 ++ s2 ++ s3,
      ∀ s t, x.a ≤ s → s ≤ x.b → y.a ≤ t → t ≤ y.b →
        0 ≤ Poly2.eval2 (B x y) s t ∧ Poly2.eval2 (B x y) s t ≤ 1 := by
    intro x hx y hy s t hs0 hs1 ht0 ht1
    exact eval2_segBilinPoly2_bounds A hA0 hA1 (hall_valid x hx) (hall_valid y hy) hs0 hs1 ht0 ht1
  have hmaster := master_bilinear_kernel_bound K hK (·.a) (·.b) b1 s2 s3 hb1 hs2 hs3 B hB
  dsimp only at hmaster
  -- Step 1: Replace Piece-1 `polyPieceSegs 0` by `flat1` via partition-refinement invariance.
  have href : ∀ (F : Poly), listIntU F (polyPieceSegs n hn A eta p 0) = listIntU F flat1 := by
    intro F; funext i
    exact listIntU_eq_of_covers_valid hn A eta heta p F
      (polyPieceSegs_covers n hn A eta p 0) (polyFlat1_covers n hn A eta p hK)
      (polyPieceSegs_valid n hn A eta p 0) (polyFlat1_valid n hn A eta p K) i
  -- Step 2: Identify `⟨g_int, q_P⟩` with the 9-block `totalKernel`.
  have hcell_eq : ∀ (r1 r2 : Fin 3) (xs ys : List (AffineSeg n)),
      2 * bilin n A (listIntU (mul (pieceW r1) [1, -1]) xs) (listIntU (pieceP r2) ys) -
      2 * bilin n A (listIntU (pieceP r1) xs) (listIntU (mul (pieceW r2) [0, 1]) ys) =
      sum2 xs ys (fun x y =>
        Poly2.intRect (Poly2.mul2 (K_poly2 r1 r2) (B x y)) x.a x.b y.a y.b) := by
    intro r1 r2 xs ys
    rw [bilin_listIntU, bilin_listIntU, ← sum2_scale, ← sum2_scale, ← sum2_sub]
    apply sum2_congr; intro x _ y _
    have hcon :
        Poly2.intRect (Poly2.mul2 (K_poly2 r1 r2) (B x y)) x.a x.b y.a y.b =
        Poly2.intRect
          (Poly2.add2
            (Poly2.scale2 2 (Poly2.mul2 [(mul (pieceW r1) [1, -1], pieceP r2)] (B x y)))
            (Poly2.scale2 (-2) (Poly2.mul2 [(pieceP r1, mul (pieceW r2) [0, 1])] (B x y))))
          x.a x.b y.a y.b := by
      rw [Poly2.intRect_eq_intTrap, Poly2.intRect_eq_intTrap]
      unfold Poly2.intTrap
      apply int_congr; intro s
      rw [Poly2.eval_innerPoly, Poly2.eval_innerPoly]
      apply int_congr; intro t
      rw [Poly2.eval_sliceS, Poly2.eval_sliceS]
      rw [Poly2.eval2_mul2, Poly2.eval2_add2, Poly2.eval2_scale2, Poly2.eval2_scale2,
          Poly2.eval2_mul2, Poly2.eval2_mul2]
      unfold K_poly2
      simp only [Poly2.eval2, eval_scale]; grind
    rw [hcon, Poly2.intRect_add2, Poly2.intRect_scale2, Poly2.intRect_scale2]; grind
  have htotal_eq :
      dot n (polyGInt n hn A eta p) (polyQSurvival n hn A eta p).val =
      sum2 flat1 flat1 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 0 0) (B x y)) x.a x.b y.a y.b) +
      sum2 flat1 s2 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 0 1) (B x y)) x.a x.b y.a y.b) +
      sum2 flat1 s3 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 0 2) (B x y)) x.a x.b y.a y.b) +
      sum2 s2 flat1 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 1 0) (B x y)) x.a x.b y.a y.b) +
      sum2 s2 s2 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 1 1) (B x y)) x.a x.b y.a y.b) +
      sum2 s2 s3 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 1 2) (B x y)) x.a x.b y.a y.b) +
      sum2 s3 flat1 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 2 0) (B x y)) x.a x.b y.a y.b) +
      sum2 s3 s2 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 2 1) (B x y)) x.a x.b y.a y.b) +
      sum2 s3 s3 (fun x y => Poly2.intRect (Poly2.mul2 (K_poly2 2 2) (B x y)) x.a x.b y.a y.b) := by
    have hdot_bil :
        dot n (polyGInt n hn A eta p) (polyQSurvival n hn A eta p).val =
        bilin n A (polyV1 n hn A eta p) (polyQSurvival n hn A eta p).val -
        bilin n A (polyQSurvival n hn A eta p).val (polyV2 n hn A eta p) := by
      unfold polyGInt
      rw [dot_sub_left, dot_matTVec, dot_comm (n := n) (matVec n A (polyV2 n hn A eta p))]
      rfl
    have hv1_eq : polyV1 n hn A eta p = fun i =>
        listIntU (mul w1_global [1, -1]) flat1 i +
        listIntU (mul w2_global [1, -1]) s2 i +
        listIntU (mul w3_global [1, -1]) s3 i := by
      funext i; unfold polyV1
      rw [congrFun (href (mul w1_global [1, -1])) i]
    have hv2_eq : polyV2 n hn A eta p = fun i =>
        listIntU (mul w1_global [0, 1]) flat1 i +
        listIntU (mul w2_global [0, 1]) s2 i +
        listIntU (mul w3_global [0, 1]) s3 i := by
      funext i; unfold polyV2
      rw [congrFun (href (mul w1_global [0, 1])) i]
    have hq_eq : (polyQSurvival n hn A eta p).val = fun i =>
        2 * (listIntU P1_global flat1 i + listIntU P2_global s2 i + listIntU P3_global s3 i) := by
      funext i; change polyQSurvivalVal n hn A eta p i = _
      unfold polyQSurvivalVal
      rw [congrFun (href P1_global) i]
    rw [hdot_bil, hv1_eq, hv2_eq, hq_eq]
    rw [bilin_scale_right, bilin_scale_left]
    rw [bilin_add_left, bilin_add_left,
        bilin_add_right, bilin_add_right, bilin_add_right, bilin_add_right,
        bilin_add_right, bilin_add_right]
    rw [bilin_add_left, bilin_add_left,
        bilin_add_right, bilin_add_right, bilin_add_right, bilin_add_right,
        bilin_add_right, bilin_add_right]
    have hc00 := hcell_eq 0 0 flat1 flat1
    have hc01 := hcell_eq 0 1 flat1 s2
    have hc02 := hcell_eq 0 2 flat1 s3
    have hc10 := hcell_eq 1 0 s2 flat1
    have hc11 := hcell_eq 1 1 s2 s2
    have hc12 := hcell_eq 1 2 s2 s3
    have hc20 := hcell_eq 2 0 s3 flat1
    have hc21 := hcell_eq 2 1 s3 s2
    have hc22 := hcell_eq 2 2 s3 s3
    dsimp only [pieceW, pieceP] at hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
    have hrearr : ∀ (a00 a01 a02 a10 a11 a12 a20 a21 a22
                     b00 b01 b02 b10 b11 b12 b20 b21 b22
                     c00 c01 c02 c10 c11 c12 c20 c21 c22 : Rat),
        2 * a00 - 2 * b00 = c00 → 2 * a01 - 2 * b01 = c01 → 2 * a02 - 2 * b02 = c02 →
        2 * a10 - 2 * b10 = c10 → 2 * a11 - 2 * b11 = c11 → 2 * a12 - 2 * b12 = c12 →
        2 * a20 - 2 * b20 = c20 → 2 * a21 - 2 * b21 = c21 → 2 * a22 - 2 * b22 = c22 →
        2 * (((a00 + a01 + a02) + (a10 + a11 + a12)) + (a20 + a21 + a22)) -
        2 * (((b00 + b01 + b02) + (b10 + b11 + b12)) + (b20 + b21 + b22)) =
        (((((((c00 + c01) + c02) + c10) + c11) + c12) + c20) + c21) + c22 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _; grind
    exact hrearr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hc00 hc01 hc02 hc10 hc11 hc12 hc20 hc21 hc22
  -- Step 3: Identify `prefixQuad` with `∑_{k < K} y_k (q_{α_k}^T A q_{α_k})`.
  have hprefix_eq :
      sumRange K (fun k =>
        prefixWeight K k *
          bilin n A (polyPrefixCand n hn A eta p K k).val
                    (polyPrefixCand n hn A eta p K k).val) =
      sumRange K (fun k =>
        2 * (gPrefix (alphaGrid K k) - gPrefix (alphaGrid K (k + 1))) *
          sum2 (rangeList k b1) (rangeList k b1) (fun x y =>
            Poly2.intRect (Poly2.mul2 [(P1_global, P1_global)] (B x y)) x.a x.b y.a y.b)) := by
    apply sumRange_congr; intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      unfold prefixWeight
      rw [alphaGrid_zero, Z1_val_zero]
      simp [rangeList, sum2, sum1, listSum]
    · have hkpos : 0 < k ∧ k ≤ K := ⟨Nat.pos_of_ne_zero hk0, Nat.le_of_lt hk⟩
      have hcand : (polyPrefixCand n hn A eta p K k).val =
          fun i => (1 / Z1_val (alphaGrid K k)) * listIntU P1_global (rangeList k b1) i := by
        funext i
        unfold polyPrefixCand
        split
        · dsimp only; grind
        · contradiction
      rw [hcand, bilin_scale_left, bilin_scale_right, bilin_listIntU]
      have hα_pos : 0 < alphaGrid K k := by
        unfold alphaGrid
        have hk_p : (0 : Rat) < (k : Rat) := by
          rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hkpos.1)
        have hK_p : (0 : Rat) < (K : Rat) := by
          rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hK)
        exact rat_div_pos hk_p (by grind)
      have hZ_pos : 0 < Z1_val (alphaGrid K k) :=
        Z1_val_pos hα_pos (alphaGrid_bounds hK hkpos.2).2
      have hZ_ne : Z1_val (alphaGrid K k) ≠ 0 := by grind
      unfold prefixWeight
      grind
  rw [htotal_eq, hprefix_eq]
  exact hmaster

/-- Executable helper scanning prefix candidates `{0, ..., m - 1}` for minimum regret. -/
def polyBestCandAux (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K : Nat) : Nat → Simplex n
  | 0 => p
  | m + 1 =>
      let prev := polyBestCandAux n hn A eta p K m
      let cand := polyPrefixCand n hn A eta p K m
      if symRegret n hn A cand < symRegret n hn A prev then cand else prev

/-- Best-of-`(K + 1)` candidate selector over `{p, q_{α_0}, ..., q_{α_{K-1}}}`. -/
def polyBestCand (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K : Nat) : Simplex n :=
  polyBestCandAux n hn A eta p K K

theorem polyBestCandAux_spec (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) (eta : Rat)
    (p : Simplex n) (K : Nat) :
    ∀ m : Nat,
      symRegret n hn A (polyBestCandAux n hn A eta p K m) ≤ symRegret n hn A p ∧
      ∀ k : Nat, k < m →
        symRegret n hn A (polyBestCandAux n hn A eta p K m) ≤
          symRegret n hn A (polyPrefixCand n hn A eta p K k)
  | 0 => ⟨Rat.le_refl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1 => by
      have ih := polyBestCandAux_spec n hn A eta p K m
      dsimp only [polyBestCandAux]
      split
      · rename_i hlt
        refine ⟨by grind, fun k hk => ?_⟩
        by_cases hkm : k < m
        · have := ih.2 k hkm; grind
        · have hkeq : k = m := by omega
          rw [hkeq]; exact Rat.le_refl
      · rename_i hge
        refine ⟨ih.1, fun k hk => ?_⟩
        by_cases hkm : k < m
        · exact ih.2 k hkm
        · have hkeq : k = m := by omega
          rw [hkeq]; grind

/-- **Executable End-to-End Symmetric Nash Solver** (`polyFWSolve`):
runs grid-rounded smoothed Frank–Wolfe on the 3-piece exact polynomial potential `Φ_P^{(η)}`
to obtain a `δ`-stationary `p*`, then extracts the lowest-regret strategy among `p*` and the
`K` discrete prefix strategies `q_{α_k}`. -/
def polyFWSolve (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (eta delta : Rat) (K : Nat) : Simplex n :=
  polyBestCand n hn A eta (polyFWRun n hn A eta delta) K

theorem prefixWeight_nonneg {K : Nat} (hK : 0 < K) {k : Nat} (hk : k < K) :
    0 ≤ prefixWeight K k := by
  unfold prefixWeight
  have hab := alphaGrid_mono hK (i := k) (j := k + 1) (by omega)
  have ha0 := (alphaGrid_bounds hK (k := k) (by omega)).1
  have hb1 := (alphaGrid_bounds hK (k := k + 1) (by omega)).2
  have hdg : 0 ≤ gPrefix (alphaGrid K k) - gPrefix (alphaGrid K (k + 1)) := by
    have := gPrefix_anti ha0 hab hb1; grind
  have hZ := (Z1_val_bounds ha0 (by grind)).1
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hZ) hZ) hdg

/-- **Master Unconditional Regret Bound for `polyFWSolve`**:
for every `n > 0`, every `A ∈ [0,1]^{n×n}`, and every `η > 0`, `δ > 0`, `K > 0`,
`Reg(polyFWSolve n hn A eta delta K) < c_poly_cert + γ_0 / K + δ + 1 / (2η)`. -/
theorem polyFWSolve_regret_lt (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eta delta : Rat) (heta : 0 < eta) (hdelta : 0 < delta)
    (K : Nat) (hK : 0 < K) :
    symRegret n hn A (polyFWSolve n hn A eta delta K) <
      c_poly_cert + GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta) := by
  let p := polyFWRun n hn A eta delta
  let best := polyFWSolve n hn A eta delta K
  let cand (k : Nat) := polyPrefixCand n hn A eta p K k
  have hgap : fwGap n (polyGradPhi n hn A eta p) p (polyQSurvival n hn A eta p) < delta :=
    polyFWRun_gap_lt n hn A hA0 hA1 eta delta heta hdelta (polyQSurvival n hn A eta p)
  have hreg_p := poly_regret_le_gradInt_q n hn A hA0 eta heta p
  have hkern := poly_bilinear_kernel_closure n hn A hA0 hA1 eta heta p K hK
  have hbest := polyBestCandAux_spec n hn A eta p K K
  have hbest_p : symRegret n hn A best ≤ symRegret n hn A p := hbest.1
  have hbest_k : ∀ k, k < K → symRegret n hn A best ≤ symRegret n hn A (cand k) := hbest.2
  have hquad_sum :
      sumRange K (fun k => prefixWeight K k * bilin n A (cand k).val (cand k).val) ≤
      Y_disc K - sumRange K (fun k => prefixWeight K k * symRegret n hn A best) := by
    have h1 : sumRange K (fun k => prefixWeight K k * bilin n A (cand k).val (cand k).val) ≤
        sumRange K (fun k => prefixWeight K k * (1 - symRegret n hn A best)) := by
      apply sumRange_le; intro k hk
      have hw := prefixWeight_nonneg hK hk
      have hsr := symRegret_le_one_sub_quad hn A hA0 hA1 (cand k)
      have hbk := hbest_k k hk
      have := Rat.mul_nonneg hw (show 0 ≤ (1 - symRegret n hn A best) - bilin n A (cand k).val (cand k).val by grind)
      grind
    have h2 : sumRange K (fun k => prefixWeight K k * (1 - symRegret n hn A best)) =
        Y_disc K - sumRange K (fun k => prefixWeight K k * symRegret n hn A best) := by
      have hrew : sumRange K (fun k => prefixWeight K k * (1 - symRegret n hn A best)) =
          sumRange K (fun k => prefixWeight K k - prefixWeight K k * symRegret n hn A best) := by
        apply sumRange_congr; intro k _; grind
      rw [hrew, sumRange_sub]; rfl
    rw [h2] at h1; exact h1
  have hsum_best :
      sumRange K (fun k => prefixWeight K k * symRegret n hn A best) =
      Y_disc K * symRegret n hn A best := by
    have hrew : sumRange K (fun k => prefixWeight K k * symRegret n hn A best) =
        sumRange K (fun k => symRegret n hn A best * prefixWeight K k) := by
      apply sumRange_congr; intro k _; grind
    rw [hrew, sumRange_scale]; unfold Y_disc; grind
  have hcomb :
      (1 + Y_disc K) * symRegret n hn A best <
      (Y_upper K + I_ub_cert) + delta + 1 / (2 * eta) := by
    rw [hsum_best] at hquad_sum
    grind
  have hratio := prefix_ratio_bound K hK
  have hY0 := Y_disc_nonneg K hK
  have h1Y_ge1 : 1 ≤ 1 + Y_disc K := by grind
  have herr_pos : 0 < GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta) := by
    have hK_pos : (0 : Rat) < (K : Rat) := by
      rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hK)
    have hG_pos : 0 < GAMMA_0 / (K : Rat) := rat_div_pos (by unfold GAMMA_0; grind) hK_pos
    have hE_pos : 0 < 1 / (2 * eta) := rat_div_pos (by grind) (by grind)
    grind
  have hmul_err :
      GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta) ≤
      (1 + Y_disc K) * (GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta)) := by
    have := Rat.mul_nonneg hY0 (show 0 ≤ GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta) by grind)
    grind
  have hstrict :
      (1 + Y_disc K) * symRegret n hn A best <
      (1 + Y_disc K) * (c_poly_cert + GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta)) := by
    grind
  have hden_pos : 0 < 1 + Y_disc K := by grind
  have hdiff := rat_div_pos
    (show 0 < (1 + Y_disc K) * (c_poly_cert + GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta)) -
              (1 + Y_disc K) * symRegret n hn A best by grind) hden_pos
  have hne : 1 + Y_disc K ≠ 0 := by grind
  have hrew : ((1 + Y_disc K) * (c_poly_cert + GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta)) -
               (1 + Y_disc K) * symRegret n hn A best) / (1 + Y_disc K) =
      (c_poly_cert + GAMMA_0 / (K : Rat) + delta + 1 / (2 * eta)) - symRegret n hn A best := by
    grind
  rw [hrew] at hdiff; grind

/-- **Arbitrary-Slack Existential Bound**: for every `ε > 0`, there exists an explicit
polynomial-time rational strategy `p ∈ Δ_n` with `Reg(p) < c_poly_cert + ε`. -/
theorem exists_symmetric_nash_lt_c_poly_cert_add (n : Nat) (hn : 0 < n)
    (A : Fin n → Fin n → Rat) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1)
    (eps : Rat) (heps : 0 < eps) :
    ∃ p : Simplex n, symRegret n hn A p < c_poly_cert + eps := by
  let K := ratCeilPos (3 * GAMMA_0 / eps)
  let delta := eps / 3
  let eta := 3 / (2 * eps)
  have hK : 0 < K := ratCeilPos_pos _
  have hdelta : 0 < delta := by unfold delta; grind
  have heta : 0 < eta := rat_div_pos (by grind) (by grind)
  refine ⟨polyFWSolve n hn A eta delta K, ?_⟩
  have hlt := polyFWSolve_regret_lt n hn A hA0 hA1 eta delta heta hdelta K hK
  have hK_gt : 3 * GAMMA_0 / eps < (K : Rat) := ratCeilPos_gt _
  have hK_pos : (0 : Rat) < (K : Rat) := by
    rw [← Rat.intCast_natCast]; exact Rat.intCast_lt_intCast.mpr (Int.ofNat_lt.mpr hK)
  have hG_le : GAMMA_0 / (K : Rat) ≤ eps / 3 := by
    have hmul : 3 * GAMMA_0 < (K : Rat) * eps := by
      have h1 := Rat.mul_pos (show 0 < (K : Rat) - 3 * GAMMA_0 / eps by grind) heps
      have hne : eps ≠ 0 := by grind
      have h2 : ((K : Rat) - 3 * GAMMA_0 / eps) * eps = (K : Rat) * eps - 3 * GAMMA_0 := by grind
      grind
    have hdiv := rat_div_nonneg (show 0 ≤ (K : Rat) * eps - 3 * GAMMA_0 by grind)
      (show 0 < 3 * (K : Rat) by grind)
    have hne : (K : Rat) ≠ 0 := by grind
    have hrew : ((K : Rat) * eps - 3 * GAMMA_0) / (3 * (K : Rat)) = eps / 3 - GAMMA_0 / (K : Rat) := by
      grind
    rw [hrew] at hdiv; grind
  have heta_eq : 1 / (2 * eta) = eps / 3 := by
    dsimp only [eta]
    have hne : eps ≠ 0 := by grind
    grind
  rw [heta_eq] at hlt
  dsimp only [delta] at hlt
  grind

/-- **Unconditional Tight Certificate Bound**: every normalized finite symmetric game has a
symmetric strategy `p ∈ Δ_n` with `Reg(p) < C_POLY_STRICT_UB = 19997111 / 100000000 < 1 / 5`. -/
theorem exists_symmetric_nash_lt_cPolyUpper (n : Nat) (hn : 0 < n)
    (A : Fin n → Fin n → Rat) (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) :
    ∃ p : Simplex n, symRegret n hn A p < C_POLY_STRICT_UB := by
  have heps : 0 < C_POLY_STRICT_UB - c_poly_cert := by
    have := c_poly_cert_lt_ub; grind
  obtain ⟨p, hp⟩ := exists_symmetric_nash_lt_c_poly_cert_add n hn A hA0 hA1
    (C_POLY_STRICT_UB - c_poly_cert) heps
  exact ⟨p, by grind⟩

/-- **Parameter-Free Executable `< 1/5`-Symmetric Nash Solver** (`η = 10^5, δ = 10^{-5}, K = 2 × 10^5`). -/
def solveSymmetricNash (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat) : Simplex n :=
  polyFWSolve n hn A 100000 (1 / 100000) 200000

/-- **Unconditional Main Theorem (`< 1/5`)**:
For EVERY `n > 0` and EVERY normalized symmetric payoff matrix `A ∈ [0, 1]^{n × n}`,
the executable rational solver `solveSymmetricNash` produces a symmetric strategy `p ∈ Δ_n`
with strictly less than `1 / 5` additive Nash regret — with ZERO external hypotheses,
ZERO `sorry`, ZERO `native_decide`, and ZERO Mathlib. -/
theorem solveSymmetricNash_lt_fifth (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) :
    symRegret n hn A (solveSymmetricNash n hn A) < 1 / 5 := by
  have hlt := polyFWSolve_regret_lt n hn A hA0 hA1 100000 (1 / 100000)
    (by grind) (by grind) 200000 (by omega)
  have hcub := c_poly_cert_lt_ub
  have hnum : C_POLY_STRICT_UB + GAMMA_0 / (200000 : Rat) + (1 / 100000 : Rat) +
      1 / (2 * (100000 : Rat)) < 1 / 5 := by
    unfold C_POLY_STRICT_UB GAMMA_0; grind
  change symRegret n hn A (polyFWSolve n hn A 100000 (1 / 100000) 200000) < 1 / 5
  grind

/-- Existential form of the unconditional `< 1/5` symmetric Nash approximation theorem. -/
theorem exists_symmetric_nash_lt_fifth (n : Nat) (hn : 0 < n) (A : Fin n → Fin n → Rat)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i j, A i j ≤ 1) :
    ∃ p : Simplex n, symRegret n hn A p < 1 / 5 :=
  ⟨solveSymmetricNash n hn A, solveSymmetricNash_lt_fifth n hn A hA0 hA1⟩

end SymmetricNash
