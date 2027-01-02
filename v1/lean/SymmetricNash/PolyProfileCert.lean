/-
SymmetricNash/PolyProfileCert.lean — Kernel-Verified Unified 3-Piece Rational
Polynomial Profile Certificate (`c_poly < 0.19997111 < 1/5`).

100% pure Lean 4 stdlib over `Rat`, zero Mathlib, zero `sorry`, zero `native_decide`.
Port of `verify/verify_poly_profile_cert.py` using pure-`Int` reflection (`Poly.IPoly`)
so every Bernstein check, join identity, and exact polynomial integral reduces directly
in Lean's kernel via `decide` with zero `Rat.normalize` overhead.
-/
import SymmetricNash.Poly

namespace SymmetricNash
namespace PolyProfileCert

open Poly

/-! ### Exact 24-Coefficient 3-Piece Polynomial Profile -/

def GAMMA_0 : Rat := 20 / 17
def T1_KNOT : Rat := 7 / 8
def L1 : Rat := 1 / 2
def L2 : Rat := 3 / 8
def L3 : Rat := 1 / 8

def GAMMA_LO : Rat := 117643 / 100000
def GAMMA_HI : Rat := 117661 / 100000
def BETA_Q : Rat := 9127 / 50000
def T_HI : Rat := 18254 / 135897

def C_POLY_STRICT_UB : Rat := 19997111 / 100000000

def K1_SUB : Nat := 2
def K2_SUB : Nat := 4
def K3_SUB : Nat := 8

def D1 : Nat := 12200000
def D2 : Nat := 12200000
def D3 : Nat := 427000000

/-- Exact integer numerators of `C1`, `C2`, `C3` over denominators `D1`, `D2`, `D3`. -/
def iC1 : IPoly :=
  [12200000, -7176406, 316590, 43188, 11224, 244, 2881]

def iC2 : IPoly :=
  [5397721, -4762695, 3879844, -3018036, 2129388, -1199382, 444690, -77226]

def iC3 : IPoly :=
  [97800640, -17229450, -19484010, 118817020, -654774610, 1897442820, -3065889890, 2559356870, -869457297]

/-- Piece 1 on `J_1 = [0, 1/2]` in local coord `z = 2 s ∈ [0, 1]` (degree 6, 7 coeffs). -/
def C1 : Poly := IPoly.toScaledPoly iC1 D1

/-- Piece 2 on `J_2 = [1/2, 7/8]` in local coord `z = (s - 1/2)/(3/8) ∈ [0, 1]` (degree 7, 8 coeffs). -/
def C2 : Poly := IPoly.toScaledPoly iC2 D2

/-- Piece 3 on `J_3 = [7/8, 1]` in local coord `z = (s - 7/8)/(1/8) ∈ [0, 1]` (degree 8, 9 coeffs). -/
def C3 : Poly := IPoly.toScaledPoly iC3 D3

/-- Verify exact match with the 24 paper fractions in `verify_poly_profile_cert.py`. -/
theorem C1_eq_paper :
    C1 = [1, -58823 / 100000, 519 / 20000, 177 / 50000, 23 / 25000, 1 / 50000, 2881 / 12200000] := by
  simp only [C1, iC1, D1, IPoly.toScaledPoly, IPoly.toPoly, Poly.scale, List.map]
  congr 1 <;> first | grind | (congr 1 <;> first | grind | (congr 1 <;> first | grind | (congr 1 <;> first | grind | (congr 1 <;> first | grind | (congr 1 <;> grind)))))

theorem C2_eq_paper :
    C2 = [5397721 / 12200000, -952539 / 2440000, 15901 / 50000, -12369 / 50000,
          8727 / 50000, -9831 / 100000, 729 / 20000, -633 / 100000] := by
  simp only [C2, iC2, D2, IPoly.toScaledPoly, IPoly.toPoly, Poly.scale, List.map]
  repeat (first | rfl | (congr 1; try grind))

theorem C3_eq_paper :
    C3 = [43661 / 190625, -807 / 20000, -4563 / 100000, 13913 / 50000,
          -153343 / 100000, 222183 / 50000, -718007 / 100000, 599381 / 100000,
          -869457297 / 427000000] := by
  simp only [C3, iC3, D3, IPoly.toScaledPoly, IPoly.toPoly, Poly.scale, List.map]
  repeat (first | rfl | (congr 1; try grind))

/-- Derived local-coordinate densities `w_i(z) = -(1 / L_i) P_i'(z)`. -/
def w1_z : Poly := scale (-1 / L1) (deriv C1)
def w2_z : Poly := scale (-1 / L2) (deriv C2)
def w3_z : Poly := scale (-1 / L3) (deriv C3)

/-- Integer numerators of `w_1, w_2, w_3` over denominators `D1`, `3 * D2`, `D3`. -/
def iw1 : IPoly := IPoly.scale (-2) (IPoly.deriv iC1)
def iw2 : IPoly := IPoly.scale (-8) (IPoly.deriv iC2)
def iw3 : IPoly := IPoly.scale (-8) (IPoly.deriv iC3)

theorem eval_C1_eq (z : Rat) : eval C1 z = eval (IPoly.toPoly iC1) z / (D1 : Rat) := by
  unfold C1 IPoly.toScaledPoly; rw [eval_scale]; grind

theorem eval_C2_eq (z : Rat) : eval C2 z = eval (IPoly.toPoly iC2) z / (D2 : Rat) := by
  unfold C2 IPoly.toScaledPoly; rw [eval_scale]; grind

theorem eval_C3_eq (z : Rat) : eval C3 z = eval (IPoly.toPoly iC3) z / (D3 : Rat) := by
  unfold C3 IPoly.toScaledPoly; rw [eval_scale]; grind

theorem eval_w1_eq (z : Rat) : eval w1_z z = eval (IPoly.toPoly iw1) z / (D1 : Rat) := by
  unfold w1_z C1 IPoly.toScaledPoly iw1
  rw [eval_scale, eval_deriv_scale, IPoly.eval_scale, IPoly.eval_deriv]
  unfold L1 D1; grind

theorem eval_w2_eq (z : Rat) : eval w2_z z = eval (IPoly.toPoly iw2) z / (3 * (D2 : Rat)) := by
  unfold w2_z C2 IPoly.toScaledPoly iw2
  rw [eval_scale, eval_deriv_scale, IPoly.eval_scale, IPoly.eval_deriv]
  unfold L2 D2; grind

theorem eval_w3_eq (z : Rat) : eval w3_z z = eval (IPoly.toPoly iw3) z / (D3 : Rat) := by
  unfold w3_z C3 IPoly.toScaledPoly iw3
  rw [eval_scale, eval_deriv_scale, IPoly.eval_scale, IPoly.eval_deriv]
  unfold L3 D3; grind

/-- Exact global-coordinate piece polynomials `P_i(t)` and `w_i(t) = -P_i'(t)`. -/
def P1_global : Poly := composeLinear C1 0 (1 / L1)
def P2_global : Poly := composeLinear C2 (-L1 / L2) (1 / L2)
def P3_global : Poly := composeLinear C3 (-T1_KNOT / L3) (1 / L3)

def w1_global : Poly := neg (deriv P1_global)
def w2_global : Poly := neg (deriv P2_global)
def w3_global : Poly := neg (deriv P3_global)

/-- Piecewise global evaluation `P(t)` and `w(t)` on `[0, 1]`. -/
def evalP (t : Rat) : Rat :=
  if t ≤ L1 then eval P1_global t
  else if t ≤ T1_KNOT then eval P2_global t
  else eval P3_global t

def evalW (t : Rat) : Rat :=
  if t ≤ L1 then eval w1_global t
  else if t ≤ T1_KNOT then eval w2_global t
  else eval w3_global t

theorem eval_P1_global (t : Rat) : eval P1_global t = eval C1 (t / L1) := by
  unfold P1_global; rw [eval_composeLinear]; congr 1; unfold L1; grind

theorem eval_P2_global (t : Rat) : eval P2_global t = eval C2 ((t - L1) / L2) := by
  unfold P2_global; rw [eval_composeLinear]; congr 1; unfold L1 L2; grind

theorem eval_P3_global (t : Rat) : eval P3_global t = eval C3 ((t - T1_KNOT) / L3) := by
  unfold P3_global; rw [eval_composeLinear]; congr 1; unfold T1_KNOT L3; grind

theorem eval_w1_global (t : Rat) : eval w1_global t = eval w1_z (t / L1) := by
  unfold w1_global P1_global w1_z
  rw [eval_neg, eval_deriv_composeLinear, eval_scale]
  have harg : 0 + (1 / L1) * t = t / L1 := by unfold L1; grind
  rw [harg]; unfold L1; grind

theorem eval_w2_global (t : Rat) : eval w2_global t = eval w2_z ((t - L1) / L2) := by
  unfold w2_global P2_global w2_z
  rw [eval_neg, eval_deriv_composeLinear, eval_scale]
  have harg : -L1 / L2 + (1 / L2) * t = (t - L1) / L2 := by unfold L1 L2; grind
  rw [harg]; unfold L2; grind

theorem eval_w3_global (t : Rat) : eval w3_global t = eval w3_z ((t - T1_KNOT) / L3) := by
  unfold w3_global P3_global w3_z
  rw [eval_neg, eval_deriv_composeLinear, eval_scale]
  have harg : -T1_KNOT / L3 + (1 / L3) * t = (t - T1_KNOT) / L3 := by unfold T1_KNOT L3; grind
  rw [harg]; unfold L3; grind

/-! ### Section 1: Exact Boundary, Join, and Mass Normalization Identities -/

private theorem id_P1_0 : IPoly.evalAtInt iC1 0 = (D1 : Int) := by decide
private theorem id_P_half : IPoly.evalAtInt iC2 0 = IPoly.evalAtInt iC1 1 := by decide
private theorem id_w_half : IPoly.evalAtInt iw2 0 = 3 * IPoly.evalAtInt iw1 1 := by decide
private theorem id_haz_half : 17 * IPoly.evalAtInt iw1 1 = 40 * IPoly.evalAtInt iC1 1 := by decide
private theorem id_P_t1 : (D2 : Int) * IPoly.evalAtInt iC3 0 = (D3 : Int) * IPoly.evalAtInt iC2 1 := by decide
private theorem id_P3_1_pos : (0 : Int) < IPoly.evalAtInt iC3 1 := by decide

theorem P1_at_0 : eval C1 0 = 1 := by
  rw [eval_C1_eq]
  have h := IPoly.evalAtInt_eq iC1 0
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0, id_P1_0, IPoly.intCast_natCast] at h
  rw [← h]; unfold D1; grind

theorem P_join_half : eval C2 0 = eval C1 1 := by
  rw [eval_C2_eq, eval_C1_eq]
  have h1 := IPoly.evalAtInt_eq iC1 1
  have h2 := IPoly.evalAtInt_eq iC2 0
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h1; rw [h0] at h2
  rw [← h1, ← h2, id_P_half]; unfold D1 D2; rfl

theorem w_join_half : eval w2_z 0 = eval w1_z 1 := by
  rw [eval_w2_eq, eval_w1_eq]
  have h1 := IPoly.evalAtInt_eq iw1 1
  have h2 := IPoly.evalAtInt_eq iw2 0
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h1; rw [h0] at h2
  rw [← h1, ← h2, id_w_half]
  have hcast : ((3 * IPoly.evalAtInt iw1 1 : Int) : Rat) = 3 * ((IPoly.evalAtInt iw1 1 : Int) : Rat) := by grind
  rw [hcast]; unfold D1 D2; grind

theorem w1_hazard_half : eval w1_z 1 = 2 * GAMMA_0 * eval C1 1 := by
  rw [eval_w1_eq, eval_C1_eq]
  have h1 := IPoly.evalAtInt_eq iw1 1
  have h2 := IPoly.evalAtInt_eq iC1 1
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h1 h2
  rw [← h1, ← h2]
  have hrat : (17 : Rat) * ((IPoly.evalAtInt iw1 1 : Int) : Rat) =
      40 * ((IPoly.evalAtInt iC1 1 : Int) : Rat) := by exact_mod_cast id_haz_half
  unfold GAMMA_0 D1; grind

theorem P_join_t1 : eval C3 0 = eval C2 1 := by
  rw [eval_C3_eq, eval_C2_eq]
  have h2 := IPoly.evalAtInt_eq iC2 1
  have h3 := IPoly.evalAtInt_eq iC3 0
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h2; rw [h0] at h3
  rw [← h2, ← h3]
  have hrat : (D2 : Rat) * ((IPoly.evalAtInt iC3 0 : Int) : Rat) =
      (D3 : Rat) * ((IPoly.evalAtInt iC2 1 : Int) : Rat) := by
    have h := congrArg (fun z : Int => (z : Rat)) id_P_t1
    have hc1 : (((D2 : Int) * IPoly.evalAtInt iC3 0 : Int) : Rat) = (D2 : Rat) * ((IPoly.evalAtInt iC3 0 : Int) : Rat) := by
      have : (((D2 : Int) * IPoly.evalAtInt iC3 0 : Int) : Rat) = ((D2 : Int) : Rat) * ((IPoly.evalAtInt iC3 0 : Int) : Rat) := by grind
      rw [this, IPoly.intCast_natCast]
    have hc2 : (((D3 : Int) * IPoly.evalAtInt iC2 1 : Int) : Rat) = (D3 : Rat) * ((IPoly.evalAtInt iC2 1 : Int) : Rat) := by
      have : (((D3 : Int) * IPoly.evalAtInt iC2 1 : Int) : Rat) = ((D3 : Int) : Rat) * ((IPoly.evalAtInt iC2 1 : Int) : Rat) := by grind
      rw [this, IPoly.intCast_natCast]
    rw [hc1, hc2] at h; exact h
  unfold D2 D3 at hrat ⊢; grind

theorem P3_at_1_pos : (0 : Rat) < eval C3 1 := by
  rw [eval_C3_eq]
  have h3 := IPoly.evalAtInt_eq iC3 1
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h3
  rw [← h3]
  exact rat_div_pos (IPoly.rat_intCast_pos id_P3_1_pos) (by unfold D3; grind)

def I1_mass : Rat := L1 * int C1 0 1
def I2_mass : Rat := L2 * int C2 0 1
def I3_mass : Rat := L3 * int C3 0 1

-- Exact integer masses over common denominator `2520 * 8 * D3 = 8608320000000`:
-- `I1 = (1/2) * (1/D1) * (scaledInt01 iC1 2520 / 2520)`, and `D3 = 35 * D1 = 35 * D2`!
private theorem div_2520_C1 : IPoly.dividesRange 2520 iC1.length = true := by decide
private theorem div_2520_C2 : IPoly.dividesRange 2520 iC2.length = true := by decide
private theorem div_2520_C3 : IPoly.dividesRange 2520 iC3.length = true := by decide

private theorem id_mass_total :
    4 * 35 * IPoly.scaledInt01 iC1 2520 +
    3 * 35 * IPoly.scaledInt01 iC2 2520 +
    IPoly.scaledInt01 iC3 2520 = 4 * 2520 * (D3 : Int) := by decide

theorem I1_mass_eq : I1_mass = ((IPoly.scaledInt01 iC1 2520 : Int) : Rat) / (5040 * (D1 : Rat)) := by
  unfold I1_mass C1 IPoly.toScaledPoly
  rw [int_scale]
  have hs := IPoly.scaledInt01_eq iC1 2520 (by omega) div_2520_C1
  unfold L1 D1 at *; grind

theorem I2_mass_eq : I2_mass = (3 * ((IPoly.scaledInt01 iC2 2520 : Int) : Rat)) / (20160 * (D2 : Rat)) := by
  unfold I2_mass C2 IPoly.toScaledPoly
  rw [int_scale]
  have hs := IPoly.scaledInt01_eq iC2 2520 (by omega) div_2520_C2
  unfold L2 D2 at *; grind

theorem I3_mass_eq : I3_mass = ((IPoly.scaledInt01 iC3 2520 : Int) : Rat) / (20160 * (D3 : Rat)) := by
  unfold I3_mass C3 IPoly.toScaledPoly
  rw [int_scale]
  have hs := IPoly.scaledInt01_eq iC3 2520 (by omega) div_2520_C3
  unfold L3 D3 at *; grind

theorem total_mass_eq_half : I1_mass + I2_mass + I3_mass = 1 / 2 := by
  rw [I1_mass_eq, I2_mass_eq, I3_mass_eq]
  have hrat : (140 : Rat) * ((IPoly.scaledInt01 iC1 2520 : Int) : Rat) +
      105 * ((IPoly.scaledInt01 iC2 2520 : Int) : Rat) +
      ((IPoly.scaledInt01 iC3 2520 : Int) : Rat) = 10080 * (D3 : Rat) := by
    have h := congrArg (fun z : Int => (z : Rat)) id_mass_total
    have hR : ((4 * 2520 * (D3 : Int) : Int) : Rat) = 10080 * (D3 : Rat) := by
      have : ((4 * 2520 * (D3 : Int) : Int) : Rat) = 10080 * ((D3 : Int) : Rat) := by grind
      rw [this, IPoly.intCast_natCast]
    rw [hR] at h
    grind
  unfold D3 at hrat; unfold D1 D2 D3; grind

theorem int_P1_global_eq : int P1_global 0 L1 = I1_mass := by
  unfold P1_global I1_mass
  have h := int_change_of_var (composeLinear C1 0 (1 / L1)) 0 L1
  have h0L : (0 : Rat) + L1 = L1 := by grind
  rw [h0L] at h; rw [← h]; congr 1
  apply int_congr; intro z
  rw [eval_composeLinear, eval_composeLinear]; congr 1; unfold L1; grind

theorem int_P2_global_eq : int P2_global L1 T1_KNOT = I2_mass := by
  unfold P2_global I2_mass
  have h := int_change_of_var (composeLinear C2 (-L1 / L2) (1 / L2)) L1 L2
  have hL : L1 + L2 = T1_KNOT := by unfold L1 L2 T1_KNOT; grind
  rw [hL] at h; rw [← h]; congr 1
  apply int_congr; intro z
  rw [eval_composeLinear, eval_composeLinear]; congr 1; unfold L1 L2; grind

theorem int_P3_global_eq : int P3_global T1_KNOT 1 = I3_mass := by
  unfold P3_global I3_mass
  have h := int_change_of_var (composeLinear C3 (-T1_KNOT / L3) (1 / L3)) T1_KNOT L3
  have hL : T1_KNOT + L3 = 1 := by unfold T1_KNOT L3; grind
  rw [hL] at h; rw [← h]; congr 1
  apply int_congr; intro z
  rw [eval_composeLinear, eval_composeLinear]; congr 1; unfold T1_KNOT L3; grind

theorem int_P_total :
    int P1_global 0 L1 + int P2_global L1 T1_KNOT + int P3_global T1_KNOT 1 = 1 / 2 := by
  rw [int_P1_global_eq, int_P2_global_eq, int_P3_global_eq]
  exact total_mass_eq_half

/-! ### Section 2: All 10 Pure-`Int` Kernel-Verified 1D Bernstein Checks -/

-- Piece 1 integer polynomials
def iQ1 : IPoly := IPoly.sub (IPoly.scale 40 iC1) (IPoly.mul iw1 [34, -17])
def iQ1_tilde : IPoly := [4392, 2196, -51972, 323300, -671244, 472484]
def iQ1_lo : IPoly := IPoly.sub (IPoly.mul iw1 [100000, -50000]) (IPoly.scale 117643 iC1)
def iXw1p : IPoly := IPoly.add iw1 (0 :: IPoly.deriv iw1)

-- Piece 2 integer polynomials
def iQ2_lo : IPoly := IPoly.sub (IPoly.mul (IPoly.scale (-17) (IPoly.deriv iC2)) [4, 3]) (IPoly.scale 60 iC2)
def iQ2_lo_tilde : IPoly := [1000361, -12855384, 63648132, -154368552, 196371810, -125996964, 32203242]
def iQ2_hi : IPoly := IPoly.sub (IPoly.scale 60 iC2) (IPoly.mul (IPoly.scale (-17) (IPoly.deriv iC2)) [4, -3])
def iQ2_hi_tilde : IPoly := [484794529, -778632792, 859870884, -714421752, 415313010, -146153316, 22936122]
def iQ2_sliver : IPoly :=
  IPoly.sub (IPoly.scale 352983 iC2) (IPoly.mul (IPoly.scale (-100000) (IPoly.deriv iC2)) [4, 3])

-- Piece 3 integer polynomials
def iQ3_lo : IPoly := IPoly.sub (IPoly.mul iw3 [119, 17]) (IPoly.scale 160 iC3)
def iQ3_beta : IPoly := IPoly.sub (IPoly.scale 9127 iC3) (IPoly.mul iw3 [6250, -6250])

-- Exact factorizations (Checks 1, 5, 6) — instant pure-`Int` kernel `decide`!
private theorem q1_factor : IPoly.allZero (IPoly.sub iQ1 (IPoly.mul [1, -1] iQ1_tilde)) = true := by decide
private theorem q2_lo_factor : IPoly.allZero (IPoly.sub iQ2_lo (IPoly.mul [0, 1] iQ2_lo_tilde)) = true := by decide
private theorem q2_hi_factor : IPoly.allZero (IPoly.sub iQ2_hi (IPoly.mul [0, 1] iQ2_hi_tilde)) = true := by decide

-- All 10 1D Bernstein checks (pure-`Int` kernel `decide`, ZERO `native_decide`)
private theorem check1_bern : IPoly.iSubBernsteinCheck iQ1_tilde K1_SUB = true := by decide
private theorem check2_bern : IPoly.iSubBernsteinCheck iQ1_lo K1_SUB = true := by decide
private theorem check3_bern : IPoly.iSubBernsteinCheckStrict iw1 1 = true := by decide
private theorem check4_bern : IPoly.iSubBernsteinCheck iXw1p 1 = true := by decide
private theorem check5_bern : IPoly.iSubBernsteinCheck iQ2_lo_tilde K2_SUB = true := by decide
private theorem check6_bern : IPoly.iSubBernsteinCheck iQ2_hi_tilde K2_SUB = true := by decide
private theorem check7_bern : IPoly.iSubBernsteinCheck iQ2_sliver K2_SUB = true := by decide
private theorem check8_bern : IPoly.iSubBernsteinCheckStrict iw2 1 = true := by decide
private theorem check9a_bern : IPoly.iSubBernsteinCheckStrict iw3 K3_SUB = true := by decide
private theorem check9b_bern : IPoly.iSubBernsteinCheck iQ3_lo K3_SUB = true := by decide
private theorem check10a_bern : IPoly.iSubBernsteinCheck iQ3_beta K3_SUB = true := by decide

theorem params_order :
    0 < GAMMA_LO ∧ GAMMA_LO ≤ GAMMA_0 ∧ GAMMA_0 ≤ GAMMA_HI ∧
    0 < BETA_Q ∧ BETA_Q ≤ GAMMA_0 ∧ 0 < T_HI ∧ T_HI < L1 ∧
    T_HI = BETA_Q / (GAMMA_LO + BETA_Q) := by
  unfold GAMMA_LO GAMMA_0 GAMMA_HI BETA_Q T_HI L1
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-! ### Pointwise Consequences on Each Piece -/

theorem w1_z_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval w1_z z := by
  rw [eval_w1_eq]
  exact rat_div_pos (IPoly.iSubBernsteinCheckStrict_sound iw1 1 (by omega) check3_bern z hz0 hz1)
    (by unfold D1; grind)

theorem w2_z_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval w2_z z := by
  rw [eval_w2_eq]
  exact rat_div_pos (IPoly.iSubBernsteinCheckStrict_sound iw2 1 (by omega) check8_bern z hz0 hz1)
    (by unfold D2; grind)

theorem w3_z_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval w3_z z := by
  rw [eval_w3_eq]
  exact rat_div_pos (IPoly.iSubBernsteinCheckStrict_sound iw3 K3_SUB (by unfold K3_SUB; omega) check9a_bern z hz0 hz1)
    (by unfold D3; grind)

theorem q1_z_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    eval w1_z z * (1 - z / 2) ≤ GAMMA_0 * eval C1 z := by
  have hfac := IPoly.eval_eq_of_sub_allZero iQ1 (IPoly.mul [1, -1] iQ1_tilde) q1_factor z
  have hqt := IPoly.iSubBernsteinCheck_sound iQ1_tilde K1_SUB (by unfold K1_SUB; omega) check1_bern z hz0 hz1
  have h1z : 0 ≤ eval (IPoly.toPoly [1, -1]) z := by simp [IPoly.toPoly, eval]; grind
  have hnn : 0 ≤ eval (IPoly.toPoly iQ1) z := by
    rw [hfac, IPoly.eval_mul]; exact Rat.mul_nonneg h1z hqt
  unfold iQ1 at hnn
  rw [IPoly.eval_sub, IPoly.eval_scale, IPoly.eval_mul] at hnn
  have hlin : eval (IPoly.toPoly [34, -17]) z = 34 - 17 * z := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w1_eq, eval_C1_eq]; unfold GAMMA_0 D1; grind

theorem q1_lo_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    GAMMA_LO * eval C1 z ≤ eval w1_z z * (1 - z / 2) := by
  have hnn := IPoly.iSubBernsteinCheck_sound iQ1_lo K1_SUB (by unfold K1_SUB; omega) check2_bern z hz0 hz1
  unfold iQ1_lo at hnn
  rw [IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_scale] at hnn
  have hlin : eval (IPoly.toPoly [100000, -50000]) z = 100000 - 50000 * z := by
    simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w1_eq, eval_C1_eq]; unfold GAMMA_LO D1; grind

private theorem poly_deriv_scale (c : Rat) (p : Poly) : deriv (scale c p) = scale c (deriv p) := by
  induction p with
  | nil => rfl
  | cons a cs ih =>
    simp only [scale, deriv]
    have hadd : ∀ p q : Poly, add (scale c p) (scale c q) = scale c (add p q) := by
      intro p
      induction p with
      | nil => intro q; cases q <;> rfl
      | cons x xs ihx =>
        intro q
        cases q with
        | nil => rfl
        | cons y ys =>
          simp only [scale, add]
          congr 1; · grind
          · exact ihx ys
    have hzero : (0 : Rat) :: scale c (deriv cs) = scale c (0 :: deriv cs) := by
      simp only [scale]; congr 1; grind
    rw [ih, hzero, hadd]

private theorem ipoly_toPoly_scale (c : Int) (p : IPoly) :
    IPoly.toPoly (IPoly.scale c p) = scale (c : Rat) (IPoly.toPoly p) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [IPoly.scale, IPoly.toPoly, List.map_cons, scale] at ih ⊢
    rw [ih]; congr 1; grind

theorem xw1p_z_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ eval w1_z z + z * eval (deriv w1_z) z := by
  have hnn := IPoly.iSubBernsteinCheck_sound iXw1p 1 (by omega) check4_bern z hz0 hz1
  unfold iXw1p at hnn
  rw [IPoly.eval_add, IPoly.eval_toPoly_cons, IPoly.eval_deriv] at hnn
  have hdw1 : eval (deriv w1_z) z = eval (deriv (IPoly.toPoly iw1)) z / (D1 : Rat) := by
    unfold w1_z C1 IPoly.toScaledPoly iw1
    rw [poly_deriv_scale, poly_deriv_scale, poly_deriv_scale,
      ipoly_toPoly_scale, poly_deriv_scale, IPoly.toPoly_deriv,
      eval_scale, eval_scale, eval_scale]
    unfold L1 D1; grind
  rw [eval_w1_eq, hdw1]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0] at hnn; unfold D1 at *; grind

theorem q2_lo_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    GAMMA_0 * eval C2 z ≤ eval w2_z z * (L1 + L2 * z) := by
  have hfac := IPoly.eval_eq_of_sub_allZero iQ2_lo (IPoly.mul [0, 1] iQ2_lo_tilde) q2_lo_factor z
  have hqt := IPoly.iSubBernsteinCheck_sound iQ2_lo_tilde K2_SUB (by unfold K2_SUB; omega) check5_bern z hz0 hz1
  have hze : 0 ≤ eval (IPoly.toPoly [0, 1]) z := by simp [IPoly.toPoly, eval]; grind
  have hnn : 0 ≤ eval (IPoly.toPoly iQ2_lo) z := by
    rw [hfac, IPoly.eval_mul]; exact Rat.mul_nonneg hze hqt
  unfold iQ2_lo at hnn
  rw [IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_scale, IPoly.eval_scale, IPoly.eval_deriv] at hnn
  have hlin : eval (IPoly.toPoly [4, 3]) z = 4 + 3 * z := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w2_eq, eval_C2_eq]; unfold iw2
  rw [IPoly.eval_scale, IPoly.eval_deriv]
  unfold GAMMA_0 L1 L2 D2; grind

theorem q2_hi_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    eval w2_z z * (L1 - L2 * z) ≤ GAMMA_0 * eval C2 z := by
  have hfac := IPoly.eval_eq_of_sub_allZero iQ2_hi (IPoly.mul [0, 1] iQ2_hi_tilde) q2_hi_factor z
  have hqt := IPoly.iSubBernsteinCheck_sound iQ2_hi_tilde K2_SUB (by unfold K2_SUB; omega) check6_bern z hz0 hz1
  have hze : 0 ≤ eval (IPoly.toPoly [0, 1]) z := by simp [IPoly.toPoly, eval]; grind
  have hnn : 0 ≤ eval (IPoly.toPoly iQ2_hi) z := by
    rw [hfac, IPoly.eval_mul]; exact Rat.mul_nonneg hze hqt
  unfold iQ2_hi at hnn
  rw [IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_scale, IPoly.eval_scale, IPoly.eval_deriv] at hnn
  have hlin : eval (IPoly.toPoly [4, -3]) z = 4 - 3 * z := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w2_eq, eval_C2_eq]; unfold iw2
  rw [IPoly.eval_scale, IPoly.eval_deriv]
  unfold GAMMA_0 L1 L2 D2; grind

theorem q2_sliver_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    eval w2_z z * (L1 + L2 * z) ≤ GAMMA_HI * eval C2 z := by
  have hnn := IPoly.iSubBernsteinCheck_sound iQ2_sliver K2_SUB (by unfold K2_SUB; omega) check7_bern z hz0 hz1
  unfold iQ2_sliver at hnn
  rw [IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_scale, IPoly.eval_scale, IPoly.eval_deriv] at hnn
  have hlin : eval (IPoly.toPoly [4, 3]) z = 4 + 3 * z := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w2_eq, eval_C2_eq]; unfold iw2
  rw [IPoly.eval_scale, IPoly.eval_deriv]
  unfold GAMMA_HI L1 L2 D2; grind

theorem q3_lo_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    GAMMA_0 * eval C3 z ≤ eval w3_z z * (T1_KNOT + L3 * z) := by
  have hnn := IPoly.iSubBernsteinCheck_sound iQ3_lo K3_SUB (by unfold K3_SUB; omega) check9b_bern z hz0 hz1
  unfold iQ3_lo at hnn
  rw [IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_scale] at hnn
  have hlin : eval (IPoly.toPoly [119, 17]) z = 119 + 17 * z := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w3_eq, eval_C3_eq]; unfold GAMMA_0 T1_KNOT L3 D3; grind

theorem q3_beta_nonneg {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    eval w3_z z * (L3 * (1 - z)) ≤ BETA_Q * eval C3 z := by
  have hnn := IPoly.iSubBernsteinCheck_sound iQ3_beta K3_SUB (by unfold K3_SUB; omega) check10a_bern z hz0 hz1
  unfold iQ3_beta at hnn
  rw [IPoly.eval_sub, IPoly.eval_scale, IPoly.eval_mul] at hnn
  have hlin : eval (IPoly.toPoly [6250, -6250]) z = 6250 * (1 - z) := by simp [IPoly.toPoly, eval]; grind
  rw [hlin] at hnn
  rw [eval_w3_eq, eval_C3_eq]; unfold BETA_Q L3 D3; grind

/-- Antitonicity & strict positivity of `C1, C2, C3` on `[0, 1]`. -/
theorem C1_anti {z1 z2 : Rat} (h0 : 0 ≤ z1) (h12 : z1 ≤ z2) (h2 : z2 ≤ 1) :
    eval C1 z2 ≤ eval C1 z1 := by
  apply anti_of_deriv_nonpos C1 0 1 _ h0 h12 h2
  intro z hz0 hz1
  have hw := w1_z_pos hz0 hz1
  unfold w1_z at hw; rw [eval_scale] at hw; unfold L1 at hw; grind

theorem C2_anti {z1 z2 : Rat} (h0 : 0 ≤ z1) (h12 : z1 ≤ z2) (h2 : z2 ≤ 1) :
    eval C2 z2 ≤ eval C2 z1 := by
  apply anti_of_deriv_nonpos C2 0 1 _ h0 h12 h2
  intro z hz0 hz1
  have hw := w2_z_pos hz0 hz1
  unfold w2_z at hw; rw [eval_scale] at hw; unfold L2 at hw; grind

theorem C3_anti {z1 z2 : Rat} (h0 : 0 ≤ z1) (h12 : z1 ≤ z2) (h2 : z2 ≤ 1) :
    eval C3 z2 ≤ eval C3 z1 := by
  apply anti_of_deriv_nonpos C3 0 1 _ h0 h12 h2
  intro z hz0 hz1
  have hw := w3_z_pos hz0 hz1
  unfold w3_z at hw; rw [eval_scale] at hw; unfold L3 at hw; grind

theorem C3_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval C3 z := by
  have hle := C3_anti hz0 hz1 (by grind); have h1 := P3_at_1_pos; grind

theorem C2_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval C2 z := by
  have hle := C2_anti hz0 hz1 (by grind); have hj := P_join_t1
  have h3 := C3_pos (z := 0) (by grind) (by grind); grind

theorem C1_pos {z : Rat} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 < eval C1 z := by
  have hle := C1_anti hz0 hz1 (by grind); have hj := P_join_half
  have h2 := C2_pos (z := 0) (by grind) (by grind); grind

/-! ### Section 3: Exact Majorant Integrals & Pure-`Int` `< 1/5` Certification -/

/-- `Z1_z(z) = ∫_0^{z/2} P_1(t) dt` and `T1_z(z) = ∫_0^{z/2} t w_1(t) dt`. -/
def Z1_z : Poly := scale L1 (antideriv C1)
def T1_z : Poly := scale (L1 * L1) (antideriv (0 :: w1_z))
def sw1_z : Poly := 0 :: scale L1 w1_z

def Y_cert : Rat :=
  2 * int (mul (sub (scale GAMMA_0 C1) sw1_z) Z1_z) 0 1

def I11_cert : Rat :=
  int (sub (mul sw1_z Z1_z) (mul C1 T1_z)) 0 1

def Z1_flip : Poly := composeLinear Z1_z 1 (-2 * L2)
def T1_flip : Poly := composeLinear T1_z 1 (-2 * L2)

def I21_main_cert : Rat :=
  2 * L2 * int (sub (mul (mul w2_z [L1, -L2]) Z1_flip) (mul C2 T1_flip)) 0 1

def delta0_cert : Rat := (GAMMA_HI - GAMMA_LO) / (4 * GAMMA_LO)

def I21_sliver_cert : Rat :=
  L2 * delta0_cert * 2 * eval C1 1 * (GAMMA_HI - GAMMA_LO)

def z_hi_cert : Rat := T_HI / L1
def beta_prime_cert : Rat := (GAMMA_0 / GAMMA_LO) * BETA_Q

def I31_cert : Rat :=
  2 * I3_mass * (beta_prime_cert * eval Z1_z z_hi_cert - eval T1_z z_hi_cert)

def I_ub_cert : Rat := I11_cert + I21_main_cert + I21_sliver_cert + I31_cert

def c_poly_cert : Rat := (Y_cert + I_ub_cert) / (1 + Y_cert)

-- Pure-`Int` representations of `Z1_z`, `T1_z`, and all 5 majorant integrals
def iZ1 : IPoly := IPoly.scaledAntideriv iC1 420
def iT1 : IPoly := IPoly.scaledAntideriv (0 :: iw1) 840

private theorem div_420_C1 : IPoly.dividesRange 420 iC1.length = true := by decide
private theorem div_840_xw1 : IPoly.dividesRange 840 (0 :: iw1).length = true := by decide

theorem eval_Z1_eq (z : Rat) : eval Z1_z z = eval (IPoly.toPoly iZ1) z / (840 * (D1 : Rat)) := by
  unfold Z1_z C1 IPoly.toScaledPoly iZ1
  rw [eval_scale, eval_antideriv_scale]
  have h := IPoly.eval_scaledAntideriv iC1 420 (by omega) div_420_C1 z
  rw [h]; unfold L1 D1; grind

theorem eval_T1_eq (z : Rat) : eval T1_z z = eval (IPoly.toPoly iT1) z / (3360 * (D1 : Rat)) := by
  unfold T1_z iT1
  rw [eval_scale]
  have hpoly : eval (antideriv (0 :: w1_z)) z = eval (antideriv (IPoly.toPoly (0 :: iw1))) z / (D1 : Rat) := by
    have hcongr : int (0 :: w1_z) 0 z = int (scale (1 / (D1 : Rat)) (IPoly.toPoly (0 :: iw1))) 0 z := by
      apply int_congr; intro x
      rw [eval_cons, eval_scale, IPoly.eval_toPoly_cons, eval_w1_eq]
      have h0 : ((0 : Int) : Rat) = 0 := rfl
      rw [h0]; unfold D1; grind
    rw [int_scale] at hcongr
    unfold int at hcongr
    have h0a : eval (antideriv (0 :: w1_z)) 0 = 0 := by simp [antideriv]; grind
    have h0b : eval (antideriv (IPoly.toPoly (0 :: iw1))) 0 = 0 := by simp [antideriv]; grind
    rw [h0a, h0b] at hcongr
    unfold D1 at *; grind
  rw [hpoly]
  have h := IPoly.eval_scaledAntideriv (0 :: iw1) 840 (by omega) div_840_xw1 z
  rw [h]; unfold L1 D1; grind

-- Integer integrands for `Y_cert`, `I11_cert`, `I21_main_cert`
def iY_int : IPoly := IPoly.mul (IPoly.sub (IPoly.scale 40 iC1) (0 :: IPoly.scale 17 iw1)) iZ1
def iI11_int : IPoly := IPoly.sub (IPoly.mul (0 :: IPoly.scale 2 iw1) iZ1) (IPoly.mul iC1 iT1)

def iZ1_flip : IPoly := IPoly.shiftScale iZ1 9 4 (-3) 4
def iT1_flip : IPoly := IPoly.shiftScale iT1 9 4 (-3) 4
def iI21_int : IPoly :=
  IPoly.sub
    (IPoly.mul (IPoly.mul iw2 [4, -3]) iZ1_flip)
    (IPoly.mul (IPoly.scale 6 iC2) iT1_flip)

private theorem div_Y : IPoly.dividesRange 360360 iY_int.length = true := by decide
private theorem div_I11 : IPoly.dividesRange 360360 iI11_int.length = true := by decide
private theorem div_I21 : IPoly.dividesRange 12252240 iI21_int.length = true := by decide

def Y_num : Int := IPoly.scaledInt01 iY_int 360360
def Y_den : Nat := 17 * 840 * 360360 * D1 * D1

theorem Y_cert_eq : Y_cert = (Y_num : Rat) / (Y_den : Rat) := by
  unfold Y_cert Y_num Y_den
  have hc : int (mul (sub (scale GAMMA_0 C1) sw1_z) Z1_z) 0 1 =
      int (scale (1 / (34 * 840 * (D1 : Rat) * (D1 : Rat))) (IPoly.toPoly iY_int)) 0 1 := by
    apply int_congr; intro z
    unfold iY_int
    rw [eval_mul, eval_sub, eval_scale, eval_scale, IPoly.eval_mul, IPoly.eval_sub,
      IPoly.eval_scale, IPoly.eval_toPoly_cons, IPoly.eval_scale, eval_C1_eq, eval_Z1_eq]
    unfold sw1_z; rw [eval_cons, eval_scale, eval_w1_eq]
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [h0]; unfold GAMMA_0 L1 D1; grind
  rw [hc, int_scale]
  have hs := IPoly.scaledInt01_eq iY_int 360360 (by omega) div_Y
  unfold D1 at *; grind

def I11_num : Int := IPoly.scaledInt01 iI11_int 360360
def I11_den : Nat := 3360 * 360360 * D1 * D1

theorem I11_cert_eq : I11_cert = (I11_num : Rat) / (I11_den : Rat) := by
  unfold I11_cert I11_num I11_den
  have hc : int (sub (mul sw1_z Z1_z) (mul C1 T1_z)) 0 1 =
      int (scale (1 / (3360 * (D1 : Rat) * (D1 : Rat))) (IPoly.toPoly iI11_int)) 0 1 := by
    apply int_congr; intro z
    unfold iI11_int
    rw [eval_sub, eval_mul, eval_mul, eval_scale, IPoly.eval_sub, IPoly.eval_mul, IPoly.eval_mul,
      IPoly.eval_toPoly_cons, IPoly.eval_scale, eval_C1_eq, eval_Z1_eq, eval_T1_eq]
    unfold sw1_z; rw [eval_cons, eval_scale, eval_w1_eq]
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [h0]; unfold L1 D1; grind
  rw [hc, int_scale]
  have hs := IPoly.scaledInt01_eq iI11_int 360360 (by omega) div_I11
  unfold D1 at *; grind

def I21_main_num : Int := IPoly.scaledInt01 iI21_int 12252240
def I21_main_den : Nat := 32 * 840 * 262144 * 12252240 * D2 * D1

theorem I21_main_cert_eq : I21_main_cert = (I21_main_num : Rat) / (I21_main_den : Rat) := by
  unfold I21_main_cert I21_main_num I21_main_den
  have hZf : ∀ z : Rat, eval Z1_flip z = eval (IPoly.toPoly iZ1_flip) z / (262144 * 840 * (D1 : Rat)) := by
    intro z
    unfold Z1_flip iZ1_flip
    rw [eval_composeLinear, eval_Z1_eq, IPoly.eval_shiftScale iZ1 9 (by decide) 4 (-3) 4 (by omega) z]
    have harg : (((4 : Int) : Rat) + ((-3 : Int) : Rat) * z) / ((4 : Nat) : Rat) = 1 + -2 * L2 * z := by
      unfold L2; grind
    have hpow : rpow ((4 : Nat) : Rat) 9 = 262144 := by simp [rpow]; grind
    rw [harg, hpow]; unfold D1; grind
  have hTf : ∀ z : Rat, eval T1_flip z = eval (IPoly.toPoly iT1_flip) z / (262144 * 3360 * (D1 : Rat)) := by
    intro z
    unfold T1_flip iT1_flip
    rw [eval_composeLinear, eval_T1_eq, IPoly.eval_shiftScale iT1 9 (by decide) 4 (-3) 4 (by omega) z]
    have harg : (((4 : Int) : Rat) + ((-3 : Int) : Rat) * z) / ((4 : Nat) : Rat) = 1 + -2 * L2 * z := by
      unfold L2; grind
    have hpow : rpow ((4 : Nat) : Rat) 9 = 262144 := by simp [rpow]; grind
    rw [harg, hpow]; unfold D1; grind
  have hc : int (sub (mul (mul w2_z [L1, -L2]) Z1_flip) (mul C2 T1_flip)) 0 1 =
      int (scale (1 / (24 * 840 * 262144 * (D2 : Rat) * (D1 : Rat))) (IPoly.toPoly iI21_int)) 0 1 := by
    apply int_congr; intro z
    unfold iI21_int
    rw [eval_sub, eval_mul, eval_mul, eval_mul, eval_scale, IPoly.eval_sub, IPoly.eval_mul,
      IPoly.eval_mul, IPoly.eval_mul, IPoly.eval_scale, eval_w2_eq, eval_C2_eq, hZf, hTf]
    have hlin1 : eval ([L1, -L2] : Poly) z = L1 - L2 * z := by simp [eval]; grind
    have hlin2 : eval (IPoly.toPoly [4, -3]) z = 4 - 3 * z := by simp [IPoly.toPoly, eval]; grind
    rw [hlin1, hlin2]; unfold L1 L2 D1 D2; grind
  rw [hc, int_scale]
  have hs := IPoly.scaledInt01_eq iI21_int 12252240 (by omega) div_I21
  unfold L2 D1 D2 at *; grind

-- Exact integer evaluation of `I21_sliver_cert` and `I31_cert`
def I21_sliver_num : Int := 3 * 18 * 18 * IPoly.evalAtInt iC1 1
def I21_sliver_den : Nat := 16 * 117643 * 100000 * D1

theorem I21_sliver_cert_eq : I21_sliver_cert = (I21_sliver_num : Rat) / (I21_sliver_den : Rat) := by
  unfold I21_sliver_cert delta0_cert I21_sliver_num I21_sliver_den
  rw [eval_C1_eq]
  have h1 := IPoly.evalAtInt_eq iC1 1
  have h1c : ((1 : Int) : Rat) = 1 := rfl
  rw [h1c] at h1; rw [← h1]
  unfold L2 GAMMA_HI GAMMA_LO D1; grind

-- `z_hi_cert = 36508 / 135897`, `iZ1.length = 8 ≤ 9`, `iT1.length = 9 ≤ 9`
def zHiNum : Int := 36508
def zHiDen : Nat := 135897
def iZ1_zhi_num : Int := IPoly.evalAtInt (IPoly.shiftScale iZ1 9 zHiNum 0 zHiDen) 0
def iT1_zhi_num : Int := IPoly.evalAtInt (IPoly.shiftScale iT1 9 zHiNum 0 zHiDen) 0

def I31_num : Int :=
  IPoly.scaledInt01 iC3 2520 * (160 * 9127 * iZ1_zhi_num - 17 * 117643 * iT1_zhi_num)
def I31_den : Nat :=
  10080 * D3 * 17 * 117643 * 3360 * D1 * (zHiDen ^ 9)

theorem I31_cert_eq : I31_cert = (I31_num : Rat) / (I31_den : Rat) := by
  unfold I31_cert I31_num I31_den
  rw [I3_mass_eq, eval_Z1_eq, eval_T1_eq]
  have hZ : eval (IPoly.toPoly iZ1) z_hi_cert =
      (iZ1_zhi_num : Rat) / ((zHiDen ^ 9 : Nat) : Rat) := by
    unfold iZ1_zhi_num
    rw [IPoly.evalAtInt_eq]
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [h0, IPoly.eval_shiftScale iZ1 9 (by decide) zHiNum 0 zHiDen (by unfold zHiDen; omega) 0]
    have harg : ((zHiNum : Rat) + ((0 : Int) : Rat) * 0) / (zHiDen : Rat) = z_hi_cert := by
      unfold zHiNum zHiDen z_hi_cert T_HI L1; grind
    have hpow : rpow (zHiDen : Rat) 9 = ((zHiDen ^ 9 : Nat) : Rat) := by
      unfold zHiDen; simp [rpow]; grind
    have hnz : ((zHiDen ^ 9 : Nat) : Rat) ≠ 0 := by unfold zHiDen; grind
    rw [harg, hpow]; grind
  have hT : eval (IPoly.toPoly iT1) z_hi_cert =
      (iT1_zhi_num : Rat) / ((zHiDen ^ 9 : Nat) : Rat) := by
    unfold iT1_zhi_num
    rw [IPoly.evalAtInt_eq]
    have h0 : ((0 : Int) : Rat) = 0 := rfl
    rw [h0, IPoly.eval_shiftScale iT1 9 (by decide) zHiNum 0 zHiDen (by unfold zHiDen; omega) 0]
    have harg : ((zHiNum : Rat) + ((0 : Int) : Rat) * 0) / (zHiDen : Rat) = z_hi_cert := by
      unfold zHiNum zHiDen z_hi_cert T_HI L1; grind
    have hpow : rpow (zHiDen : Rat) 9 = ((zHiDen ^ 9 : Nat) : Rat) := by
      unfold zHiDen; simp [rpow]; grind
    have hnz : ((zHiDen ^ 9 : Nat) : Rat) ≠ 0 := by unfold zHiDen; grind
    rw [harg, hpow]; grind
  rw [hZ, hT]
  have hcast : (((IPoly.scaledInt01 iC3 2520 * (160 * 9127 * iZ1_zhi_num - 17 * 117643 * iT1_zhi_num) : Int) : Rat)) =
      ((IPoly.scaledInt01 iC3 2520 : Int) : Rat) * (160 * 9127 * (iZ1_zhi_num : Rat) - 17 * 117643 * (iT1_zhi_num : Rat)) := by
    grind
  rw [hcast]
  have hden : ((10080 * D3 * 17 * 117643 * 3360 * D1 * zHiDen ^ 9 : Nat) : Rat) =
      10080 * (D3 : Rat) * 17 * 117643 * 3360 * (D1 : Rat) * ((zHiDen ^ 9 : Nat) : Rat) := by
    grind
  rw [hden]
  have hnz : ((zHiDen ^ 9 : Nat) : Rat) ≠ 0 := by unfold zHiDen; grind
  unfold beta_prime_cert GAMMA_0 GAMMA_LO BETA_Q D1 D3; grind

-- Pure-`Int` unnormalized rational arithmetic for final `< 19997111 / 100000000 < 1/5` check!
private def qAdd (a b : Int × Nat) : Int × Nat := (a.1 * (b.2 : Int) + b.1 * (a.2 : Int), a.2 * b.2)

private theorem qAdd_eq (a b : Int × Nat) (ha : (a.2 : Rat) ≠ 0) (hb : (b.2 : Rat) ≠ 0) :
    ((qAdd a b).1 : Rat) / ((qAdd a b).2 : Rat) = (a.1 : Rat) / (a.2 : Rat) + (b.1 : Rat) / (b.2 : Rat) := by
  unfold qAdd
  have h1 : (((a.1 * (b.2 : Int) + b.1 * (a.2 : Int) : Int) : Rat)) =
      (a.1 : Rat) * ((b.2 : Int) : Rat) + (b.1 : Rat) * ((a.2 : Int) : Rat) := by grind
  have h2 : (((a.2 * b.2 : Nat) : Rat)) = (a.2 : Rat) * (b.2 : Rat) := by grind
  rw [h1, h2, IPoly.intCast_natCast, IPoly.intCast_natCast]
  grind

private def I_ub_pair : Int × Nat :=
  qAdd (qAdd (qAdd (I11_num, I11_den) (I21_main_num, I21_main_den))
             (I21_sliver_num, I21_sliver_den))
       (I31_num, I31_den)

private theorem Y_num_pos : (0 : Int) < Y_num := by decide
private theorem I_ub_num_pos : (0 : Int) < I_ub_pair.1 := by decide
private theorem I_ub_den_pos : (0 : Nat) < I_ub_pair.2 := by decide

/-- Pure-`Int` cross-multiplied proof of `(Y + I_ub) / (1 + Y) < 19997111 / 100000000`! -/
private theorem c_poly_int_lt_ub :
    100000000 * (Y_num * (I_ub_pair.2 : Int) + I_ub_pair.1 * (Y_den : Int)) <
    19997111 * ((Y_den : Int) + Y_num) * (I_ub_pair.2 : Int) := by decide

theorem I_ub_cert_eq_pair : I_ub_cert = (I_ub_pair.1 : Rat) / (I_ub_pair.2 : Rat) := by
  unfold I_ub_cert I_ub_pair
  rw [I11_cert_eq, I21_main_cert_eq, I21_sliver_cert_eq, I31_cert_eq]
  have h1 : (I11_den : Rat) ≠ 0 := by unfold I11_den D1; grind
  have h2 : (I21_main_den : Rat) ≠ 0 := by unfold I21_main_den D1 D2; grind
  have h3 : (I21_sliver_den : Rat) ≠ 0 := by unfold I21_sliver_den D1; grind
  have h4 : (I31_den : Rat) ≠ 0 := by unfold I31_den D1 D3 zHiDen; grind
  have h12 : ((qAdd (I11_num, I11_den) (I21_main_num, I21_main_den)).2 : Rat) ≠ 0 := by
    have : ((I11_den * I21_main_den : Nat) : Rat) = (I11_den : Rat) * (I21_main_den : Rat) := by grind
    simp only [qAdd]; rw [this]; grind
  have h123 : ((qAdd (qAdd (I11_num, I11_den) (I21_main_num, I21_main_den))
      (I21_sliver_num, I21_sliver_den)).2 : Rat) ≠ 0 := by
    have : (((I11_den * I21_main_den) * I21_sliver_den : Nat) : Rat) =
        ((I11_den * I21_main_den : Nat) : Rat) * (I21_sliver_den : Rat) := by grind
    have h12' : ((I11_den * I21_main_den : Nat) : Rat) = (I11_den : Rat) * (I21_main_den : Rat) := by grind
    simp only [qAdd]; rw [this, h12']; grind
  rw [qAdd_eq _ _ h123 h4, qAdd_eq _ _ h12 h3, qAdd_eq _ _ h1 h2]

theorem Y_cert_pos : 0 < Y_cert := by
  rw [Y_cert_eq]
  exact rat_div_pos (IPoly.rat_intCast_pos Y_num_pos) (by unfold Y_den D1; grind)

theorem I_ub_cert_pos : 0 < I_ub_cert := by
  rw [I_ub_cert_eq_pair]
  exact rat_div_pos (IPoly.rat_intCast_pos I_ub_num_pos) (Poly.rat_natCast_pos I_ub_den_pos)

theorem c_poly_cert_lt_ub : c_poly_cert < C_POLY_STRICT_UB := by
  unfold c_poly_cert C_POLY_STRICT_UB
  rw [Y_cert_eq, I_ub_cert_eq_pair]
  have hYd : (0 : Rat) < (Y_den : Rat) := by unfold Y_den D1; grind
  have hId : (0 : Rat) < (I_ub_pair.2 : Rat) := Poly.rat_natCast_pos I_ub_den_pos
  have hYn : (0 : Rat) < (Y_num : Rat) := IPoly.rat_intCast_pos Y_num_pos
  have h1Y : 0 < 1 + (Y_num : Rat) / (Y_den : Rat) := by
    have := rat_div_pos hYn hYd; grind
  have hrat : (100000000 : Rat) * ((Y_num : Rat) * (I_ub_pair.2 : Rat) + (I_ub_pair.1 : Rat) * (Y_den : Rat)) <
      19997111 * ((Y_den : Rat) + (Y_num : Rat)) * (I_ub_pair.2 : Rat) := by
    have hpos := IPoly.rat_intCast_pos (show (0 : Int) <
      19997111 * ((Y_den : Int) + Y_num) * (I_ub_pair.2 : Int) -
      100000000 * (Y_num * (I_ub_pair.2 : Int) + I_ub_pair.1 * (Y_den : Int)) by
        have := c_poly_int_lt_ub; omega)
    have hcast : ((19997111 * ((Y_den : Int) + Y_num) * (I_ub_pair.2 : Int) -
      100000000 * (Y_num * (I_ub_pair.2 : Int) + I_ub_pair.1 * (Y_den : Int)) : Int) : Rat) =
      19997111 * (((Y_den : Int) : Rat) + (Y_num : Rat)) * ((I_ub_pair.2 : Int) : Rat) -
      100000000 * ((Y_num : Rat) * ((I_ub_pair.2 : Int) : Rat) + (I_ub_pair.1 : Rat) * ((Y_den : Int) : Rat)) := by
      grind
    rw [hcast, IPoly.intCast_natCast, IPoly.intCast_natCast] at hpos
    grind
  have hden_pos : 0 < (100000000 : Rat) * ((Y_den : Rat) + (Y_num : Rat)) * (I_ub_pair.2 : Rat) :=
    Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) hId
  have hq := rat_div_pos (show 0 < 19997111 * ((Y_den : Rat) + (Y_num : Rat)) * (I_ub_pair.2 : Rat) -
      100000000 * ((Y_num : Rat) * (I_ub_pair.2 : Rat) + (I_ub_pair.1 : Rat) * (Y_den : Rat)) by grind) hden_pos
  have hid : (19997111 : Rat) / 100000000 -
      ((Y_num : Rat) / (Y_den : Rat) + (I_ub_pair.1 : Rat) / (I_ub_pair.2 : Rat)) / (1 + (Y_num : Rat) / (Y_den : Rat)) =
      (19997111 * ((Y_den : Rat) + (Y_num : Rat)) * (I_ub_pair.2 : Rat) -
        100000000 * ((Y_num : Rat) * (I_ub_pair.2 : Rat) + (I_ub_pair.1 : Rat) * (Y_den : Rat))) /
      ((100000000 : Rat) * ((Y_den : Rat) + (Y_num : Rat)) * (I_ub_pair.2 : Rat)) := by
    have h1 : (Y_den : Rat) ≠ 0 := by grind
    have h2 : (I_ub_pair.2 : Rat) ≠ 0 := by grind
    have h3 : (Y_den : Rat) + (Y_num : Rat) ≠ 0 := by grind
    grind
  grind

theorem c_poly_cert_lt_fifth : c_poly_cert < 1 / 5 := by
  have h := c_poly_cert_lt_ub
  unfold C_POLY_STRICT_UB at h; grind

/-! ### Section 4: Global 3-Piece 2D Kernel & Exact 9-Region `Poly2` Majorants -/

/-- Global-coordinate survival polynomial `P_p(t)` on piece `p ∈ {0, 1, 2}`. -/
def pieceP : Fin 3 → Poly
  | ⟨0, _⟩ => P1_global
  | ⟨1, _⟩ => P2_global
  | ⟨2, _⟩ => P3_global

/-- Global-coordinate density polynomial `w_p(t) = -P_p'(t)` on piece `p ∈ {0, 1, 2}`. -/
def pieceW : Fin 3 → Poly
  | ⟨0, _⟩ => w1_global
  | ⟨1, _⟩ => w2_global
  | ⟨2, _⟩ => w3_global

/-- Lower and upper endpoints of piece `p ∈ {0, 1, 2}`. -/
def pieceLo : Fin 3 → Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => L1
  | ⟨2, _⟩ => T1_KNOT

def pieceHi : Fin 3 → Rat
  | ⟨0, _⟩ => L1
  | ⟨1, _⟩ => T1_KNOT
  | ⟨2, _⟩ => 1

/-- Exact bilinear regret kernel on piece pair `(p, q)`:
`K_P(s, t) = 2 w_p(s) (1 - s) P_q(t) - 2 P_p(s) w_q(t) t`. -/
def K_poly2 (p q : Fin 3) : Poly2 :=
  [ (Poly.scale 2 (Poly.mul (pieceW p) [1, -1]), pieceP q),
    (Poly.scale (-2) (pieceP p), Poly.mul (pieceW q) [0, 1]) ]

theorem eval2_K_poly2 (p q : Fin 3) (s t : Rat) :
    Poly2.eval2 (K_poly2 p q) s t =
      2 * (eval (pieceW p) s * (1 - s) * eval (pieceP q) t -
           eval (pieceP p) s * (eval (pieceW q) t * t)) := by
  unfold K_poly2
  simp only [Poly2.eval2, Poly.eval_scale, Poly.eval_mul]
  have h1 : eval [1, -1] s = 1 - s := by simp [eval]; grind
  have h2 : eval [0, 1] t = t := by simp [eval]; grind
  rw [h1, h2]; grind

-- Global-coordinate liftings of all 10 Bernstein bounds
theorem P1_global_pos {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : 0 < eval P1_global t := by
  rw [eval_P1_global]; exact C1_pos (by unfold L1 at *; grind) (by unfold L1 at *; grind)

theorem P2_global_pos {t : Rat} (h0 : L1 ≤ t) (h1 : t ≤ T1_KNOT) : 0 < eval P2_global t := by
  rw [eval_P2_global]; exact C2_pos (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind)

theorem P3_global_pos {t : Rat} (h0 : T1_KNOT ≤ t) (h1 : t ≤ 1) : 0 < eval P3_global t := by
  rw [eval_P3_global]; exact C3_pos (by unfold T1_KNOT L3 at *; grind) (by unfold T1_KNOT L3 at *; grind)

theorem pieceP_pos (p : Fin 3) {t : Rat} (h0 : pieceLo p ≤ t) (h1 : t ≤ pieceHi p) :
    0 < eval (pieceP p) t := by
  rcases p with ⟨i, hi⟩
  match i with
  | 0 => exact P1_global_pos h0 h1
  | 1 => exact P2_global_pos h0 h1
  | 2 => exact P3_global_pos h0 h1

theorem P1_global_anti {t1 t2 : Rat} (h0 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ L1) :
    eval P1_global t2 ≤ eval P1_global t1 := by
  rw [eval_P1_global, eval_P1_global]
  exact C1_anti (by unfold L1 at *; grind) (by unfold L1 at *; grind) (by unfold L1 at *; grind)

theorem P2_global_anti {t1 t2 : Rat} (h0 : L1 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T1_KNOT) :
    eval P2_global t2 ≤ eval P2_global t1 := by
  rw [eval_P2_global, eval_P2_global]
  exact C2_anti (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind)

theorem P1_global_le_one {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : eval P1_global t ≤ 1 := by
  have h := P1_global_anti (t1 := 0) (t2 := t) (by grind) h0 h1
  rw [eval_P1_global (t := 0)] at h
  have hz : (0 : Rat) / L1 = 0 := by unfold L1; grind
  rw [hz, P1_at_0] at h; exact h

theorem P2_global_le_half {t : Rat} (h0 : L1 ≤ t) (h1 : t ≤ T1_KNOT) :
    eval P2_global t ≤ eval C1 1 := by
  have h := P2_global_anti (t1 := L1) (t2 := t) (by grind) h0 h1
  rw [eval_P2_global (t := L1)] at h
  have hz : (L1 - L1) / L2 = 0 := by unfold L1 L2; grind
  rw [hz, P_join_half] at h; exact h

theorem w1_global_pos {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : 0 < eval w1_global t := by
  rw [eval_w1_global]; exact w1_z_pos (by unfold L1 at *; grind) (by unfold L1 at *; grind)

theorem w1_global_upper {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ L1) :
    eval w1_global s * (1 - s) ≤ GAMMA_0 * eval P1_global s := by
  rw [eval_w1_global, eval_P1_global]
  have hz := q1_z_nonneg (z := s / L1) (by unfold L1 at *; grind) (by unfold L1 at *; grind)
  have hs : 1 - (s / L1) / 2 = 1 - s := by unfold L1; grind
  rw [hs] at hz; exact hz

theorem w1_global_lower {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) :
    GAMMA_LO * eval P1_global t ≤ eval w1_global t * (1 - t) := by
  rw [eval_w1_global, eval_P1_global]
  have hz := q1_lo_nonneg (z := t / L1) (by unfold L1 at *; grind) (by unfold L1 at *; grind)
  have ht : 1 - (t / L1) / 2 = 1 - t := by unfold L1; grind
  rw [ht] at hz; exact hz

theorem w2_global_lo {t : Rat} (h0 : L1 ≤ t) (h1 : t ≤ T1_KNOT) :
    GAMMA_0 * eval P2_global t ≤ eval w2_global t * t := by
  rw [eval_w2_global, eval_P2_global]
  have hz := q2_lo_nonneg (z := (t - L1) / L2) (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind)
  have ht : L1 + L2 * ((t - L1) / L2) = t := by unfold L1 L2; grind
  rw [ht] at hz; exact hz

theorem w2_global_hi {s : Rat} (h0 : L1 ≤ s) (h1 : s ≤ T1_KNOT) :
    eval w2_global s * (1 - s) ≤ GAMMA_0 * eval P2_global s := by
  rw [eval_w2_global, eval_P2_global]
  have hz := q2_hi_nonneg (z := (s - L1) / L2) (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind)
  have hs : L1 - L2 * ((s - L1) / L2) = 1 - s := by unfold L1 L2; grind
  rw [hs] at hz; exact hz

theorem w2_global_sliver {s : Rat} (h0 : L1 ≤ s) (h1 : s ≤ T1_KNOT) :
    eval w2_global s * s ≤ GAMMA_HI * eval P2_global s := by
  rw [eval_w2_global, eval_P2_global]
  have hz := q2_sliver_nonneg (z := (s - L1) / L2) (by unfold L1 L2 T1_KNOT at *; grind) (by unfold L1 L2 T1_KNOT at *; grind)
  have hs : L1 + L2 * ((s - L1) / L2) = s := by unfold L1 L2; grind
  rw [hs] at hz; exact hz

theorem w3_global_lo {t : Rat} (h0 : T1_KNOT ≤ t) (h1 : t ≤ 1) :
    GAMMA_0 * eval P3_global t ≤ eval w3_global t * t := by
  rw [eval_w3_global, eval_P3_global]
  have hz := q3_lo_nonneg (z := (t - T1_KNOT) / L3) (by unfold T1_KNOT L3 at *; grind) (by unfold T1_KNOT L3 at *; grind)
  have ht : T1_KNOT + L3 * ((t - T1_KNOT) / L3) = t := by unfold T1_KNOT L3; grind
  rw [ht] at hz; exact hz

theorem w3_global_beta {s : Rat} (h0 : T1_KNOT ≤ s) (h1 : s ≤ 1) :
    eval w3_global s * (1 - s) ≤ BETA_Q * eval P3_global s := by
  rw [eval_w3_global, eval_P3_global]
  have hz := q3_beta_nonneg (z := (s - T1_KNOT) / L3) (by unfold T1_KNOT L3 at *; grind) (by unfold T1_KNOT L3 at *; grind)
  have hs : L3 * (1 - (s - T1_KNOT) / L3) = 1 - s := by unfold T1_KNOT L3; grind
  rw [hs] at hz; exact hz

/-- Global hazard upper bound on all of `[0, 1]`: `w_p(s) (1 - s) ≤ γ_0 P_p(s)`. -/
theorem pieceW_one_sub_le (p : Fin 3) {s : Rat} (h0 : pieceLo p ≤ s) (h1 : s ≤ pieceHi p) :
    eval (pieceW p) s * (1 - s) ≤ GAMMA_0 * eval (pieceP p) s := by
  rcases p with ⟨i, hi⟩
  match i with
  | 0 => exact w1_global_upper h0 h1
  | 1 => exact w2_global_hi h0 h1
  | 2 =>
    have hb := w3_global_beta h0 h1
    have hp := P3_global_pos h0 h1
    have hbg : BETA_Q ≤ GAMMA_0 := by unfold BETA_Q GAMMA_0; grind
    have hmul : BETA_Q * eval P3_global s ≤ GAMMA_0 * eval P3_global s := by
      have : 0 ≤ (GAMMA_0 - BETA_Q) * eval P3_global s := Rat.mul_nonneg (by grind) (by grind)
      grind
    exact Rat.le_trans hb hmul

/-- **All 6 Right-Half Regions `(p, q)` (`q ∈ {1, 2}`) Have `K_P ≤ 0` Pointwise!** -/
theorem K_poly2_nonpos_right (p q : Fin 3) (hq : q.1 ≠ 0) {s t : Rat}
    (hs0 : pieceLo p ≤ s) (hs1 : s ≤ pieceHi p)
    (ht0 : pieceLo q ≤ t) (ht1 : t ≤ pieceHi q) :
    Poly2.eval2 (K_poly2 p q) s t ≤ 0 := by
  rw [eval2_K_poly2]
  have hu := pieceW_one_sub_le p hs0 hs1
  have hp : 0 < eval (pieceP p) s := pieceP_pos p hs0 hs1
  have hqP : 0 < eval (pieceP q) t := pieceP_pos q ht0 ht1
  have hlo : GAMMA_0 * eval (pieceP q) t ≤ eval (pieceW q) t * t := by
    rcases q with ⟨j, hj⟩
    match j with
    | 0 => exact absurd rfl hq
    | 1 => exact w2_global_lo ht0 ht1
    | 2 => exact w3_global_lo ht0 ht1
  have h1 : eval (pieceW p) s * (1 - s) * eval (pieceP q) t ≤
      GAMMA_0 * eval (pieceP p) s * eval (pieceP q) t := by
    have : 0 ≤ (GAMMA_0 * eval (pieceP p) s - eval (pieceW p) s * (1 - s)) * eval (pieceP q) t :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have h2 : eval (pieceP p) s * (GAMMA_0 * eval (pieceP q) t) ≤
      eval (pieceP p) s * (eval (pieceW q) t * t) := by
    have : 0 ≤ eval (pieceP p) s * (eval (pieceW q) t * t - GAMMA_0 * eval (pieceP q) t) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  grind

private theorem nonneg_of_mul_pos {x d : Rat} (hd : 0 < d) (h : 0 ≤ x * d) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hneg : 0 < (-x) * d := Rat.mul_pos (by grind) hd
    grind

private theorem le_of_mul_pos {a b d : Rat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  have := nonneg_of_mul_pos hd (show 0 ≤ (b - a) * d by grind)
  grind

private theorem eval_deriv_antiderivAux (k : Nat) (p : Poly) (x : Rat) :
    ((k + 1 : Nat) : Rat) * eval (antiderivAux k p) x +
      x * eval (deriv (antiderivAux k p)) x = eval p x := by
  induction p generalizing k with
  | nil => simp [antiderivAux, eval]; grind
  | cons c cs ih =>
    simp only [antiderivAux, eval_cons, deriv_cons, eval_add]
    have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
    have hnz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    have hih := ih (k + 1)
    have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by grind
    rw [hcast] at hih; grind

private theorem eval_deriv_antideriv (p : Poly) (x : Rat) :
    eval (deriv (antideriv p)) x = eval p x := by
  unfold antideriv
  rw [deriv_cons, eval_add, eval_cons]
  have h := eval_deriv_antiderivAux 0 p x
  have h1 : ((0 + 1 : Nat) : Rat) = 1 := by grind
  rw [h1] at h; grind

private theorem int_change_of_var_gen (p : Poly) (c0 c1 a b : Rat) :
    c1 * int (composeLinear p c0 c1) a b = int p (c0 + c1 * a) (c0 + c1 * b) := by
  have h : int (Poly.scale c1 (composeLinear p c0 c1)) a b =
      int (deriv (composeLinear (antideriv p) c0 c1)) a b := by
    apply int_congr; intro x
    rw [eval_scale, eval_composeLinear, eval_deriv_composeLinear, eval_deriv_antideriv]
  rw [int_scale] at h
  rw [h, int_deriv, eval_composeLinear, eval_composeLinear]
  rfl

-- Helper: exact global-to-local antiderivative identities for `Z1_z` and `T1_z`
theorem int_P1_global_0 (u : Rat) : int P1_global 0 u = eval Z1_z (u / L1) := by
  unfold P1_global Z1_z
  have hcv := int_change_of_var_gen C1 0 (1 / L1) 0 u
  have hl1 : 0 + 1 / L1 * 0 = 0 := by grind
  have hl2 : 0 + 1 / L1 * u = u / L1 := by unfold L1; grind
  rw [hl1, hl2] at hcv
  rw [eval_scale]
  have h0 : eval (antideriv C1) 0 = 0 := by simp [antideriv]; grind
  unfold int at hcv ⊢
  rw [h0] at hcv
  have hL1 : L1 = 1 / 2 := rfl
  rw [hL1] at hcv ⊢; grind

theorem int_tw1_global_0 (u : Rat) :
    int (Poly.mul w1_global [0, 1]) 0 u = eval T1_z (u / L1) := by
  have hcongr : int (Poly.mul w1_global [0, 1]) 0 u =
      int (Poly.scale L1 (composeLinear (0 :: w1_z) 0 (1 / L1))) 0 u := by
    apply int_congr; intro x
    rw [eval_mul, eval_w1_global, eval_scale, eval_composeLinear]
    have h1 : eval [0, 1] x = x := by simp [eval]; grind
    have h2 : 0 + 1 / L1 * x = x / L1 := by unfold L1; grind
    rw [h1, h2, eval_cons]; unfold L1; grind
  rw [hcongr, int_scale]
  have hcv := int_change_of_var_gen (0 :: w1_z) 0 (1 / L1) 0 u
  have hl1 : 0 + 1 / L1 * 0 = 0 := by grind
  have hl2 : 0 + 1 / L1 * u = u / L1 := by unfold L1; grind
  rw [hl1, hl2] at hcv
  unfold T1_z
  rw [eval_scale]
  have h0 : eval (antideriv (0 :: w1_z)) 0 = 0 := by simp [antideriv]; grind
  unfold int at hcv ⊢
  rw [h0] at hcv
  have hL1 : L1 = 1 / 2 := rfl
  rw [hL1] at hcv ⊢; grind

/-- Monotonicity of `s ↦ s * w_1(s)` on `[0, 1/2]` from Check 4 (`xw1p_z_nonneg`). -/
theorem sw1_global_mono {t s : Rat} (h0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ L1) :
    t * eval w1_global t ≤ s * eval w1_global s := by
  have hmono : eval (Poly.mul [0, 1] w1_z) (t / L1) ≤ eval (Poly.mul [0, 1] w1_z) (s / L1) := by
    have hanti := anti_of_deriv_nonpos (Poly.neg (Poly.mul [0, 1] w1_z)) 0 1 (fun z hz0 hz1 => by
      have hx := xw1p_z_nonneg hz0 hz1
      unfold Poly.neg
      rw [eval_deriv_scale, eval_deriv_mul]
      have hd01 : eval (deriv [0, 1]) z = 1 := by
        simp [deriv, add, eval]; grind
      have he01 : eval [0, 1] z = z := by simp [eval]; grind
      rw [hd01, he01]; grind)
      (x := t / L1) (y := s / L1)
      (by unfold L1 at *; grind) (by unfold L1 at *; grind) (by unfold L1 at *; grind)
    rw [eval_neg, eval_neg] at hanti; grind
  rw [eval_mul, eval_mul] at hmono
  have ht : eval [0, 1] (t / L1) = t / L1 := by simp [eval]; grind
  have hs' : eval [0, 1] (s / L1) = s / L1 := by simp [eval]; grind
  rw [ht, hs'] at hmono
  rw [eval_w1_global, eval_w1_global]
  unfold L1 at hmono ⊢; grind

/-! #### Region `(1, 1)` Majorant `M11_poly2` -/

/-- Exact nonnegative 2D majorant on `0 ≤ t ≤ s ≤ 1/2`:
`M11(s, t) = 2 (s w_1(s) P_1(t) - P_1(s) t w_1(t))`. -/
def M11_poly2 : Poly2 :=
  [ (Poly.scale 2 (Poly.mul w1_global [0, 1]), P1_global),
    (Poly.scale (-2) P1_global, Poly.mul w1_global [0, 1]) ]

theorem eval2_M11_poly2 (s t : Rat) :
    Poly2.eval2 M11_poly2 s t =
      2 * (s * eval w1_global s * eval P1_global t -
           eval P1_global s * (t * eval w1_global t)) := by
  unfold M11_poly2
  simp only [Poly2.eval2, Poly.eval_scale, Poly.eval_mul]
  have h1 : eval [0, 1] s = s := by simp [eval]; grind
  have h2 : eval [0, 1] t = t := by simp [eval]; grind
  rw [h1, h2]; grind

theorem M11_nonneg {s t : Rat} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs1 : s ≤ L1) :
    0 ≤ Poly2.eval2 M11_poly2 s t := by
  rw [eval2_M11_poly2]
  have hsw := sw1_global_mono ht0 hts hs1
  have hP := P1_global_anti ht0 hts hs1
  have hPs := P1_global_pos (by grind) hs1
  have htw : 0 ≤ t * eval w1_global t := Rat.mul_nonneg ht0 (by have := w1_global_pos ht0 (by grind); grind)
  have h1 : t * eval w1_global t * eval P1_global s ≤ s * eval w1_global s * eval P1_global s := by
    have := Rat.mul_nonneg (show 0 ≤ s * eval w1_global s - t * eval w1_global t by grind) (by grind : 0 ≤ eval P1_global s)
    grind
  have h2 : s * eval w1_global s * eval P1_global s ≤ s * eval w1_global s * eval P1_global t := by
    have hsw0 : 0 ≤ s * eval w1_global s := by grind
    have := Rat.mul_nonneg hsw0 (show 0 ≤ eval P1_global t - eval P1_global s by grind)
    grind
  grind

theorem intBelowDiag_M11_eq : Poly2.intBelowDiag M11_poly2 0 L1 0 L1 = I11_cert := by
  unfold Poly2.intBelowDiag Poly2.clamp
  have he1 : min L1 (max 0 0) = 0 := by unfold L1; grind
  have he2 : min L1 (max 0 L1) = L1 := by unfold L1; grind
  rw [he1, he2, Poly2.intRect_self_x]
  have htrap : Poly2.intTrap M11_poly2 0 L1 0 0 0 1 = I11_cert := by
    unfold Poly2.intTrap I11_cert
    have hcv := int_change_of_var_gen (Poly.sub (Poly.mul sw1_z Z1_z) (Poly.mul C1 T1_z)) 0 (1 / L1) 0 L1
    have h0 : 0 + 1 / L1 * 0 = 0 := by grind
    have h1 : 0 + 1 / L1 * L1 = 1 := by unfold L1; grind
    rw [h0, h1] at hcv
    have hcongr : int (Poly2.innerPoly M11_poly2 0 0 0 1) 0 L1 =
        int (Poly.scale (1 / L1) (composeLinear (Poly.sub (Poly.mul sw1_z Z1_z) (Poly.mul C1 T1_z)) 0 (1 / L1))) 0 L1 := by
      apply int_congr; intro s
      rw [Poly2.eval_innerPoly, eval_scale, eval_composeLinear, eval_sub, eval_mul, eval_mul]
      have harg : 0 + 1 / L1 * s = s / L1 := by unfold L1; grind
      rw [harg]
      have hslice : int (Poly2.sliceS M11_poly2 s) (0 + 0 * s) (0 + 1 * s) =
          2 * (s * eval w1_global s * int P1_global 0 s -
               eval P1_global s * int (Poly.mul w1_global [0, 1]) 0 s) := by
        have hs0 : 0 + 0 * s = 0 := by grind
        have hs1 : 0 + 1 * s = s := by grind
        rw [hs0, hs1]
        have hsp : int (Poly2.sliceS M11_poly2 s) 0 s =
            int (Poly.add (Poly.scale (2 * (s * eval w1_global s)) P1_global)
                          (Poly.scale (-2 * eval P1_global s) (Poly.mul w1_global [0, 1]))) 0 s := by
          apply int_congr; intro t
          rw [Poly2.eval_sliceS, eval2_M11_poly2, eval_add, eval_scale, eval_scale, eval_mul]
          have ht : eval [0, 1] t = t := by simp [eval]; grind
          rw [ht]; grind
        rw [hsp, int_add, int_scale, int_scale]; grind
      rw [hslice, int_P1_global_0, int_tw1_global_0]
      unfold sw1_z
      rw [eval_cons, eval_scale, eval_w1_global, eval_P1_global]
      unfold L1; grind
    rw [hcongr, int_scale]
    unfold L1 at hcv ⊢; grind
  rw [htrap]; grind

/-! #### Region `(2, 1)` Majorants (`K_poly2 1 0` on `t ≤ 1 - s`, `C_sliv` on sliver) -/

/-- Exact sliver constant `2 P_1(1/2) (γ_hi - γ_lo) > 0`. -/
def C_sliv : Rat := 2 * eval C1 1 * (GAMMA_HI - GAMMA_LO)

theorem C_sliv_pos : 0 < C_sliv := by
  unfold C_sliv
  have hp := C1_pos (z := 1) (by grind) (by grind)
  have hg : 0 < GAMMA_HI - GAMMA_LO := by unfold GAMMA_HI GAMMA_LO; grind
  exact Rat.mul_pos (Rat.mul_pos (by grind) hp) hg

theorem delta0_bounds : 0 < delta0_cert ∧ delta0_cert < L2 := by
  unfold delta0_cert GAMMA_HI GAMMA_LO L2; grind

/-- On the main triangle `t ≤ 1 - s` of Region `(2, 1)`, `K_P(s, t) ≥ 0` identically! -/
theorem K21_nonneg_main {s t : Rat}
    (hs0 : L1 ≤ s) (hs1 : s ≤ T1_KNOT)
    (ht0 : 0 ≤ t) (ht1 : t ≤ L1) (hts : t ≤ 1 - s) :
    0 ≤ Poly2.eval2 (K_poly2 1 0) s t := by
  rw [eval2_K_poly2]
  change 0 ≤ 2 * (eval w2_global s * (1 - s) * eval P1_global t -
                   eval P2_global s * (eval w1_global t * t))
  have h2lo := w2_global_lo hs0 hs1
  have h1hi := w1_global_upper ht0 ht1
  have hP1 := P1_global_pos ht0 ht1
  have hP2 := P2_global_pos hs0 hs1
  have hspos : 0 < s := by unfold L1 at *; grind
  have h1s : 0 < 1 - s := by unfold T1_KNOT at *; grind
  have h1t : 0 < 1 - t := by unfold L1 at *; grind
  -- Multiply by `s * (1 - t) > 0`:
  have hden : 0 < s * (1 - t) := Rat.mul_pos hspos h1t
  have hnum : 0 ≤ (eval w2_global s * (1 - s) * eval P1_global t -
      eval P2_global s * (eval w1_global t * t)) * (s * (1 - t)) := by
    have ha : GAMMA_0 * eval P2_global s * ((1 - s) * (1 - t) * eval P1_global t) ≤
        eval w2_global s * s * ((1 - s) * (1 - t) * eval P1_global t) := by
      have hf : 0 ≤ (1 - s) * (1 - t) * eval P1_global t :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
      have := Rat.mul_nonneg (show 0 ≤ eval w2_global s * s - GAMMA_0 * eval P2_global s by grind) hf
      grind
    have hb : eval w1_global t * (1 - t) * (s * t * eval P2_global s) ≤
        GAMMA_0 * eval P1_global t * (s * t * eval P2_global s) := by
      have hf : 0 ≤ s * t * eval P2_global s :=
        Rat.mul_nonneg (Rat.mul_nonneg (by grind) ht0) (by grind)
      have := Rat.mul_nonneg (show 0 ≤ GAMMA_0 * eval P1_global t - eval w1_global t * (1 - t) by grind) hf
      grind
    have hc : s * t ≤ (1 - s) * (1 - t) := by
      have : (1 - s) * (1 - t) - s * t = 1 - s - t := by grind
      grind
    have hgap : 0 ≤ GAMMA_0 * eval P2_global s * eval P1_global t * ((1 - s) * (1 - t) - s * t) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by unfold GAMMA_0; grind) (by grind)) (by grind)) (by grind)
    grind
  have hdiv := nonneg_of_mul_pos hden hnum
  grind

/-- On the sliver `1 - s ≤ t ≤ 1/2` of Region `(2, 1)`, `K_P(s, t) ≤ C_sliv`. -/
theorem K21_le_sliv {s t : Rat}
    (hs0 : L1 ≤ s) (hs1 : s ≤ T1_KNOT)
    (ht0 : 0 ≤ t) (ht1 : t ≤ L1) (hts : 1 - s ≤ t) :
    Poly2.eval2 (K_poly2 1 0) s t ≤ C_sliv := by
  rw [eval2_K_poly2]
  change 2 * (eval w2_global s * (1 - s) * eval P1_global t -
              eval P2_global s * (eval w1_global t * t)) ≤ C_sliv
  have h2hi := w2_global_sliver hs0 hs1
  have h1lo := w1_global_lower ht0 ht1
  have hP1 := P1_global_pos ht0 ht1
  have hP2 := P2_global_pos hs0 hs1
  have hspos : 0 < s := by unfold L1 at *; grind
  have h1s : 0 < 1 - s := by unfold T1_KNOT at *; grind
  have h1t : 0 < 1 - t := by unfold L1 at *; grind
  have hden : 0 < s * (1 - t) := Rat.mul_pos hspos h1t
  -- Bound `w2(s)(1-s) P1(t) - P2(s) w1(t) t ≤ (GAMMA_HI - GAMMA_LO) * ((1-s)/s) * P2(s) * P1(t)`
  have h1 : eval w2_global s * (1 - s) * eval P1_global t * (s * (1 - t)) ≤
      GAMMA_HI * eval P2_global s * eval P1_global t * ((1 - s) * (1 - t)) := by
    have hf : 0 ≤ (1 - s) * (1 - t) * eval P1_global t :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have := Rat.mul_nonneg (show 0 ≤ GAMMA_HI * eval P2_global s - eval w2_global s * s by grind) hf
    grind
  have h2 : GAMMA_LO * eval P1_global t * eval P2_global s * (s * t) ≤
      eval P2_global s * (eval w1_global t * t) * (s * (1 - t)) := by
    have hf : 0 ≤ s * t * eval P2_global s :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) ht0) (by grind)
    have := Rat.mul_nonneg (show 0 ≤ eval w1_global t * (1 - t) - GAMMA_LO * eval P1_global t by grind) hf
    grind
  -- Since `1 - s ≤ t`, `(1 - s)(1 - t) ≤ s * t`!
  have hst : (1 - s) * (1 - t) ≤ s * t := by
    have : s * t - (1 - s) * (1 - t) = s + t - 1 := by grind
    grind
  have h3 : GAMMA_LO * eval P1_global t * eval P2_global s * ((1 - s) * (1 - t)) ≤
      GAMMA_LO * eval P1_global t * eval P2_global s * (s * t) := by
    have hf : 0 ≤ GAMMA_LO * eval P1_global t * eval P2_global s :=
      Rat.mul_nonneg (Rat.mul_nonneg (by unfold GAMMA_LO; grind) (by grind)) (by grind)
    have := Rat.mul_nonneg hf (show 0 ≤ s * t - (1 - s) * (1 - t) by grind)
    grind
  -- Also `(1 - s) * (1 - t) ≤ s * (1 - t)` since `1/2 ≤ s` implies `1 - s ≤ s`!
  have h1ss : 1 - s ≤ s := by unfold L1 at *; grind
  have hP2_le : eval P2_global s ≤ eval C1 1 := P2_global_le_half hs0 hs1
  have hP1_le : eval P1_global t ≤ 1 := P1_global_le_one ht0 ht1
  have hprod_le : eval P2_global s * eval P1_global t ≤ eval C1 1 := by
    have ha : eval P2_global s * eval P1_global t ≤ eval P2_global s * 1 := by
      have := Rat.mul_nonneg (by grind : 0 ≤ eval P2_global s) (by grind : 0 ≤ 1 - eval P1_global t)
      grind
    grind
  have h4 : (GAMMA_HI - GAMMA_LO) * (eval P2_global s * eval P1_global t) * ((1 - s) * (1 - t)) ≤
      (GAMMA_HI - GAMMA_LO) * eval C1 1 * (s * (1 - t)) := by
    have hga : 0 ≤ GAMMA_HI - GAMMA_LO := by unfold GAMMA_HI GAMMA_LO; grind
    have ha : (GAMMA_HI - GAMMA_LO) * (eval P2_global s * eval P1_global t) * ((1 - s) * (1 - t)) ≤
        (GAMMA_HI - GAMMA_LO) * eval C1 1 * ((1 - s) * (1 - t)) := by
      have hf : 0 ≤ (GAMMA_HI - GAMMA_LO) * ((1 - s) * (1 - t)) :=
        Rat.mul_nonneg hga (Rat.mul_nonneg (by grind) (by grind))
      have := Rat.mul_nonneg hf (show 0 ≤ eval C1 1 - eval P2_global s * eval P1_global t by grind)
      grind
    have hb : (GAMMA_HI - GAMMA_LO) * eval C1 1 * ((1 - s) * (1 - t)) ≤
        (GAMMA_HI - GAMMA_LO) * eval C1 1 * (s * (1 - t)) := by
      have hC1p := C1_pos (z := 1) (by grind) (by grind)
      have hf : 0 ≤ (GAMMA_HI - GAMMA_LO) * eval C1 1 * (1 - t) :=
        Rat.mul_nonneg (Rat.mul_nonneg hga (by grind)) (by grind)
      have := Rat.mul_nonneg hf (show 0 ≤ s - (1 - s) by grind)
      grind
    grind
  have hnum : (eval w2_global s * (1 - s) * eval P1_global t -
      eval P2_global s * (eval w1_global t * t)) * (s * (1 - t)) ≤
      (GAMMA_HI - GAMMA_LO) * eval C1 1 * (s * (1 - t)) := by grind
  have hdiv := le_of_mul_pos hden hnum
  unfold C_sliv; grind

/-- Above the sliver (`1 - s + delta0 ≤ t ≤ 1/2`), `K_P(s, t) ≤ 0`! -/
theorem K21_nonpos_above {s t : Rat}
    (hs0 : L1 ≤ s) (hs1 : s ≤ T1_KNOT)
    (ht0 : 0 ≤ t) (ht1 : t ≤ L1) (hts : 1 + delta0_cert - s ≤ t) :
    Poly2.eval2 (K_poly2 1 0) s t ≤ 0 := by
  rw [eval2_K_poly2]
  change 2 * (eval w2_global s * (1 - s) * eval P1_global t -
              eval P2_global s * (eval w1_global t * t)) ≤ 0
  have h2hi := w2_global_sliver hs0 hs1
  have h1lo := w1_global_lower ht0 ht1
  have hP1 := P1_global_pos ht0 ht1
  have hP2 := P2_global_pos hs0 hs1
  have hspos : 0 < s := by unfold L1 at *; grind
  have h1s : 0 < 1 - s := by unfold T1_KNOT at *; grind
  have h1t : 0 < 1 - t := by unfold L1 at *; grind
  have hden : 0 < s * (1 - t) := Rat.mul_pos hspos h1t
  have h1 : eval w2_global s * (1 - s) * eval P1_global t * (s * (1 - t)) ≤
      GAMMA_HI * eval P2_global s * eval P1_global t * ((1 - s) * (1 - t)) := by
    have hf : 0 ≤ (1 - s) * (1 - t) * eval P1_global t :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have := Rat.mul_nonneg (show 0 ≤ GAMMA_HI * eval P2_global s - eval w2_global s * s by grind) hf
    grind
  have h2 : GAMMA_LO * eval P1_global t * eval P2_global s * (s * t) ≤
      eval P2_global s * (eval w1_global t * t) * (s * (1 - t)) := by
    have hf : 0 ≤ s * t * eval P2_global s :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) ht0) (by grind)
    have := Rat.mul_nonneg (show 0 ≤ eval w1_global t * (1 - t) - GAMMA_LO * eval P1_global t by grind) hf
    grind
  -- Key identity: `GAMMA_LO * s * t - GAMMA_HI * (1 - s) * (1 - t) ≥ 0`
  have hkey : GAMMA_HI * ((1 - s) * (1 - t)) ≤ GAMMA_LO * (s * t) := by
    let δ := t - (1 - s)
    have hδ : delta0_cert ≤ δ := by dsimp only [δ]; grind
    have hsq : s * (1 - s) ≤ 1 / 4 := by
      have : 1 / 4 - s * (1 - s) = (s - 1 / 2) * (s - 1 / 2) := by grind
      have hnn : 0 ≤ (s - 1 / 2) * (s - 1 / 2) := by
        by_cases h : 0 ≤ s - 1 / 2
        · exact Rat.mul_nonneg h h
        · have : (s - 1 / 2) * (s - 1 / 2) = (1 / 2 - s) * (1 / 2 - s) := by grind
          rw [this]; exact Rat.mul_nonneg (by grind) (by grind)
      grind
    have hlin : GAMMA_LO ≤ GAMMA_LO * s + GAMMA_HI * (1 - s) := by
      have hga : 0 ≤ GAMMA_HI - GAMMA_LO := by unfold GAMMA_HI GAMMA_LO; grind
      have := Rat.mul_nonneg hga (by grind : 0 ≤ 1 - s)
      grind
    have hmul1 : (GAMMA_HI - GAMMA_LO) * (s * (1 - s)) ≤ (GAMMA_HI - GAMMA_LO) * (1 / 4) := by
      have hga : 0 ≤ GAMMA_HI - GAMMA_LO := by unfold GAMMA_HI GAMMA_LO; grind
      have := Rat.mul_nonneg hga (by grind : 0 ≤ 1 / 4 - s * (1 - s))
      grind
    have hmul2 : delta0_cert * GAMMA_LO ≤ δ * (GAMMA_LO * s + GAMMA_HI * (1 - s)) := by
      have hδ0 : 0 ≤ delta0_cert := by have := delta0_bounds.1; grind
      have ha : delta0_cert * GAMMA_LO ≤ δ * GAMMA_LO := by
        have := Rat.mul_nonneg (by grind : 0 ≤ δ - delta0_cert) (by unfold GAMMA_LO; grind : 0 ≤ GAMMA_LO)
        grind
      have hb : δ * GAMMA_LO ≤ δ * (GAMMA_LO * s + GAMMA_HI * (1 - s)) := by
        have := Rat.mul_nonneg (by grind : 0 ≤ δ) (by grind : 0 ≤ GAMMA_LO * s + GAMMA_HI * (1 - s) - GAMMA_LO)
        grind
      grind
    have hδeq : delta0_cert * GAMMA_LO = (GAMMA_HI - GAMMA_LO) * (1 / 4) := by
      unfold delta0_cert GAMMA_HI GAMMA_LO; grind
    have hid : GAMMA_LO * (s * t) - GAMMA_HI * ((1 - s) * (1 - t)) =
        δ * (GAMMA_LO * s + GAMMA_HI * (1 - s)) - (GAMMA_HI - GAMMA_LO) * (s * (1 - s)) := by
      dsimp only [δ]; grind
    grind
  have h3 : GAMMA_HI * eval P2_global s * eval P1_global t * ((1 - s) * (1 - t)) ≤
      GAMMA_LO * eval P1_global t * eval P2_global s * (s * t) := by
    have hf : 0 ≤ eval P2_global s * eval P1_global t := Rat.mul_nonneg (by grind) (by grind)
    have := Rat.mul_nonneg hf (show 0 ≤ GAMMA_LO * (s * t) - GAMMA_HI * ((1 - s) * (1 - t)) by grind)
    grind
  have hdiv := nonneg_of_mul_pos hden (show 0 ≤ -(eval w2_global s * (1 - s) * eval P1_global t -
      eval P2_global s * (eval w1_global t * t)) * (s * (1 - t)) by grind)
  grind

theorem intBelowAntiDiag_K21_eq :
    Poly2.intBelowAntiDiag (K_poly2 1 0) 1 L1 T1_KNOT 0 L1 = I21_main_cert := by
  unfold Poly2.intBelowAntiDiag Poly2.clamp
  have he1 : min T1_KNOT (max L1 (1 - L1)) = L1 := by unfold L1 T1_KNOT; grind
  have he2 : min T1_KNOT (max L1 (1 - 0)) = T1_KNOT := by unfold L1 T1_KNOT; grind
  rw [he1, he2, Poly2.intRect_self_x]
  have htrap : Poly2.intTrap (K_poly2 1 0) L1 T1_KNOT 0 0 1 (-1) = I21_main_cert := by
    unfold Poly2.intTrap I21_main_cert
    have hcv := int_change_of_var_gen
      (Poly.sub (Poly.mul (Poly.mul w2_z [L1, -L2]) Z1_flip) (Poly.mul C2 T1_flip))
      (-L1 / L2) (1 / L2) L1 T1_KNOT
    have h0 : -L1 / L2 + 1 / L2 * L1 = 0 := by unfold L1 L2; grind
    have h1 : -L1 / L2 + 1 / L2 * T1_KNOT = 1 := by unfold L1 L2 T1_KNOT; grind
    rw [h0, h1] at hcv
    have hcongr : int (Poly2.innerPoly (K_poly2 1 0) 0 0 1 (-1)) L1 T1_KNOT =
        int (Poly.scale 2 (composeLinear
          (Poly.sub (Poly.mul (Poly.mul w2_z [L1, -L2]) Z1_flip) (Poly.mul C2 T1_flip))
          (-L1 / L2) (1 / L2))) L1 T1_KNOT := by
      apply int_congr; intro s
      rw [Poly2.eval_innerPoly, eval_scale, eval_composeLinear, eval_sub, eval_mul, eval_mul, eval_mul]
      have harg : -L1 / L2 + 1 / L2 * s = (s - L1) / L2 := by unfold L1 L2; grind
      rw [harg]
      have hslice : int (Poly2.sliceS (K_poly2 1 0) s) (0 + 0 * s) (1 + -1 * s) =
          2 * (eval w2_global s * (1 - s) * int P1_global 0 (1 - s) -
               eval P2_global s * int (Poly.mul w1_global [0, 1]) 0 (1 - s)) := by
        have hs0 : 0 + 0 * s = 0 := by grind
        have hs1 : 1 + -1 * s = 1 - s := by grind
        rw [hs0, hs1]
        have hsp : int (Poly2.sliceS (K_poly2 1 0) s) 0 (1 - s) =
            int (Poly.add (Poly.scale (2 * (eval w2_global s * (1 - s))) P1_global)
                          (Poly.scale (-2 * eval P2_global s) (Poly.mul w1_global [0, 1]))) 0 (1 - s) := by
          apply int_congr; intro t
          rw [Poly2.eval_sliceS, eval2_K_poly2, eval_add, eval_scale, eval_scale, eval_mul]
          change 2 * (eval w2_global s * (1 - s) * eval P1_global t -
                      eval P2_global s * (eval w1_global t * t)) = _
          have ht : eval [0, 1] t = t := by simp [eval]; grind
          rw [ht]; grind
        rw [hsp, int_add, int_scale, int_scale]; grind
      rw [hslice, int_P1_global_0, int_tw1_global_0, eval_w2_global, eval_P2_global]
      unfold Z1_flip T1_flip
      rw [eval_composeLinear, eval_composeLinear]
      have hflip : 1 + -2 * L2 * ((s - L1) / L2) = (1 - s) / L1 := by unfold L1 L2; grind
      have hlin : eval [L1, -L2] ((s - L1) / L2) = 1 - s := by simp [eval]; unfold L1 L2; grind
      rw [hflip, hlin]
    rw [hcongr, int_scale]
    unfold L2 at hcv ⊢; grind
  rw [htrap]; grind

theorem intBand_sliver_le :
    Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) (1 + delta0_cert) L1 T1_KNOT 0 L1 -
    Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) 1 L1 T1_KNOT 0 L1 ≤ I21_sliver_cert := by
  have hd := delta0_bounds
  unfold Poly2.intBelowAntiDiag Poly2.clamp
  have e1 : min T1_KNOT (max L1 (1 + delta0_cert - L1)) = L1 + delta0_cert := by
    unfold L2 at hd; unfold L1 T1_KNOT; grind
  have e2 : min T1_KNOT (max L1 (1 + delta0_cert - 0)) = T1_KNOT := by
    unfold L2 at hd; unfold L1 T1_KNOT; grind
  have e3 : min T1_KNOT (max L1 (1 - L1)) = L1 := by unfold L1 T1_KNOT; grind
  have e4 : min T1_KNOT (max L1 (1 - 0)) = T1_KNOT := by unfold L1 T1_KNOT; grind
  rw [e1, e2, e3, e4, Poly2.intRect_self_x, Poly2.intRect_const2, Poly2.intTrap_const2, Poly2.intTrap_const2]
  have hC : 0 < C_sliv := C_sliv_pos
  have hsq : 0 ≤ C_sliv * (delta0_cert * delta0_cert) / 2 := by
    have := Rat.mul_nonneg (by grind : 0 ≤ C_sliv) (Rat.mul_nonneg (by grind : 0 ≤ delta0_cert) (by grind : 0 ≤ delta0_cert))
    grind
  unfold C_sliv at hsq
  unfold I21_sliver_cert C_sliv L1 L2 T1_KNOT
  grind

/-! #### Region `(3, 1)` Majorant `M31_poly2` -/

/-- Exact nonnegative 2D majorant on `[7/8, 1] × [0, T_HI]`:
`M31(s, t) = 2 P_3(s) (β'_Q P_1(t) - t w_1(t))`. -/
def M31_poly2 : Poly2 :=
  [ (Poly.scale (2 * beta_prime_cert) P3_global, P1_global),
    (Poly.scale (-2) P3_global, Poly.mul w1_global [0, 1]) ]

theorem eval2_M31_poly2 (s t : Rat) :
    Poly2.eval2 M31_poly2 s t =
      2 * eval P3_global s * (beta_prime_cert * eval P1_global t - t * eval w1_global t) := by
  unfold M31_poly2
  simp only [Poly2.eval2, Poly.eval_scale, Poly.eval_mul]
  have ht : eval [0, 1] t = t := by simp [eval]; grind
  rw [ht]; grind

theorem K31_le_M31 {s t : Rat}
    (hs0 : T1_KNOT ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ L1) :
    Poly2.eval2 (K_poly2 2 0) s t ≤ Poly2.eval2 M31_poly2 s t := by
  rw [eval2_K_poly2, eval2_M31_poly2]
  change 2 * (eval w3_global s * (1 - s) * eval P1_global t -
              eval P3_global s * (eval w1_global t * t)) ≤ _
  have hb := w3_global_beta hs0 hs1
  have hP1 := P1_global_pos ht0 ht1
  have hP3 := P3_global_pos hs0 hs1
  have hbp : BETA_Q ≤ beta_prime_cert := by
    unfold beta_prime_cert GAMMA_0 GAMMA_LO BETA_Q; grind
  have h1 : eval w3_global s * (1 - s) * eval P1_global t ≤
      BETA_Q * eval P3_global s * eval P1_global t := by
    have := Rat.mul_nonneg (show 0 ≤ BETA_Q * eval P3_global s - eval w3_global s * (1 - s) by grind) (by grind : 0 ≤ eval P1_global t)
    grind
  have h2 : BETA_Q * eval P3_global s * eval P1_global t ≤
      beta_prime_cert * eval P3_global s * eval P1_global t := by
    have := Rat.mul_nonneg (show 0 ≤ beta_prime_cert - BETA_Q by grind) (Rat.mul_nonneg (by grind : 0 ≤ eval P3_global s) (by grind : 0 ≤ eval P1_global t))
    grind
  grind

theorem M31_nonneg {s t : Rat}
    (hs0 : T1_KNOT ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ T_HI) :
    0 ≤ Poly2.eval2 M31_poly2 s t := by
  rw [eval2_M31_poly2]
  have hP3 := P3_global_pos hs0 hs1
  have htL : t ≤ L1 := by unfold T_HI at ht1; unfold L1; grind
  have h1hi := w1_global_upper ht0 htL
  have hP1 := P1_global_pos ht0 htL
  have h1t : 0 < 1 - t := by unfold L1 at htL; grind
  -- `t / (1 - t) ≤ T_HI / (1 - T_HI) = BETA_Q / GAMMA_LO`
  have hratio : t * GAMMA_LO ≤ (1 - t) * BETA_Q := by
    unfold T_HI at ht1; unfold GAMMA_LO BETA_Q; grind
  have hnum : t * eval w1_global t * (1 - t) ≤ beta_prime_cert * eval P1_global t * (1 - t) := by
    have ha : t * (eval w1_global t * (1 - t)) ≤ t * (GAMMA_0 * eval P1_global t) := by
      have := Rat.mul_nonneg ht0 (show 0 ≤ GAMMA_0 * eval P1_global t - eval w1_global t * (1 - t) by grind)
      grind
    have hb : t * (GAMMA_0 * eval P1_global t) ≤ beta_prime_cert * eval P1_global t * (1 - t) := by
      have hfac : t * GAMMA_0 ≤ beta_prime_cert * (1 - t) := by
        unfold GAMMA_LO BETA_Q at hratio
        unfold beta_prime_cert GAMMA_0 GAMMA_LO BETA_Q; grind
      have := Rat.mul_nonneg (show 0 ≤ beta_prime_cert * (1 - t) - t * GAMMA_0 by grind) (by grind : 0 ≤ eval P1_global t)
      grind
    grind
  have hinner : 0 ≤ beta_prime_cert * eval P1_global t - t * eval w1_global t := by
    have := le_of_mul_pos h1t hnum; grind
  exact Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) hinner

theorem K31_nonpos_above {s t : Rat}
    (hs0 : T1_KNOT ≤ s) (hs1 : s ≤ 1)
    (ht0 : T_HI ≤ t) (ht1 : t ≤ L1) :
    Poly2.eval2 (K_poly2 2 0) s t ≤ 0 := by
  rw [eval2_K_poly2]
  change 2 * (eval w3_global s * (1 - s) * eval P1_global t -
              eval P3_global s * (eval w1_global t * t)) ≤ 0
  have ht_ge0 : 0 ≤ t := by unfold T_HI at ht0; grind
  have hb := w3_global_beta hs0 hs1
  have h1lo := w1_global_lower ht_ge0 ht1
  have hP1 := P1_global_pos ht_ge0 ht1
  have hP3 := P3_global_pos hs0 hs1
  have h1t : 0 < 1 - t := by unfold L1 at ht1; grind
  have hratio : (1 - t) * BETA_Q ≤ t * GAMMA_LO := by
    unfold T_HI at ht0; unfold GAMMA_LO BETA_Q; grind
  have h1 : eval w3_global s * (1 - s) * eval P1_global t * (1 - t) ≤
      BETA_Q * eval P3_global s * eval P1_global t * (1 - t) := by
    have hf : 0 ≤ eval P1_global t * (1 - t) := Rat.mul_nonneg (by grind) (by grind)
    have := Rat.mul_nonneg (show 0 ≤ BETA_Q * eval P3_global s - eval w3_global s * (1 - s) by grind) hf
    grind
  have h2 : BETA_Q * eval P3_global s * eval P1_global t * (1 - t) ≤
      GAMMA_LO * eval P3_global s * eval P1_global t * t := by
    have hf : 0 ≤ eval P3_global s * eval P1_global t := Rat.mul_nonneg (by grind) (by grind)
    have := Rat.mul_nonneg hf (show 0 ≤ t * GAMMA_LO - (1 - t) * BETA_Q by grind)
    grind
  have h3 : GAMMA_LO * eval P3_global s * eval P1_global t * t ≤
      eval P3_global s * (eval w1_global t * t) * (1 - t) := by
    have hf : 0 ≤ eval P3_global s * t := Rat.mul_nonneg (by grind) ht_ge0
    have := Rat.mul_nonneg hf (show 0 ≤ eval w1_global t * (1 - t) - GAMMA_LO * eval P1_global t by grind)
    grind
  have hdiff := nonneg_of_mul_pos h1t (show 0 ≤ -(eval w3_global s * (1 - s) * eval P1_global t -
      eval P3_global s * (eval w1_global t * t)) * (1 - t) by grind)
  grind

theorem intBelowConst_M31_eq :
    Poly2.intBelowConst M31_poly2 T_HI T1_KNOT 1 0 L1 = I31_cert := by
  unfold Poly2.intBelowConst Poly2.clamp
  have he : min L1 (max 0 T_HI) = T_HI := by unfold L1 T_HI; grind
  rw [he]
  simp only [M31_poly2, Poly2.intRect, int_scale, int_P3_global_eq, int_P1_global_0, int_tw1_global_0]
  unfold I31_cert z_hi_cert; grind

/-! ## Section 5: Prefix Discretization Sandwich and Master Bilinear Kernel Bound -/

/-- Uniform grid knot `α_k = k / (2 K) ∈ [0, 1/2]` for `k ∈ {0, ..., K}`. -/
def alphaGrid (K k : Nat) : Rat := (k : Rat) / (2 * (K : Rat))

/-- Prefix hazard gap `g(t) = γ_0 - t w_1(t) / P_1(t)` on `[0, 1/2]`. -/
def gPrefix (t : Rat) : Rat :=
  GAMMA_0 - t * eval w1_global t / eval P1_global t

/-- Cumulative prefix mass `Z_1(t) = ∫_0^t P_1(u) du` on `[0, 1/2]`. -/
def Z1_val (t : Rat) : Rat := int P1_global 0 t

theorem alphaGrid_zero (K : Nat) : alphaGrid K 0 = 0 := by
  unfold alphaGrid; grind

theorem alphaGrid_top {K : Nat} (hK : 0 < K) : alphaGrid K K = L1 := by
  unfold alphaGrid L1
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  grind

private theorem rat_natCast_le {i j : Nat} (hij : i ≤ j) : (i : Rat) ≤ (j : Rat) := by
  have h : j = i + (j - i) := by omega
  rw [h]
  have hadd : ((i + (j - i) : Nat) : Rat) = (i : Rat) + ((j - i : Nat) : Rat) := by grind
  rw [hadd]
  have h0 : (0 : Rat) ≤ ((j - i : Nat) : Rat) := rat_natCast_nonneg (j - i)
  grind

theorem alphaGrid_mono {K i j : Nat} (hK : 0 < K) (hij : i ≤ j) :
    alphaGrid K i ≤ alphaGrid K j := by
  unfold alphaGrid
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hle : (i : Rat) ≤ (j : Rat) := rat_natCast_le hij
  have hden : (0 : Rat) < 2 * (K : Rat) := by grind
  have := Rat.mul_nonneg (show 0 ≤ (j : Rat) - (i : Rat) by grind)
    (show 0 ≤ 1 / (2 * (K : Rat)) by have := rat_div_pos (show (0 : Rat) < 1 by grind) hden; grind)
  grind

theorem alphaGrid_bounds {K k : Nat} (hK : 0 < K) (hk : k ≤ K) :
    0 ≤ alphaGrid K k ∧ alphaGrid K k ≤ L1 := by
  constructor
  · rw [← alphaGrid_zero K]; exact alphaGrid_mono hK (Nat.zero_le k)
  · rw [← alphaGrid_top hK]; exact alphaGrid_mono hK hk

theorem alphaGrid_step {K k : Nat} (hK : 0 < K) :
    alphaGrid K (k + 1) - alphaGrid K k = 1 / (2 * (K : Rat)) := by
  unfold alphaGrid
  have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  rw [hcast]; grind

theorem gPrefix_zero : gPrefix 0 = GAMMA_0 := by
  unfold gPrefix; grind

theorem gPrefix_half : gPrefix L1 = 0 := by
  unfold gPrefix
  rw [eval_w1_global, eval_P1_global]
  have h1 : L1 / L1 = 1 := by unfold L1; grind
  rw [h1, w1_hazard_half]
  have hP := P1_global_pos (t := L1) (by unfold L1; grind) (by grind)
  rw [eval_P1_global, h1] at hP
  unfold L1; grind

/-- `gPrefix` is antitone on `[0, 1/2]`: `s ≤ t → gPrefix t ≤ gPrefix s`. -/
theorem gPrefix_anti {s t : Rat} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ L1) :
    gPrefix t ≤ gPrefix s := by
  unfold gPrefix
  have hs1 : s ≤ L1 := by grind
  have ht0 : 0 ≤ t := by grind
  have hPs := P1_global_pos hs0 hs1
  have hPt := P1_global_pos ht0 ht1
  have hPa := P1_global_anti hs0 hst ht1
  have hsw := sw1_global_mono hs0 hst ht1
  have hws : 0 ≤ s * eval w1_global s := Rat.mul_nonneg hs0 (by have := w1_global_pos hs0 hs1; grind)
  have h1 : s * eval w1_global s * eval P1_global t ≤ s * eval w1_global s * eval P1_global s := by
    have := Rat.mul_nonneg hws (show 0 ≤ eval P1_global s - eval P1_global t by grind)
    grind
  have h2 : s * eval w1_global s * eval P1_global s ≤ t * eval w1_global t * eval P1_global s := by
    have := Rat.mul_nonneg (show 0 ≤ t * eval w1_global t - s * eval w1_global s by grind) (by grind : 0 ≤ eval P1_global s)
    grind
  have hden : 0 < eval P1_global s * eval P1_global t := Rat.mul_pos hPs hPt
  have hratio : s * eval w1_global s / eval P1_global s ≤ t * eval w1_global t / eval P1_global t := by
    apply le_of_mul_pos hden
    have hPs0 : eval P1_global s ≠ 0 := by grind
    have hPt0 : eval P1_global t ≠ 0 := by grind
    have heq1 : s * eval w1_global s / eval P1_global s * (eval P1_global s * eval P1_global t) =
        s * eval w1_global s * eval P1_global t := by grind
    have heq2 : t * eval w1_global t / eval P1_global t * (eval P1_global s * eval P1_global t) =
        t * eval w1_global t * eval P1_global s := by grind
    rw [heq1, heq2]; grind
  grind

theorem gPrefix_nonneg {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : 0 ≤ gPrefix t := by
  rw [← gPrefix_half]; exact gPrefix_anti h0 h1 (by grind)

theorem gPrefix_le_gamma0 {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : gPrefix t ≤ GAMMA_0 := by
  rw [← gPrefix_zero]; exact gPrefix_anti (by grind) h0 h1

theorem Z1_val_zero : Z1_val 0 = 0 := by
  unfold Z1_val; exact int_self P1_global 0

theorem Z1_val_eq_eval (t : Rat) : Z1_val t = eval Z1_z (t / L1) :=
  int_P1_global_0 t

theorem Z1_val_diff_bounds {a b : Rat} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ L1) :
    0 ≤ Z1_val b - Z1_val a ∧ Z1_val b - Z1_val a ≤ b - a := by
  unfold Z1_val
  have hsp : int P1_global 0 b - int P1_global 0 a = int P1_global a b := by
    have := int_split P1_global 0 a b; grind
  rw [hsp]
  constructor
  · exact int_nonneg_of_pointwise P1_global a b hab (fun x hx0 hx1 =>
      by have := P1_global_pos (t := x) (by grind) (by grind); grind)
  · have hle : int P1_global a b ≤ int (Poly.const 1) a b := by
      have hsub : 0 ≤ int (Poly.sub (Poly.const 1) P1_global) a b :=
        int_nonneg_of_pointwise _ a b hab (fun x hx0 hx1 => by
          rw [eval_sub, eval_const]
          have := P1_global_le_one (t := x) (by grind) (by grind); grind)
      rw [int_sub] at hsub; grind
    rw [int_const] at hle; grind

theorem Z1_val_bounds {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) :
    0 ≤ Z1_val t ∧ Z1_val t ≤ t := by
  have h := Z1_val_diff_bounds (a := 0) (b := t) (by grind) h0 h1
  rw [Z1_val_zero] at h; grind

theorem Z1_val_le_half {t : Rat} (h0 : 0 ≤ t) (h1 : t ≤ L1) : Z1_val t ≤ L1 := by
  have := (Z1_val_bounds h0 h1).2; grind

/-- Exact integral `∫_a^b 4 P_1(s) Z_1(s) ds = 2 (Z_1(b)^2 - Z_1(a)^2)`. -/
private def Z1_global : Poly := composeLinear Z1_z 0 (1 / L1)

private theorem eval_Z1_global (t : Rat) : eval Z1_global t = Z1_val t := by
  unfold Z1_global
  rw [eval_composeLinear, Z1_val_eq_eval]
  have : 0 + 1 / L1 * t = t / L1 := by unfold L1; grind
  rw [this]

private theorem eval_deriv_Z1_global (t : Rat) : eval (deriv Z1_global) t = eval P1_global t := by
  unfold Z1_global Z1_z P1_global
  rw [eval_deriv_composeLinear, eval_deriv_scale, eval_deriv_antideriv, eval_composeLinear]
  unfold L1; grind

theorem int_four_P1_Z1 (a b : Rat) :
    int (Poly.scale 4 (Poly.mul P1_global Z1_global)) a b =
      2 * (Z1_val b * Z1_val b - Z1_val a * Z1_val a) := by
  have hcongr : int (Poly.scale 4 (Poly.mul P1_global Z1_global)) a b =
      int (deriv (Poly.scale 2 (Poly.mul Z1_global Z1_global))) a b := by
    apply int_congr; intro x
    rw [eval_scale, eval_mul, eval_deriv_scale, eval_deriv_mul, eval_deriv_Z1_global]
    grind
  rw [hcongr, int_deriv, eval_scale, eval_scale, eval_mul, eval_mul,
      eval_Z1_global, eval_Z1_global]
  grind

/-- Global polynomial integrand of `Y_cert`: `4 (γ_0 P_1(s) - s w_1(s)) Z_1(s)`. -/
private def Y_integrand : Poly :=
  Poly.scale 4 (Poly.mul (Poly.sub (Poly.scale GAMMA_0 P1_global) (Poly.mul w1_global [0, 1])) Z1_global)

theorem eval_Y_integrand (s : Rat) :
    eval Y_integrand s = 4 * (GAMMA_0 * eval P1_global s - s * eval w1_global s) * Z1_val s := by
  unfold Y_integrand
  rw [eval_scale, eval_mul, eval_sub, eval_scale, eval_mul, eval_Z1_global]
  have hs : eval [0, 1] s = s := by simp [eval]; grind
  rw [hs]; grind

theorem int_Y_integrand_eq : int Y_integrand 0 L1 = Y_cert := by
  unfold Y_cert
  have hcv := int_change_of_var_gen
    (Poly.mul (Poly.sub (Poly.scale GAMMA_0 C1) sw1_z) Z1_z) 0 (1 / L1) 0 L1
  have h0 : 0 + 1 / L1 * 0 = 0 := by grind
  have h1 : 0 + 1 / L1 * L1 = 1 := by unfold L1; grind
  rw [h0, h1] at hcv
  have hcongr : int Y_integrand 0 L1 =
      int (Poly.scale 4 (composeLinear (Poly.mul (Poly.sub (Poly.scale GAMMA_0 C1) sw1_z) Z1_z) 0 (1 / L1))) 0 L1 := by
    apply int_congr; intro s
    rw [eval_Y_integrand, eval_scale, eval_composeLinear, eval_mul, eval_sub, eval_scale]
    have harg : 0 + 1 / L1 * s = s / L1 := by unfold L1; grind
    rw [harg, Z1_val_eq_eval, eval_P1_global, eval_w1_global]
    unfold sw1_z
    rw [eval_cons, eval_scale]
    unfold L1; grind
  rw [hcongr, int_scale]
  have hL1 : L1 = 1 / 2 := rfl
  rw [hL1] at hcv ⊢; grind

/-- Discrete prefix strategy weight `y_k = 2 Z_1(α_k)^2 (g(α_k) - g(α_{k+1}))` for `k = 1..K-1`. -/
def prefixWeight (K k : Nat) : Rat :=
  2 * Z1_val (alphaGrid K k) * Z1_val (alphaGrid K k) *
    (gPrefix (alphaGrid K k) - gPrefix (alphaGrid K (k + 1)))

/-- Helper sum over `m ∈ {0, ..., n - 1}`. -/
def sumRange (n : Nat) (f : Nat → Rat) : Rat :=
  match n with
  | 0 => 0
  | m + 1 => sumRange m f + f m

theorem sumRange_add (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun m => f m + g m) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ m ih => simp [sumRange, ih]; grind

theorem sumRange_sub (n : Nat) (f g : Nat → Rat) :
    sumRange n (fun m => f m - g m) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ m ih => simp [sumRange, ih]; grind

theorem sumRange_scale (n : Nat) (c : Rat) (f : Nat → Rat) :
    sumRange n (fun m => c * f m) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih]; grind

theorem sumRange_le (n : Nat) (f g : Nat → Rat) (h : ∀ m, m < n → f m ≤ g m) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    grind

theorem sumRange_congr (n : Nat) (f g : Nat → Rat) (h : ∀ m, m < n → f m = g m) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem sumRange_telescope (n : Nat) (F : Nat → Rat) :
    sumRange n (fun m => F (m + 1) - F m) = F n - F 0 := by
  induction n with
  | zero => simp [sumRange]; grind
  | succ m ih => simp only [sumRange, ih]; grind

/-- Exact discrete prefix weight `Y_disc(K) = ∑_{k=0}^{K-1} y_k` (note `y_0 = 0` since `Z_1(0) = 0`). -/
def Y_disc (K : Nat) : Rat := sumRange K (prefixWeight K)

/-- Exact shell-upper prefix weight `Y_upper(K) = ∑_{m=0}^{K-1} 2 (Z_{m+1}^2 - Z_m^2) g_m`. -/
def Y_upper (K : Nat) : Rat :=
  sumRange K (fun m =>
    2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
         Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) * gPrefix (alphaGrid K m))

/-- Exact shell form of `Y_disc(K)` via Abel summation. -/
theorem Y_disc_eq_shell {K : Nat} (hK : 0 < K) :
    Y_disc K =
      sumRange K (fun m =>
        2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
             Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) * gPrefix (alphaGrid K (m + 1))) := by
  have habel : ∀ n : Nat,
      sumRange n (fun m =>
        2 * Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m) *
          (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) +
      2 * Z1_val (alphaGrid K n) * Z1_val (alphaGrid K n) * gPrefix (alphaGrid K n) =
      sumRange n (fun m =>
        2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
             Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) * gPrefix (alphaGrid K (m + 1))) := by
    intro n
    induction n with
    | zero =>
      simp only [sumRange, alphaGrid_zero, Z1_val_zero]; grind
    | succ m ih =>
      simp only [sumRange] at ih ⊢; grind
  have h := habel K
  rw [alphaGrid_top hK, gPrefix_half] at h
  unfold Y_disc prefixWeight
  grind

/-- Exact shell-difference formula for `Y_upper(K) - Y_disc(K)`. -/
theorem Y_upper_sub_Y_disc {K : Nat} (hK : 0 < K) :
    Y_upper K - Y_disc K =
      sumRange K (fun m =>
        2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
             Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) *
          (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) := by
  rw [Y_disc_eq_shell hK]
  unfold Y_upper
  rw [← sumRange_sub]
  apply sumRange_congr; intro m _
  grind

/-- **Prefix Discretization Sandwich**: for every `K > 0`,
`Y_disc(K) ≤ Y_cert ≤ Y_upper(K)` and `Y_upper(K) - Y_disc(K) ≤ γ_0 / K`. -/
theorem prefix_discretization_bound (K : Nat) (hK : 0 < K) :
    Y_disc K ≤ Y_cert ∧ Y_cert ≤ Y_upper K ∧ Y_upper K - Y_disc K ≤ GAMMA_0 / (K : Rat) := by
  have hY_sum : Y_cert = sumRange K (fun m => int Y_integrand (alphaGrid K m) (alphaGrid K (m + 1))) := by
    rw [← int_Y_integrand_eq]
    have ht := sumRange_telescope K (fun m => int Y_integrand 0 (alphaGrid K m))
    have hsplit : sumRange K (fun m => int Y_integrand (alphaGrid K m) (alphaGrid K (m + 1))) =
        sumRange K (fun m => int Y_integrand 0 (alphaGrid K (m + 1)) - int Y_integrand 0 (alphaGrid K m)) := by
      apply sumRange_congr; intro m _
      have := int_split Y_integrand 0 (alphaGrid K m) (alphaGrid K (m + 1)); grind
    rw [hsplit, ht, alphaGrid_zero, alphaGrid_top hK, int_self]; grind
  have hcell : ∀ m, m < K →
      2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
           Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) * gPrefix (alphaGrid K (m + 1)) ≤
        int Y_integrand (alphaGrid K m) (alphaGrid K (m + 1)) ∧
      int Y_integrand (alphaGrid K m) (alphaGrid K (m + 1)) ≤
        2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
             Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) * gPrefix (alphaGrid K m) := by
    intro m hm
    let a := alphaGrid K m
    let b := alphaGrid K (m + 1)
    have hab : a ≤ b := alphaGrid_mono hK (by omega)
    have ha0 : 0 ≤ a := (alphaGrid_bounds hK (by omega)).1
    have hb1 : b ≤ L1 := (alphaGrid_bounds hK (by omega)).2
    have hint4 := int_four_P1_Z1 a b
    have hlo : int (Poly.scale (gPrefix b) (Poly.scale 4 (Poly.mul P1_global Z1_global))) a b ≤
        int Y_integrand a b := by
      have hsub : 0 ≤ int (Poly.sub Y_integrand (Poly.scale (gPrefix b) (Poly.scale 4 (Poly.mul P1_global Z1_global)))) a b := by
        apply int_nonneg_of_pointwise _ a b hab; intro x hx0 hx1
        rw [eval_sub, eval_Y_integrand, eval_scale, eval_scale, eval_mul, eval_Z1_global]
        have hg := gPrefix_anti (by grind) hx1 hb1
        have hPx := P1_global_pos (t := x) (by grind) (by grind)
        have hZx := (Z1_val_bounds (t := x) (by grind) (by grind)).1
        have hmul : gPrefix b * eval P1_global x ≤ gPrefix x * eval P1_global x := by
          have := Rat.mul_nonneg (show 0 ≤ gPrefix x - gPrefix b by grind) (by grind : 0 ≤ eval P1_global x)
          grind
        have hgx : gPrefix x * eval P1_global x = GAMMA_0 * eval P1_global x - x * eval w1_global x := by
          unfold gPrefix
          have hPne : eval P1_global x ≠ 0 := by grind
          grind
        rw [hgx] at hmul
        have := Rat.mul_nonneg (show 0 ≤ 4 * Z1_val x by grind) (show 0 ≤ (GAMMA_0 * eval P1_global x - x * eval w1_global x) - gPrefix b * eval P1_global x by grind)
        grind
      rw [int_sub] at hsub; grind
    have hhi : int Y_integrand a b ≤
        int (Poly.scale (gPrefix a) (Poly.scale 4 (Poly.mul P1_global Z1_global))) a b := by
      have hsub : 0 ≤ int (Poly.sub (Poly.scale (gPrefix a) (Poly.scale 4 (Poly.mul P1_global Z1_global))) Y_integrand) a b := by
        apply int_nonneg_of_pointwise _ a b hab; intro x hx0 hx1
        rw [eval_sub, eval_Y_integrand, eval_scale, eval_scale, eval_mul, eval_Z1_global]
        have hg := gPrefix_anti ha0 hx0 (by grind)
        have hPx := P1_global_pos (t := x) (by grind) (by grind)
        have hZx := (Z1_val_bounds (t := x) (by grind) (by grind)).1
        have hmul : gPrefix x * eval P1_global x ≤ gPrefix a * eval P1_global x := by
          have := Rat.mul_nonneg (show 0 ≤ gPrefix a - gPrefix x by grind) (by grind : 0 ≤ eval P1_global x)
          grind
        have hgx : gPrefix x * eval P1_global x = GAMMA_0 * eval P1_global x - x * eval w1_global x := by
          unfold gPrefix
          have hPne : eval P1_global x ≠ 0 := by grind
          grind
        rw [hgx] at hmul
        have := Rat.mul_nonneg (show 0 ≤ 4 * Z1_val x by grind) (show 0 ≤ gPrefix a * eval P1_global x - (GAMMA_0 * eval P1_global x - x * eval w1_global x) by grind)
        grind
      rw [int_sub] at hsub; grind
    rw [int_scale, hint4] at hlo hhi
    exact ⟨by grind, by grind⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Y_disc_eq_shell hK, hY_sum]
    exact sumRange_le K _ _ (fun m hm => (hcell m hm).1)
  · rw [hY_sum]; unfold Y_upper
    exact sumRange_le K _ _ (fun m hm => (hcell m hm).2)
  · clear hcell hY_sum
    rw [Y_upper_sub_Y_disc hK]
    have hstep : sumRange K (fun m =>
        2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
             Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) *
          (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) ≤
        sumRange K (fun m =>
          (1 / (K : Rat)) * (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) := by
      apply sumRange_le; intro m hm
      have hab : alphaGrid K m ≤ alphaGrid K (m + 1) := alphaGrid_mono hK (by omega)
      have ha0 : 0 ≤ alphaGrid K m := (alphaGrid_bounds hK (by omega)).1
      have hb1 : alphaGrid K (m + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
      have hdg : 0 ≤ gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)) := by
        have := gPrefix_anti ha0 hab hb1; grind
      have hdz := Z1_val_diff_bounds ha0 hab hb1
      have hza := Z1_val_le_half ha0 (by grind)
      have hzb := Z1_val_le_half (by grind) hb1
      have hsumZ : Z1_val (alphaGrid K (m + 1)) + Z1_val (alphaGrid K m) ≤ 1 := by
        unfold L1 at hza hzb; grind
      have hdiff_step : alphaGrid K (m + 1) - alphaGrid K m = 1 / (2 * (K : Rat)) :=
        alphaGrid_step hK
      have hsq_le : 2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
            Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) ≤ 1 / (K : Rat) := by
        have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
        have hdz2 : Z1_val (alphaGrid K (m + 1)) - Z1_val (alphaGrid K m) ≤ 1 / (2 * (K : Rat)) := by
          rw [hdiff_step] at hdz; exact hdz.2
        have hfac1 : (Z1_val (alphaGrid K (m + 1)) - Z1_val (alphaGrid K m)) *
            (Z1_val (alphaGrid K (m + 1)) + Z1_val (alphaGrid K m)) ≤
            (Z1_val (alphaGrid K (m + 1)) - Z1_val (alphaGrid K m)) * 1 := by
          have := Rat.mul_nonneg hdz.1 (show 0 ≤ 1 - (Z1_val (alphaGrid K (m + 1)) + Z1_val (alphaGrid K m)) by grind)
          grind
        have hsq_eq : Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
            Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m) =
            (Z1_val (alphaGrid K (m + 1)) - Z1_val (alphaGrid K m)) *
            (Z1_val (alphaGrid K (m + 1)) + Z1_val (alphaGrid K m)) := by grind
        rw [hsq_eq]
        have h2eq : 2 * (1 / (2 * (K : Rat))) = 1 / (K : Rat) := by grind
        grind
      have := Rat.mul_nonneg (show 0 ≤ 1 / (K : Rat) - 2 * (Z1_val (alphaGrid K (m + 1)) * Z1_val (alphaGrid K (m + 1)) -
            Z1_val (alphaGrid K m) * Z1_val (alphaGrid K m)) by grind) hdg
      grind
    have htel : sumRange K (fun m =>
        (1 / (K : Rat)) * (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) =
        GAMMA_0 / (K : Rat) := by
      rw [sumRange_scale]
      have hneg := sumRange_telescope K (fun m => -gPrefix (alphaGrid K m))
      have hcon : sumRange K (fun m => gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1))) =
          sumRange K (fun m => -gPrefix (alphaGrid K (m + 1)) - (-gPrefix (alphaGrid K m))) := by
        apply sumRange_congr; intro m _; grind
      rw [hcon, hneg, alphaGrid_zero, alphaGrid_top hK, gPrefix_zero, gPrefix_half]
      have hKp : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
      grind
    rw [htel] at hstep; exact hstep

theorem Y_disc_nonneg (K : Nat) (hK : 0 < K) : 0 ≤ Y_disc K := by
  unfold Y_disc prefixWeight
  have h0 : ∀ n : Nat, sumRange n (fun _ => (0 : Rat)) = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simp [sumRange, ih]; grind
  rw [← h0 K]
  apply sumRange_le; intro m hm
  have hab : alphaGrid K m ≤ alphaGrid K (m + 1) := alphaGrid_mono hK (by omega)
  have ha0 : 0 ≤ alphaGrid K m := (alphaGrid_bounds hK (by omega)).1
  have hb1 : alphaGrid K (m + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
  have hdg : 0 ≤ gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)) := by
    have := gPrefix_anti ha0 hab hb1; grind
  have hZ := (Z1_val_bounds ha0 (by grind)).1
  exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) hZ) hZ) hdg

/-- **Exact Discrete Prefix Ratio Bound**: for any `K > 0`,
`(Y_upper K + I_ub_cert) ≤ c_poly_cert * (1 + Y_disc K) + γ_0 / K`. -/
theorem prefix_ratio_bound (K : Nat) (hK : 0 < K) :
    Y_upper K + I_ub_cert ≤ c_poly_cert * (1 + Y_disc K) + GAMMA_0 / (K : Rat) := by
  have hpb := prefix_discretization_bound K hK
  have hc_lt : c_poly_cert < 1 / 5 := c_poly_cert_lt_fifth
  have hY0 : 0 ≤ Y_disc K := Y_disc_nonneg K hK
  have hYc : 0 ≤ Y_cert := by grind
  have hdef : Y_cert + I_ub_cert = c_poly_cert * (1 + Y_cert) := by
    unfold c_poly_cert
    have hpos : 0 < 1 + Y_cert := by grind
    grind
  have hmul : c_poly_cert * (Y_cert - Y_disc K) ≤ 1 * (Y_cert - Y_disc K) := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - c_poly_cert by grind) (show 0 ≤ Y_cert - Y_disc K by grind)
    grind
  grind

/-- **L-shell summation identity**: for any `a, d : Nat → Rat` with partial sums `Z n = sumRange n d`,
`∑_{j < n} ∑_{l < n} a (max j l) * d j * d l = ∑_{m < n} a m * (Z(m+1)^2 - Z(m)^2)`. -/
theorem sum_max_shell (n : Nat) (a d : Nat → Rat) :
    sumRange n (fun j => sumRange n (fun l => a (max j l) * d j * d l)) =
      sumRange n (fun m =>
        a m * (sumRange (m + 1) d * sumRange (m + 1) d - sumRange m d * sumRange m d)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hL : sumRange (k + 1) (fun j => sumRange (k + 1) (fun l => a (max j l) * d j * d l)) =
        sumRange k (fun j => sumRange k (fun l => a (max j l) * d j * d l) + a (max j k) * d j * d k) +
        (sumRange k (fun l => a (max k l) * d k * d l) + a (max k k) * d k * d k) := rfl
    have hR : sumRange (k + 1) (fun m =>
        a m * (sumRange (m + 1) d * sumRange (m + 1) d - sumRange m d * sumRange m d)) =
        sumRange k (fun m =>
          a m * (sumRange (m + 1) d * sumRange (m + 1) d - sumRange m d * sumRange m d)) +
        a k * ((sumRange k d + d k) * (sumRange k d + d k) - sumRange k d * sumRange k d) := rfl
    rw [hL, hR]
    have hrow : sumRange k (fun j =>
        sumRange k (fun l => a (max j l) * d j * d l) + a (max j k) * d j * d k) =
        sumRange k (fun j => sumRange k (fun l => a (max j l) * d j * d l)) +
        sumRange k (fun j => a (max j k) * d j * d k) :=
      sumRange_add k _ _
    rw [hrow, ih]
    have h1 : sumRange k (fun j => a (max j k) * d j * d k) =
        (a k * d k) * sumRange k d := by
      have hc : sumRange k (fun j => a (max j k) * d j * d k) =
          sumRange k (fun j => (a k * d k) * d j) := by
        apply sumRange_congr; intro j hj
        have hm : max j k = k := Nat.max_eq_right (by omega)
        rw [hm]; grind
      rw [hc, sumRange_scale]
    have h2 : sumRange k (fun l => a (max k l) * d k * d l) =
        (a k * d k) * sumRange k d := by
      have hc : sumRange k (fun l => a (max k l) * d k * d l) =
          sumRange k (fun l => (a k * d k) * d l) := by
        apply sumRange_congr; intro l hl
        have hm : max k l = k := Nat.max_eq_left (by omega)
        rw [hm]
      rw [hc, sumRange_scale]
    have hm : max k k = k := Nat.max_self k
    rw [h1, h2, hm]
    generalize sumRange k (fun m => a m * (sumRange (m + 1) d * sumRange (m + 1) d - sumRange m d * sumRange m d)) = S
    generalize sumRange k d = Z
    grind

/-! ### Partition Covering, 1D/2D Telescoping, and Master Bilinear Kernel Bound -/

/-- Exact list sum over `Rat`. -/
def listSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Sum of `f` over a list. -/
def sum1 (xs : List α) (f : α → Rat) : Rat := listSum (xs.map f)

/-- Double sum of `f` over two lists. -/
def sum2 (xs : List α) (ys : List β) (f : α → β → Rat) : Rat :=
  sum1 xs (fun x => sum1 ys (fun y => f x y))

theorem sum1_nil (f : α → Rat) : sum1 [] f = 0 := rfl

theorem sum1_cons (x : α) (xs : List α) (f : α → Rat) :
    sum1 (x :: xs) f = f x + sum1 xs f := rfl

theorem sum1_append (xs ys : List α) (f : α → Rat) :
    sum1 (xs ++ ys) f = sum1 xs f + sum1 ys f := by
  induction xs with
  | nil => simp [sum1, listSum]; grind
  | cons x rest ih => simp only [List.cons_append, sum1_cons, ih]; grind

theorem sum1_add (xs : List α) (f g : α → Rat) :
    sum1 xs (fun x => f x + g x) = sum1 xs f + sum1 xs g := by
  induction xs with
  | nil => simp [sum1, listSum]; grind
  | cons x rest ih => simp only [sum1_cons, ih]; grind

theorem sum1_sub (xs : List α) (f g : α → Rat) :
    sum1 xs (fun x => f x - g x) = sum1 xs f - sum1 xs g := by
  induction xs with
  | nil => simp [sum1, listSum]; grind
  | cons x rest ih => simp only [sum1_cons, ih]; grind

theorem sum1_scale (xs : List α) (c : Rat) (f : α → Rat) :
    sum1 xs (fun x => c * f x) = c * sum1 xs f := by
  induction xs with
  | nil => simp [sum1, listSum]
  | cons x rest ih => simp only [sum1_cons, ih]; grind

theorem sum1_le (xs : List α) (f g : α → Rat) (h : ∀ x ∈ xs, f x ≤ g x) :
    sum1 xs f ≤ sum1 xs g := by
  induction xs with
  | nil => simp [sum1, listSum]
  | cons x rest ih =>
    simp only [sum1_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    grind

theorem sum1_nonpos (xs : List α) (f : α → Rat) (h : ∀ x ∈ xs, f x ≤ 0) :
    sum1 xs f ≤ 0 := by
  induction xs with
  | nil => simp [sum1, listSum]
  | cons x rest ih =>
    simp only [sum1_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    grind

theorem sum1_congr (xs : List α) (f g : α → Rat) (h : ∀ x ∈ xs, f x = g x) :
    sum1 xs f = sum1 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [sum1_cons, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sum2_add (xs : List α) (ys : List β) (f g : α → β → Rat) :
    sum2 xs ys (fun x y => f x y + g x y) = sum2 xs ys f + sum2 xs ys g := by
  unfold sum2
  rw [← sum1_add]
  apply sum1_congr; intro x _
  exact sum1_add ys (f x) (g x)

theorem sum2_sub (xs : List α) (ys : List β) (f g : α → β → Rat) :
    sum2 xs ys (fun x y => f x y - g x y) = sum2 xs ys f - sum2 xs ys g := by
  unfold sum2
  rw [← sum1_sub]
  apply sum1_congr; intro x _
  exact sum1_sub ys (f x) (g x)

theorem sum2_scale (xs : List α) (ys : List β) (c : Rat) (f : α → β → Rat) :
    sum2 xs ys (fun x y => c * f x y) = c * sum2 xs ys f := by
  unfold sum2
  rw [← sum1_scale]
  apply sum1_congr; intro x _
  exact sum1_scale ys c (f x)

theorem sum2_le (xs : List α) (ys : List β) (f g : α → β → Rat)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y ≤ g x y) :
    sum2 xs ys f ≤ sum2 xs ys g := by
  unfold sum2
  apply sum1_le; intro x hx
  exact sum1_le ys (f x) (g x) (fun y hy => h x hx y hy)

theorem sum2_nonpos (xs : List α) (ys : List β) (f : α → β → Rat)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y ≤ 0) :
    sum2 xs ys f ≤ 0 := by
  unfold sum2
  apply sum1_nonpos; intro x hx
  exact sum1_nonpos ys (f x) (fun y hy => h x hx y hy)

theorem sum2_congr (xs : List α) (ys : List β) (f g : α → β → Rat)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y = g x y) :
    sum2 xs ys f = sum2 xs ys g := by
  unfold sum2
  apply sum1_congr; intro x hx
  exact sum1_congr ys (f x) (g x) (fun y hy => h x hx y hy)

/-- Concatenation of `b 0 ++ b 1 ++ ... ++ b (n - 1)`. -/
def rangeList (n : Nat) (b : Nat → List α) : List α :=
  match n with
  | 0 => []
  | m + 1 => rangeList m b ++ b m

theorem mem_rangeList {n : Nat} {b : Nat → List α} {x : α} :
    x ∈ rangeList n b ↔ ∃ j, j < n ∧ x ∈ b j := by
  induction n with
  | zero => simp [rangeList]
  | succ m ih =>
    simp only [rangeList, List.mem_append, ih]
    constructor
    · rintro (⟨j, hj, hmem⟩ | hmem)
      · exact ⟨j, by omega, hmem⟩
      · exact ⟨m, by omega, hmem⟩
    · rintro ⟨j, hj, hmem⟩
      by_cases hjm : j < m
      · exact Or.inl ⟨j, hjm, hmem⟩
      · have hjeq : j = m := by omega
        subst hjeq; exact Or.inr hmem

theorem sum1_rangeList (n : Nat) (b : Nat → List α) (f : α → Rat) :
    sum1 (rangeList n b) f = sumRange n (fun j => sum1 (b j) f) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [rangeList, sumRange, sum1_append, ih]

theorem sum2_rangeList (n : Nat) (b : Nat → List α) (f : α → α → Rat) :
    sum2 (rangeList n b) (rangeList n b) f =
      sumRange n (fun j => sumRange n (fun l => sum2 (b j) (b l) f)) := by
  unfold sum2
  rw [sum1_rangeList]
  apply sumRange_congr; intro j _
  have hinner : ∀ m, sum1 (b j) (fun x => sum1 (rangeList m b) (fun y => f x y)) =
      sumRange m (fun l => sum1 (b j) (fun x => sum1 (b l) (fun y => f x y))) := by
    intro m
    induction m with
    | zero =>
      simp only [rangeList, sumRange, sum1_nil]
      have h0 : ∀ (xs : List α), sum1 xs (fun _ => (0 : Rat)) = 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ihx => simp [sum1_cons, ihx]; grind
      exact h0 (b j)
    | succ m ih =>
      simp only [rangeList, sumRange]
      have hsp : sum1 (b j) (fun x => sum1 (rangeList m b ++ b m) (fun y => f x y)) =
          sum1 (b j) (fun x => sum1 (rangeList m b) (fun y => f x y) + sum1 (b m) (fun y => f x y)) := by
        apply sum1_congr; intro x _; exact sum1_append _ _ _
      rw [hsp, sum1_add, ih]
  exact hinner n

/-- Contiguous non-overlapping partition of `[u, v]` by elements of `xs` with endpoints `(lo, hi)`. -/
inductive Covers (lo hi : α → Rat) : Rat → List α → Rat → Prop
  | nil (u : Rat) : Covers lo hi u [] u
  | cons {u v : Rat} {x : α} {xs : List α} :
      lo x = u → lo x ≤ hi x → Covers lo hi (hi x) xs v → Covers lo hi u (x :: xs) v

theorem Covers.le {lo hi : α → Rat} {u v : Rat} {xs : List α} (h : Covers lo hi u xs v) :
    u ≤ v := by
  induction h with
  | nil u => exact Rat.le_refl
  | cons hlo hle _ ih => grind

theorem Covers.mem_bounds {lo hi : α → Rat} {u v : Rat} {xs : List α} (h : Covers lo hi u xs v) :
    ∀ x ∈ xs, u ≤ lo x ∧ lo x ≤ hi x ∧ hi x ≤ v := by
  induction h with
  | nil _ => intro x hx; cases hx
  | cons hlo hle hrest ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · have hrv := hrest.le; grind
    · have hb := ih y hmem; grind

theorem Covers.append {lo hi : α → Rat} {u m v : Rat} {xs ys : List α}
    (h1 : Covers lo hi u xs m) (h2 : Covers lo hi m ys v) :
    Covers lo hi u (xs ++ ys) v := by
  induction h1 with
  | nil _ => exact h2
  | cons hlo hle _ ih => exact Covers.cons hlo hle (ih h2)

/-- 1D telescoping sum over any covering partition. -/
theorem Covers.sum1_telescope {lo hi : α → Rat} {u v : Rat} {xs : List α}
    (h : Covers lo hi u xs v) (F : Rat → Rat → Rat)
    (hself : ∀ a, F a a = 0)
    (hsplit : ∀ a m b, a ≤ m → m ≤ b → F a m + F m b = F a b) :
    sum1 xs (fun x => F (lo x) (hi x)) = F u v := by
  induction h with
  | nil a => simp [sum1, listSum, hself]
  | cons hlo hle hrest ih =>
    simp only [sum1_cons, ih, hlo]
    exact hsplit _ _ _ (by rw [← hlo]; exact hle) hrest.le

/-- 2D telescoping sum over two covering partitions. -/
theorem Covers.sum2_telescope {lo hi : α → Rat} {lo' hi' : β → Rat}
    {u v u' v' : Rat} {xs : List α} {ys : List β}
    (hx : Covers lo hi u xs v) (hy : Covers lo' hi' u' ys v')
    (F : Rat → Rat → Rat → Rat → Rat)
    (hself_x : ∀ a c d, c ≤ d → F a a c d = 0)
    (hself_y : ∀ a b c, a ≤ b → F a b c c = 0)
    (hsplit_x : ∀ a m b c d, a ≤ m → m ≤ b → c ≤ d → F a m c d + F m b c d = F a b c d)
    (hsplit_y : ∀ a b c m d, a ≤ b → c ≤ m → m ≤ d → F a b c m + F a b m d = F a b c d) :
    sum2 xs ys (fun x y => F (lo x) (hi x) (lo' y) (hi' y)) = F u v u' v' := by
  unfold sum2
  have hinner : sum1 xs (fun x => sum1 ys (fun y => F (lo x) (hi x) (lo' y) (hi' y))) =
      sum1 xs (fun x => F (lo x) (hi x) u' v') := by
    apply sum1_congr; intro x hxmem
    have hbx := hx.mem_bounds x hxmem
    exact hy.sum1_telescope (fun c d => F (lo x) (hi x) c d)
      (fun c => hself_y (lo x) (hi x) c hbx.2.1)
      (fun c m d hcm hmd => hsplit_y (lo x) (hi x) c m d hbx.2.1 hcm hmd)
  rw [hinner]
  exact hx.sum1_telescope (fun a b => F a b u' v')
    (fun a => hself_x a u' v' hy.le)
    (fun a m b ham hmb => hsplit_x a m b u' v' ham hmb hy.le)

/-- Prefix grid covering: if each bucket `b1 j` covers `[α_j, α_{j+1}]`, then `rangeList n b1` covers `[0, α_n]`. -/
theorem covers_rangeList_alpha {lo hi : α → Rat} {K : Nat} (b1 : Nat → List α)
    (hb : ∀ j, j < K → Covers lo hi (alphaGrid K j) (b1 j) (alphaGrid K (j + 1))) :
    ∀ n, n ≤ K → Covers lo hi 0 (rangeList n b1) (alphaGrid K n) := by
  intro n hn
  induction n with
  | zero => rw [alphaGrid_zero]; exact Covers.nil 0
  | succ m ih =>
    exact (ih (by omega)).append (hb m (by omega))

/-- Exact Fubini swap for discrete `K`-grid prefix sums. -/
theorem sumRange_prefix_swap (n : Nat) (g : Nat → Rat) (M : Nat → Nat → Rat) :
    sumRange n (fun k => (g k - g (k + 1)) * sumRange k (fun j => sumRange k (fun l => M j l))) =
      sumRange n (fun j => sumRange n (fun l => (g (max j l + 1) - g n) * M j l)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hL : sumRange (k + 1) (fun r => (g r - g (r + 1)) * sumRange r (fun j => sumRange r (fun l => M j l))) =
        sumRange k (fun r => (g r - g (r + 1)) * sumRange r (fun j => sumRange r (fun l => M j l))) +
        (g k - g (k + 1)) * sumRange k (fun j => sumRange k (fun l => M j l)) := rfl
    have hR : sumRange (k + 1) (fun j => sumRange (k + 1) (fun l => (g (max j l + 1) - g (k + 1)) * M j l)) =
        sumRange k (fun j =>
          sumRange k (fun l => (g (max j l + 1) - g (k + 1)) * M j l) +
          (g (max j k + 1) - g (k + 1)) * M j k) +
        (sumRange k (fun l => (g (max k l + 1) - g (k + 1)) * M k l) +
          (g (max k k + 1) - g (k + 1)) * M k k) := rfl
    rw [hL, hR, ih]
    have hzero1 : ∀ j, j < k → (g (max j k + 1) - g (k + 1)) * M j k = 0 := by
      intro j hj; rw [Nat.max_eq_right (by omega)]; grind
    have hzero2 : sumRange k (fun l => (g (max k l + 1) - g (k + 1)) * M k l) = 0 := by
      have h0 : ∀ n : Nat, sumRange n (fun _ => (0 : Rat)) = 0 := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm => simp [sumRange, ihm]; grind
      rw [← h0 k]
      apply sumRange_congr; intro l hl
      rw [Nat.max_eq_left (by omega)]; grind
    have hzero3 : (g (max k k + 1) - g (k + 1)) * M k k = 0 := by
      rw [Nat.max_self]; grind
    have hrow : sumRange k (fun j =>
          sumRange k (fun l => (g (max j l + 1) - g (k + 1)) * M j l) +
          (g (max j k + 1) - g (k + 1)) * M j k) =
        sumRange k (fun j => sumRange k (fun l => (g (max j l + 1) - g (k + 1)) * M j l)) := by
      apply sumRange_congr; intro j hj
      rw [hzero1 j hj]; grind
    rw [hrow, hzero2, hzero3]
    have hcomb : sumRange k (fun j => sumRange k (fun l => (g (max j l + 1) - g k) * M j l)) +
        (g k - g (k + 1)) * sumRange k (fun j => sumRange k (fun l => M j l)) =
        sumRange k (fun j => sumRange k (fun l => (g (max j l + 1) - g (k + 1)) * M j l)) := by
      rw [← sumRange_scale, ← sumRange_add]
      apply sumRange_congr; intro j _
      rw [← sumRange_scale, ← sumRange_add]
      apply sumRange_congr; intro l _
      grind
    rw [hcomb]; grind

/-- Exact `intRect` congruence under pointwise `eval2` equality. -/
theorem intRect_congr (P Q : Poly2) (a b c d : Rat)
    (h : ∀ s t : Rat, Poly2.eval2 P s t = Poly2.eval2 Q s t) :
    Poly2.intRect P a b c d = Poly2.intRect Q a b c d := by
  rw [Poly2.intRect_eq_intTrap, Poly2.intRect_eq_intTrap]
  unfold Poly2.intTrap
  apply Poly.int_congr; intro s
  rw [Poly2.eval_innerPoly, Poly2.eval_innerPoly]
  apply Poly.int_congr; intro t
  rw [Poly2.eval_sliceS, Poly2.eval_sliceS, h s t]

/-- Reduced `(1, 1)` kernel on grid shell `m`: `K_{11}(s, t) - 2 g(α_m) P_1(s) P_1(t)`. -/
def H11_tilde (K m : Nat) : Poly2 :=
  Poly2.sub2 (K_poly2 0 0) (Poly2.scale2 (2 * gPrefix (alphaGrid K m)) [(P1_global, P1_global)])

theorem eval2_H11_tilde (K m : Nat) (s t : Rat) :
    Poly2.eval2 (H11_tilde K m) s t =
      Poly2.eval2 (K_poly2 0 0) s t -
        2 * gPrefix (alphaGrid K m) * eval P1_global s * eval P1_global t := by
  unfold H11_tilde
  rw [Poly2.eval2_sub2, Poly2.eval2_scale2]
  simp only [Poly2.eval2]; grind

theorem H11_tilde_le_M11 {K m : Nat} (hK : 0 < K) (hm : m ≤ K) {s t : Rat}
    (hs0 : alphaGrid K m ≤ s) (hs1 : s ≤ L1)
    (ht0 : 0 ≤ t) (hts : t ≤ s) :
    Poly2.eval2 (H11_tilde K m) s t ≤ Poly2.eval2 M11_poly2 s t := by
  rw [eval2_H11_tilde, eval2_K_poly2, eval2_M11_poly2]
  change 2 * (eval w1_global s * (1 - s) * eval P1_global t -
              eval P1_global s * (eval w1_global t * t)) -
         2 * gPrefix (alphaGrid K m) * eval P1_global s * eval P1_global t ≤ _
  have ha0 : 0 ≤ alphaGrid K m := (alphaGrid_bounds hK hm).1
  have hs_ge0 : 0 ≤ s := by grind
  have ht1 : t ≤ L1 := by grind
  have h1hi := w1_global_upper hs_ge0 hs1
  have hPs := P1_global_pos hs_ge0 hs1
  have hPt := P1_global_pos ht0 ht1
  have hg := gPrefix_anti ha0 hs0 hs1
  have h1 : eval w1_global s * (1 - s) * eval P1_global t ≤
      GAMMA_0 * eval P1_global s * eval P1_global t := by
    have := Rat.mul_nonneg (show 0 ≤ GAMMA_0 * eval P1_global s - eval w1_global s * (1 - s) by grind) (by grind : 0 ≤ eval P1_global t)
    grind
  have h2 : gPrefix s * eval P1_global s * eval P1_global t ≤
      gPrefix (alphaGrid K m) * eval P1_global s * eval P1_global t := by
    have := Rat.mul_nonneg (show 0 ≤ gPrefix (alphaGrid K m) - gPrefix s by grind)
      (Rat.mul_nonneg (by grind : 0 ≤ eval P1_global s) (by grind : 0 ≤ eval P1_global t))
    grind
  have hgs : gPrefix s * eval P1_global s = GAMMA_0 * eval P1_global s - s * eval w1_global s := by
    unfold gPrefix
    have hPne : eval P1_global s ≠ 0 := by grind
    grind
  have hgs' : gPrefix s * eval P1_global s * eval P1_global t =
      (GAMMA_0 * eval P1_global s - s * eval w1_global s) * eval P1_global t := by
    rw [hgs]
  rw [hgs'] at h2
  grind

theorem H11_tilde_nonpos_above {K m : Nat} (hK : 0 < K) (hm : m ≤ K) {s t : Rat}
    (hs0 : 0 ≤ s) (hst : s ≤ t)
    (ht_lo : alphaGrid K m ≤ t) (ht1 : t ≤ L1) :
    Poly2.eval2 (H11_tilde K m) s t ≤ 0 := by
  rw [eval2_H11_tilde, eval2_K_poly2]
  change 2 * (eval w1_global s * (1 - s) * eval P1_global t -
              eval P1_global s * (eval w1_global t * t)) -
         2 * gPrefix (alphaGrid K m) * eval P1_global s * eval P1_global t ≤ 0
  have ha0 : 0 ≤ alphaGrid K m := (alphaGrid_bounds hK hm).1
  have hs1 : s ≤ L1 := by grind
  have ht0 : 0 ≤ t := by grind
  have h1hi := w1_global_upper hs0 hs1
  have hPs := P1_global_pos hs0 hs1
  have hPt := P1_global_pos ht0 ht1
  have hg := gPrefix_anti ha0 ht_lo ht1
  have h1 : eval w1_global s * (1 - s) * eval P1_global t ≤
      GAMMA_0 * eval P1_global s * eval P1_global t := by
    have := Rat.mul_nonneg (show 0 ≤ GAMMA_0 * eval P1_global s - eval w1_global s * (1 - s) by grind) (by grind : 0 ≤ eval P1_global t)
    grind
  have h2 : gPrefix t * eval P1_global t * eval P1_global s ≤
      gPrefix (alphaGrid K m) * eval P1_global t * eval P1_global s := by
    have := Rat.mul_nonneg (show 0 ≤ gPrefix (alphaGrid K m) - gPrefix t by grind)
      (Rat.mul_nonneg (by grind : 0 ≤ eval P1_global t) (by grind : 0 ≤ eval P1_global s))
    grind
  have hgt : gPrefix t * eval P1_global t = GAMMA_0 * eval P1_global t - t * eval w1_global t := by
    unfold gPrefix
    have hPne : eval P1_global t ≠ 0 := by grind
    grind
  have hgt' : gPrefix t * eval P1_global t * eval P1_global s =
      (GAMMA_0 * eval P1_global t - t * eval w1_global t) * eval P1_global s := by
    rw [hgt]
  rw [hgt'] at h2
  grind

/-- **Master Bilinear Kernel Bound** (unconditional, zero external certificate):
For ANY `K > 0`, ANY piecewise-affine trajectory refined at `{1/2, 7/8}` and `{k/(2K)}`,
and ANY bilinear payoff `B(s, t) ∈ [0, 1]` on every cell pair, the total 9-region kernel integral
minus the discrete `K`-grid prefix quadratic integral is bounded by `I_ub_cert + (Y_upper K - Y_disc K)`. -/
theorem master_bilinear_kernel_bound {α : Type}
    (K : Nat) (hK : 0 < K)
    (lo hi : α → Rat)
    (b1 : Nat → List α) (s2 s3 : List α)
    (hb1 : ∀ j, j < K → Covers lo hi (alphaGrid K j) (b1 j) (alphaGrid K (j + 1)))
    (hs2 : Covers lo hi L1 s2 T1_KNOT)
    (hs3 : Covers lo hi T1_KNOT s3 1)
    (B : α → α → Poly2)
    (hB : ∀ x ∈ rangeList K b1 ++ s2 ++ s3,
          ∀ y ∈ rangeList K b1 ++ s2 ++ s3,
          ∀ s t, lo x ≤ s → s ≤ hi x → lo y ≤ t → t ≤ hi y →
            0 ≤ Poly2.eval2 (B x y) s t ∧ Poly2.eval2 (B x y) s t ≤ 1) :
    let flat1 := rangeList K b1
    let cellInt (p q : Fin 3) (x y : α) : Rat :=
      Poly2.intRect (Poly2.mul2 (K_poly2 p q) (B x y)) (lo x) (hi x) (lo y) (hi y)
    let prefixQuad : Rat :=
      sumRange K (fun k =>
        2 * (gPrefix (alphaGrid K k) - gPrefix (alphaGrid K (k + 1))) *
          sum2 (rangeList k b1) (rangeList k b1) (fun x y =>
            Poly2.intRect (Poly2.mul2 [(P1_global, P1_global)] (B x y)) (lo x) (hi x) (lo y) (hi y)))
    let totalKernel : Rat :=
      sum2 flat1 flat1 (cellInt 0 0) + sum2 flat1 s2 (cellInt 0 1) + sum2 flat1 s3 (cellInt 0 2) +
      sum2 s2 flat1 (cellInt 1 0) + sum2 s2 s2 (cellInt 1 1) + sum2 s2 s3 (cellInt 1 2) +
      sum2 s3 flat1 (cellInt 2 0) + sum2 s3 s2 (cellInt 2 1) + sum2 s3 s3 (cellInt 2 2)
    totalKernel - prefixQuad ≤ I_ub_cert + (Y_upper K - Y_disc K) := by
  intro flat1 cellInt prefixQuad totalKernel
  have hflat1 : Covers lo hi 0 flat1 L1 := by
    have h := covers_rangeList_alpha b1 hb1 K (Nat.le_refl K)
    rw [alphaGrid_top hK] at h; exact h
  have hmem1 : ∀ x ∈ flat1, x ∈ flat1 ++ s2 ++ s3 := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  have hmem2 : ∀ x ∈ s2, x ∈ flat1 ++ s2 ++ s3 := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  have hmem3 : ∀ x ∈ s3, x ∈ flat1 ++ s2 ++ s3 := fun x hx =>
    List.mem_append_right _ hx
  -- 1. All 6 right-half blocks (`q ∈ {1, 2}`) are ≤ 0.
  have hright : ∀ (p q : Fin 3) (xs ys : List α),
      (q = 1 ∨ q = 2) →
      Covers lo hi (pieceLo p) xs (pieceHi p) →
      Covers lo hi (pieceLo q) ys (pieceHi q) →
      (∀ x ∈ xs, x ∈ flat1 ++ s2 ++ s3) →
      (∀ y ∈ ys, y ∈ flat1 ++ s2 ++ s3) →
      sum2 xs ys (cellInt p q) ≤ 0 := by
    intro p q xs ys hq hxs hys hmx hmy
    apply sum2_nonpos; intro x hx y hy
    have hbx := hxs.mem_bounds x hx
    have hby := hys.mem_bounds y hy
    exact Poly2.intRect_mul2_nonpos (K_poly2 p q) (B x y) (lo x) (hi x) (lo y) (hi y)
      hbx.2.1 hby.2.1
      (fun s t hs0 hs1 ht0 ht1 =>
        K_poly2_nonpos_right p q (by rcases hq with rfl | rfl <;> decide) (by grind) (by grind) (by grind) (by grind))
      (fun s t hs0 hs1 ht0 ht1 =>
        (hB x (hmx x hx) y (hmy y hy) s t hs0 hs1 ht0 ht1).1)
  have h01 : sum2 flat1 s2 (cellInt 0 1) ≤ 0 := hright 0 1 flat1 s2 (Or.inl rfl) hflat1 hs2 hmem1 hmem2
  have h02 : sum2 flat1 s3 (cellInt 0 2) ≤ 0 := hright 0 2 flat1 s3 (Or.inr rfl) hflat1 hs3 hmem1 hmem3
  have h11_r : sum2 s2 s2 (cellInt 1 1) ≤ 0 := hright 1 1 s2 s2 (Or.inl rfl) hs2 hs2 hmem2 hmem2
  have h12 : sum2 s2 s3 (cellInt 1 2) ≤ 0 := hright 1 2 s2 s3 (Or.inr rfl) hs2 hs3 hmem2 hmem3
  have h21_r : sum2 s3 s2 (cellInt 2 1) ≤ 0 := hright 2 1 s3 s2 (Or.inl rfl) hs3 hs2 hmem3 hmem2
  have h22 : sum2 s3 s3 (cellInt 2 2) ≤ 0 := hright 2 2 s3 s3 (Or.inr rfl) hs3 hs3 hmem3 hmem3
  -- 2. Region `(3, 1)` (`s3 × flat1`): bounded by `I31_cert`.
  have h31 : sum2 s3 flat1 (cellInt 2 0) ≤ I31_cert := by
    have hstep : sum2 s3 flat1 (cellInt 2 0) ≤
        sum2 s3 flat1 (fun x y => Poly2.intBelowConst M31_poly2 T_HI (lo x) (hi x) (lo y) (hi y)) := by
      apply sum2_le; intro x hx y hy
      have hbx := hs3.mem_bounds x hx
      have hby := hflat1.mem_bounds y hy
      exact Poly2.intRect_mul2_le_belowConst (K_poly2 2 0) M31_poly2 (B x y) T_HI
        (lo x) (hi x) (lo y) (hi y) hbx.2.1 hby.2.1
        (fun s t hs0 hs1 ht0 ht1 htle => K31_le_M31 (by grind) (by grind) (by grind) (by grind))
        (fun s t hs0 hs1 ht0 ht1 htle => M31_nonneg (by grind) (by grind) (by grind) htle)
        (fun s t hs0 hs1 ht0 ht1 htge => K31_nonpos_above (by grind) (by grind) htge (by grind))
        (fun s t hs0 hs1 ht0 ht1 => hB x (hmem3 x hx) y (hmem1 y hy) s t hs0 hs1 ht0 ht1)
    have htel := hs3.sum2_telescope hflat1
      (fun a b c d => Poly2.intBelowConst M31_poly2 T_HI a b c d)
      (fun a c d _ => by unfold Poly2.intBelowConst; exact Poly2.intRect_self_x _ a _ _)
      (fun a b c _ => by
        unfold Poly2.intBelowConst Poly2.clamp
        have : min c (max c T_HI) = c := by grind
        rw [this]; exact Poly2.intRect_self_y _ a b c)
      (fun a m b c d _ _ _ => Poly2.intBelowConst_split_x M31_poly2 T_HI a m b c d)
      (fun a b c m d _ hcm hmd => Poly2.intBelowConst_split_y M31_poly2 T_HI a b c m d hcm hmd)
    rw [htel, intBelowConst_M31_eq] at hstep
    exact hstep
  -- 3. Region `(2, 1)` (`s2 × flat1`): bounded by `I21_main_cert + I21_sliver_cert`.
  have h21 : sum2 s2 flat1 (cellInt 1 0) ≤ I21_main_cert + I21_sliver_cert := by
    have hδ0 : 1 ≤ 1 + delta0_cert := by have := delta0_bounds.1; grind
    have hstep : sum2 s2 flat1 (cellInt 1 0) ≤
        sum2 s2 flat1 (fun x y =>
          Poly2.intBelowAntiDiag (K_poly2 1 0) 1 (lo x) (hi x) (lo y) (hi y) +
          (Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) (1 + delta0_cert) (lo x) (hi x) (lo y) (hi y) -
           Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) 1 (lo x) (hi x) (lo y) (hi y))) := by
      apply sum2_le; intro x hx y hy
      have hbx := hs2.mem_bounds x hx
      have hby := hflat1.mem_bounds y hy
      exact Poly2.intRect_mul2_le_antiDiag_band (K_poly2 1 0) (K_poly2 1 0) (Poly2.const2 C_sliv)
        (B x y) 1 (1 + delta0_cert) (lo x) (hi x) (lo y) (hi y) hδ0 hbx.2.1 hby.2.1
        (fun s t _ _ _ _ _ => Rat.le_refl)
        (fun s t hs0 hs1 ht0 ht1 hsum => K21_nonneg_main (by grind) (by grind) (by grind) (by grind) (by grind))
        (fun s t hs0 hs1 ht0 ht1 hts _ => by
          rw [Poly2.eval2_const2]
          exact K21_le_sliv (by grind) (by grind) (by grind) (by grind) hts)
        (fun s t _ _ _ _ _ _ => by
          rw [Poly2.eval2_const2]; have := C_sliv_pos; grind)
        (fun s t hs0 hs1 ht0 ht1 hsum => K21_nonpos_above (by grind) (by grind) (by grind) (by grind) (by grind))
        (fun s t hs0 hs1 ht0 ht1 => hB x (hmem2 x hx) y (hmem1 y hy) s t hs0 hs1 ht0 ht1)
    rw [sum2_add, sum2_sub] at hstep
    have hmin : ∀ (a v : Rat), min a (max a v) = a := fun a v => by grind
    have htel_main := hs2.sum2_telescope hflat1
      (fun a b c d => Poly2.intBelowAntiDiag (K_poly2 1 0) 1 a b c d)
      (fun a c d _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [hmin, hmin, Poly2.intRect_self_x, Poly2.intTrap_self_x]; grind)
      (fun a b c _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [Poly2.intRect_self_y, Poly2.intTrap_self_x]; grind)
      (fun a m b c d ham hmb hcd => Poly2.intBelowAntiDiag_split_x (K_poly2 1 0) 1 a m b c d ham hmb hcd)
      (fun a b c m d _ _ _ => Poly2.intBelowAntiDiag_split_y (K_poly2 1 0) 1 a b c m d)
    have htel_s1 := hs2.sum2_telescope hflat1
      (fun a b c d => Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) (1 + delta0_cert) a b c d)
      (fun a c d _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [hmin, hmin, Poly2.intRect_self_x, Poly2.intTrap_self_x]; grind)
      (fun a b c _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [Poly2.intRect_self_y, Poly2.intTrap_self_x]; grind)
      (fun a m b c d ham hmb hcd => Poly2.intBelowAntiDiag_split_x (Poly2.const2 C_sliv) (1 + delta0_cert) a m b c d ham hmb hcd)
      (fun a b c m d _ _ _ => Poly2.intBelowAntiDiag_split_y (Poly2.const2 C_sliv) (1 + delta0_cert) a b c m d)
    have htel_s0 := hs2.sum2_telescope hflat1
      (fun a b c d => Poly2.intBelowAntiDiag (Poly2.const2 C_sliv) 1 a b c d)
      (fun a c d _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [hmin, hmin, Poly2.intRect_self_x, Poly2.intTrap_self_x]; grind)
      (fun a b c _ => by unfold Poly2.intBelowAntiDiag Poly2.clamp; rw [Poly2.intRect_self_y, Poly2.intTrap_self_x]; grind)
      (fun a m b c d ham hmb hcd => Poly2.intBelowAntiDiag_split_x (Poly2.const2 C_sliv) 1 a m b c d ham hmb hcd)
      (fun a b c m d _ _ _ => Poly2.intBelowAntiDiag_split_y (Poly2.const2 C_sliv) 1 a b c m d)
    rw [htel_main, htel_s1, htel_s0, intBelowAntiDiag_K21_eq] at hstep
    have hsliv := intBand_sliver_le
    grind
  -- 4. Region `(1, 1)` minus prefix quadratic: bounded by `I11_cert + (Y_upper K - Y_disc K)`.
  have h11 : sum2 flat1 flat1 (cellInt 0 0) - prefixQuad ≤ I11_cert + (Y_upper K - Y_disc K) := by
    let P1B (x y : α) : Rat :=
      Poly2.intRect (Poly2.mul2 [(P1_global, P1_global)] (B x y)) (lo x) (hi x) (lo y) (hi y)
    let M (j l : Nat) : Rat := sum2 (b1 j) (b1 l) P1B
    have hflat_sum : sum2 flat1 flat1 (cellInt 0 0) =
        sumRange K (fun j => sumRange K (fun l => sum2 (b1 j) (b1 l) (cellInt 0 0))) :=
      sum2_rangeList K b1 (cellInt 0 0)
    have hpref_eq : prefixQuad =
        sumRange K (fun j => sumRange K (fun l =>
          2 * gPrefix (alphaGrid K (max j l + 1)) * M j l)) := by
      have h1 : prefixQuad = sumRange K (fun k =>
          (2 * gPrefix (alphaGrid K k) - 2 * gPrefix (alphaGrid K (k + 1))) *
            sumRange k (fun j => sumRange k (fun l => M j l))) := by
        apply sumRange_congr; intro k _
        have h2 := sum2_rangeList k b1 P1B
        dsimp only [M, P1B] at h2 ⊢
        rw [h2]; grind
      rw [h1]
      have hsw := sumRange_prefix_swap K (fun r => 2 * gPrefix (alphaGrid K r)) M
      rw [hsw]
      apply sumRange_congr; intro j _
      apply sumRange_congr; intro l _
      rw [alphaGrid_top hK, gPrefix_half]; grind
    rw [hflat_sum, hpref_eq, ← sumRange_sub]
    have hdiff_eq : sumRange K (fun j =>
          sumRange K (fun l => sum2 (b1 j) (b1 l) (cellInt 0 0)) -
          sumRange K (fun l => 2 * gPrefix (alphaGrid K (max j l + 1)) * M j l)) =
        sumRange K (fun j => sumRange K (fun l =>
          sum2 (b1 j) (b1 l) (fun x y =>
            Poly2.intRect (Poly2.mul2 (H11_tilde K (max j l)) (B x y)) (lo x) (hi x) (lo y) (hi y) +
            2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) * P1B x y))) := by
      apply sumRange_congr; intro j _
      rw [← sumRange_sub]
      apply sumRange_congr; intro l _
      dsimp only [M]
      rw [← sum2_scale, ← sum2_sub]
      apply sum2_congr; intro x _ y _
      have hcon : Poly2.intRect (Poly2.mul2 (K_poly2 0 0) (B x y)) (lo x) (hi x) (lo y) (hi y) =
          Poly2.intRect (Poly2.add2 (Poly2.mul2 (H11_tilde K (max j l)) (B x y))
            (Poly2.scale2 (2 * gPrefix (alphaGrid K (max j l)))
              (Poly2.mul2 [(P1_global, P1_global)] (B x y)))) (lo x) (hi x) (lo y) (hi y) := by
        apply intRect_congr; intro s t
        rw [Poly2.eval2_mul2, Poly2.eval2_add2, Poly2.eval2_mul2, Poly2.eval2_scale2,
            Poly2.eval2_mul2, eval2_H11_tilde]
        simp only [Poly2.eval2]; grind
      dsimp only [cellInt, P1B]
      rw [hcon, Poly2.intRect_add2, Poly2.intRect_scale2]
      grind
    rw [hdiff_eq]
    have hsplit_two : sumRange K (fun j => sumRange K (fun l =>
          sum2 (b1 j) (b1 l) (fun x y =>
            Poly2.intRect (Poly2.mul2 (H11_tilde K (max j l)) (B x y)) (lo x) (hi x) (lo y) (hi y) +
            2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) * P1B x y))) =
        sumRange K (fun j => sumRange K (fun l =>
          sum2 (b1 j) (b1 l) (fun x y =>
            Poly2.intRect (Poly2.mul2 (H11_tilde K (max j l)) (B x y)) (lo x) (hi x) (lo y) (hi y)))) +
        sumRange K (fun j => sumRange K (fun l =>
          2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) * M j l)) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro j _
      rw [← sumRange_add]
      apply sumRange_congr; intro l _
      rw [sum2_add, sum2_scale]
    rw [hsplit_two]
    -- Part 4a: `H11_tilde` sum ≤ `I11_cert`
    have h4a : sumRange K (fun j => sumRange K (fun l =>
          sum2 (b1 j) (b1 l) (fun x y =>
            Poly2.intRect (Poly2.mul2 (H11_tilde K (max j l)) (B x y)) (lo x) (hi x) (lo y) (hi y)))) ≤
        I11_cert := by
      have hcell_le : sumRange K (fun j => sumRange K (fun l =>
            sum2 (b1 j) (b1 l) (fun x y =>
              Poly2.intRect (Poly2.mul2 (H11_tilde K (max j l)) (B x y)) (lo x) (hi x) (lo y) (hi y)))) ≤
          sumRange K (fun j => sumRange K (fun l =>
            sum2 (b1 j) (b1 l) (fun x y => Poly2.intBelowDiag M11_poly2 (lo x) (hi x) (lo y) (hi y)))) := by
        apply sumRange_le; intro j hj
        apply sumRange_le; intro l hl
        apply sum2_le; intro x hx y hy
        have hbx := (hb1 j hj).mem_bounds x hx
        have hby := (hb1 l hl).mem_bounds y hy
        have hmx : x ∈ flat1 := mem_rangeList.mpr ⟨j, hj, hx⟩
        have hmy : y ∈ flat1 := mem_rangeList.mpr ⟨l, hl, hy⟩
        have hmj : alphaGrid K j ≤ alphaGrid K (max j l) := alphaGrid_mono hK (Nat.le_max_left j l)
        have hml : alphaGrid K l ≤ alphaGrid K (max j l) := alphaGrid_mono hK (Nat.le_max_right j l)
        have hja0 : 0 ≤ alphaGrid K j := (alphaGrid_bounds hK (by omega)).1
        have hja1 : alphaGrid K (j + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
        have hla0 : 0 ≤ alphaGrid K l := (alphaGrid_bounds hK (by omega)).1
        have hla1 : alphaGrid K (l + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
        exact Poly2.intRect_mul2_le_belowDiag (H11_tilde K (max j l)) M11_poly2 (B x y)
          (lo x) (hi x) (lo y) (hi y) hbx.2.1 hby.2.1
          (fun s t hs0 hs1 ht0 ht1 hts => by
            have hams : alphaGrid K (max j l) ≤ s := by
              by_cases hjl : j ≤ l
              · rw [Nat.max_eq_right hjl]; grind
              · rw [Nat.max_eq_left (by omega)]; grind
            exact H11_tilde_le_M11 hK (by omega) hams (by grind) (by grind) hts)
          (fun s t hs0 hs1 ht0 ht1 hts => M11_nonneg (by grind) hts (by grind))
          (fun s t hs0 hs1 ht0 ht1 hst => by
            have hamt : alphaGrid K (max j l) ≤ t := by
              by_cases hjl : j ≤ l
              · rw [Nat.max_eq_right hjl]; grind
              · rw [Nat.max_eq_left (by omega)]; grind
            exact H11_tilde_nonpos_above hK (by omega) (by grind) hst hamt (by grind))
          (fun s t hs0 hs1 ht0 ht1 => hB x (hmem1 x hmx) y (hmem1 y hmy) s t hs0 hs1 ht0 ht1)
      rw [← sum2_rangeList K b1 (fun x y => Poly2.intBelowDiag M11_poly2 (lo x) (hi x) (lo y) (hi y))] at hcell_le
      have hmin : ∀ (a v : Rat), min a (max a v) = a := fun a v => by grind
      have htel := hflat1.sum2_telescope hflat1
        (fun a b c d => Poly2.intBelowDiag M11_poly2 a b c d)
        (fun a c d _ => by unfold Poly2.intBelowDiag Poly2.clamp; rw [hmin, hmin, Poly2.intTrap_self_x, Poly2.intRect_self_x]; grind)
        (fun a b c _ => by unfold Poly2.intBelowDiag Poly2.clamp; rw [Poly2.intTrap_self_x, Poly2.intRect_self_y]; grind)
        (fun a m b c d ham hmb hcd => Poly2.intBelowDiag_split_x M11_poly2 a m b c d ham hmb hcd)
        (fun a b c m d _ _ _ => Poly2.intBelowDiag_split_y M11_poly2 a b c m d)
      rw [htel, intBelowDiag_M11_eq] at hcell_le
      exact hcell_le
    -- Part 4b: Shell sum ≤ `Y_upper K - Y_disc K`
    have h4b : sumRange K (fun j => sumRange K (fun l =>
          2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) * M j l)) ≤
        Y_upper K - Y_disc K := by
      let dZ (j : Nat) : Rat := Z1_val (alphaGrid K (j + 1)) - Z1_val (alphaGrid K j)
      have hM_le : ∀ j, j < K → ∀ l, l < K → M j l ≤ dZ j * dZ l := by
        intro j hj l hl
        have hstep : M j l ≤ sum2 (b1 j) (b1 l) (fun x y =>
            int P1_global (lo x) (hi x) * int P1_global (lo y) (hi y)) := by
          apply sum2_le; intro x hx y hy
          have hbx := (hb1 j hj).mem_bounds x hx
          have hby := (hb1 l hl).mem_bounds y hy
          have hmx : x ∈ flat1 := mem_rangeList.mpr ⟨j, hj, hx⟩
          have hmy : y ∈ flat1 := mem_rangeList.mpr ⟨l, hl, hy⟩
          have hja0 : 0 ≤ alphaGrid K j := (alphaGrid_bounds hK (by omega)).1
          have hja1 : alphaGrid K (j + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
          have hla0 : 0 ≤ alphaGrid K l := (alphaGrid_bounds hK (by omega)).1
          have hla1 : alphaGrid K (l + 1) ≤ L1 := (alphaGrid_bounds hK (by omega)).2
          have hmaj := Poly2.intRect_mul2_le_majorant [(P1_global, P1_global)] [(P1_global, P1_global)]
            (B x y) (lo x) (hi x) (lo y) (hi y) hbx.2.1 hby.2.1
            (fun _ _ _ _ _ _ => Rat.le_refl)
            (fun s t hs0 hs1 ht0 ht1 => by
              simp only [Poly2.eval2]
              have hPs := P1_global_pos (t := s) (by grind) (by grind)
              have hPt := P1_global_pos (t := t) (by grind) (by grind)
              have := Rat.mul_nonneg (by grind : 0 ≤ eval P1_global s) (by grind : 0 ≤ eval P1_global t)
              grind)
            (fun s t hs0 hs1 ht0 ht1 => hB x (hmem1 x hmx) y (hmem1 y hmy) s t hs0 hs1 ht0 ht1)
          dsimp only [P1B]
          simp only [Poly2.intRect] at hmaj
          grind
        have htel := (hb1 j hj).sum2_telescope (hb1 l hl)
          (fun a b c d => int P1_global a b * int P1_global c d)
          (fun a c d _ => by rw [int_self]; grind)
          (fun a b c _ => by rw [int_self]; grind)
          (fun a m b c d _ _ _ => by rw [← int_split P1_global a m b]; grind)
          (fun a b c m d _ _ _ => by rw [← int_split P1_global c m d]; grind)
        rw [htel] at hstep
        have hdZ_eq : ∀ r, int P1_global (alphaGrid K r) (alphaGrid K (r + 1)) = dZ r := by
          intro r; dsimp only [dZ]; unfold Z1_val
          have := int_split P1_global 0 (alphaGrid K r) (alphaGrid K (r + 1)); grind
        rw [hdZ_eq j, hdZ_eq l] at hstep
        exact hstep
      have hsum_le : sumRange K (fun j => sumRange K (fun l =>
            2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) * M j l)) ≤
          sumRange K (fun j => sumRange K (fun l =>
            (2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1)))) * dZ j * dZ l)) := by
        apply sumRange_le; intro j hj
        apply sumRange_le; intro l hl
        have hdg : 0 ≤ 2 * (gPrefix (alphaGrid K (max j l)) - gPrefix (alphaGrid K (max j l + 1))) := by
          have hab := alphaGrid_mono (K := K) hK (i := max j l) (j := max j l + 1) (by omega)
          have ha0 := (alphaGrid_bounds hK (k := max j l) (by omega)).1
          have hb1 := (alphaGrid_bounds hK (k := max j l + 1) (by omega)).2
          have := gPrefix_anti ha0 hab hb1; grind
        have hml := hM_le j hj l hl
        have := Rat.mul_nonneg hdg (show 0 ≤ dZ j * dZ l - M j l by grind)
        grind
      rw [sum_max_shell K (fun m => 2 * (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1)))) dZ] at hsum_le
      have hpartial : ∀ m, sumRange m dZ = Z1_val (alphaGrid K m) := by
        intro m
        have ht := sumRange_telescope m (fun r => Z1_val (alphaGrid K r))
        dsimp only [dZ]
        rw [ht, alphaGrid_zero, Z1_val_zero]; grind
      have hrhs : sumRange K (fun m =>
            2 * (gPrefix (alphaGrid K m) - gPrefix (alphaGrid K (m + 1))) *
              (sumRange (m + 1) dZ * sumRange (m + 1) dZ - sumRange m dZ * sumRange m dZ)) =
          Y_upper K - Y_disc K := by
        rw [Y_upper_sub_Y_disc hK]
        apply sumRange_congr; intro m _
        rw [hpartial (m + 1), hpartial m]; grind
      rw [hrhs] at hsum_le
      exact hsum_le
    grind
  -- Combine all 9 regions!
  unfold I_ub_cert
  grind

end PolyProfileCert
end SymmetricNash
