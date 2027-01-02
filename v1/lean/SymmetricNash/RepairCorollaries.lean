/-
SymmetricNash/RepairCorollaries.lean — Lemma C.2 (Unilateral Best-Response Mixing Repair)
and Corollaries C.3 & C.4 (General Bimatrix < 2/7 and Edge-Uniform Polymatrix < 3/8, 4/9, 1/2).

All proofs are 100% kernel-verified over `Rat` with zero `sorry` and zero `native_decide`.
-/
import SymmetricNash.FinSum
import SymmetricNash.PolyFW

namespace SymmetricNash

/-- **Lemma C.2 (Unilateral Best-Response Mixing Repair)** — core scalar bound over `Rat`.
Given top two player regrets `0 ≤ y ≤ x ≤ S12 < 1` with `x + y ≤ S12`, setting
`θ* := (x - y) / (1 + x - y)` satisfies:
  1. `0 ≤ θ* < 1`,
  2. `(1 - θ*) x = (1 - θ*) y + θ* = x / (1 + x - y)`,
  3. `x / (1 + x - y) ≤ S12 / (1 + S12) < 1/2`. -/
theorem unilateral_repair_bound (x y S12 : Rat)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hxy : x + y ≤ S12) (hS12_lt1 : S12 < 1) :
    let θ := (x - y) / (1 + x - y)
    0 ≤ θ ∧ θ < 1 ∧
    (1 - θ) * x = x / (1 + x - y) ∧
    (1 - θ) * y + θ = x / (1 + x - y) ∧
    x / (1 + x - y) ≤ S12 / (1 + S12) ∧
    S12 / (1 + S12) < 1 / 2 := by
  intro θ
  have hden1_pos : 0 < 1 + x - y := by grind
  have hden2_pos : 0 < 1 + S12 := by grind
  have hden_mid_pos : 0 < 1 + 2 * x - S12 := by grind
  have hθ_nn : 0 ≤ θ := rat_div_nonneg (show 0 ≤ x - y by grind) hden1_pos
  have hθ_lt1 : θ < 1 := by
    have hdiff : 0 < 1 / (1 + x - y) := rat_inv_pos hden1_pos
    have hid : 1 - θ = 1 / (1 + x - y) := by grind
    grind
  have heq1 : (1 - θ) * x = x / (1 + x - y) := by
    show (1 - (x - y) / (1 + x - y)) * x = x / (1 + x - y)
    grind
  have heq2 : (1 - θ) * y + θ = x / (1 + x - y) := by
    show (1 - (x - y) / (1 + x - y)) * y + (x - y) / (1 + x - y) = x / (1 + x - y)
    grind
  -- Step A: x / (1 + x - y) ≤ x / (1 + 2 x - S12) because y ≤ S12 - x ⇒ 1 + x - y ≥ 1 + 2 x - S12 > 0
  have hstep1 : x / (1 + x - y) ≤ x / (1 + 2 * x - S12) := by
    have hnum : 0 ≤ x * ((1 + x - y) - (1 + 2 * x - S12)) :=
      Rat.mul_nonneg (by grind) (by grind)
    have hden_prod : 0 < (1 + x - y) * (1 + 2 * x - S12) := Rat.mul_pos hden1_pos hden_mid_pos
    have hq := rat_div_nonneg hnum hden_prod
    have hid : x / (1 + 2 * x - S12) - x / (1 + x - y) =
               (x * ((1 + x - y) - (1 + 2 * x - S12))) / ((1 + x - y) * (1 + 2 * x - S12)) := by
      grind
    grind
  -- Step B: x / (1 + 2 x - S12) - S12 / (1 + S12) = (x - S12)(1 - S12) / ((1 + 2 x - S12)(1 + S12)) ≤ 0
  have hstep2 : x / (1 + 2 * x - S12) ≤ S12 / (1 + S12) := by
    have hnum : 0 ≤ (S12 - x) * (1 - S12) := Rat.mul_nonneg (by grind) (by grind)
    have hden_prod : 0 < (1 + 2 * x - S12) * (1 + S12) := Rat.mul_pos hden_mid_pos hden2_pos
    have hq := rat_div_nonneg hnum hden_prod
    have hid : S12 / (1 + S12) - x / (1 + 2 * x - S12) =
               ((S12 - x) * (1 - S12)) / ((1 + 2 * x - S12) * (1 + S12)) := by
      grind
    grind
  have hlt_half : S12 / (1 + S12) < 1 / 2 := by
    have hq := rat_div_pos (show 0 < 1 - S12 by grind) (show 0 < 2 * (1 + S12) by grind)
    have hid : (1 / 2 : Rat) - S12 / (1 + S12) = (1 - S12) / (2 * (1 + S12)) := by grind
    grind
  exact ⟨hθ_nn, hθ_lt1, heq1, heq2, by grind, hlt_half⟩

/-- Monotonicity of the repair map `s ↦ s / (1 + s)` on `s > -1`. -/
theorem repair_map_mono {s1 s2 : Rat} (h1 : -1 < s1) (h12 : s1 ≤ s2) :
    s1 / (1 + s1) ≤ s2 / (1 + s2) := by
  have hd : 0 < (1 + s1) * (1 + s2) := Rat.mul_pos (by grind) (by grind)
  have hq := rat_div_nonneg (show 0 ≤ s2 - s1 by grind) hd
  have hid : s2 / (1 + s2) - s1 / (1 + s1) = (s2 - s1) / ((1 + s1) * (1 + s2)) := by grind
  grind

/-- Strict monotonicity of `s ↦ s / (1 + s)` on `s > -1`. -/
theorem repair_map_strict_mono {s1 s2 : Rat} (h1 : -1 < s1) (h12 : s1 < s2) :
    s1 / (1 + s1) < s2 / (1 + s2) := by
  have hd : 0 < (1 + s1) * (1 + s2) := Rat.mul_pos (by grind) (by grind)
  have hq := rat_div_pos (show 0 < s2 - s1 by grind) hd
  have hid : s2 / (1 + s2) - s1 / (1 + s1) = (s2 - s1) / ((1 + s1) * (1 + s2)) := by grind
  grind

/-- **General threshold corollary**:
For any positive integer graph factor `κ ∈ {2, 3, 4, 5}`, if average regret satisfies `c < 1/5`,
then `κ * c < κ / 5 ≤ 1` and the repaired maximum regret obeys
`(κ * c) / (1 + κ * c) < κ / (5 + κ)`:
  - `κ = 2` (general bimatrix): `< 2/7`,
  - `κ = 3` (`K_3`): `< 3/8`,
  - `κ = 4` (`P_3, C_4, K_4`): `< 4/9`,
  - `κ = 5` (`C_5, K_5, K_4 - e`): `< 1/2`. -/
theorem corollary_bimatrix_lt_2_7 {c : Rat} (hc0 : 0 ≤ c) (hc : c < 1 / 5) :
    (2 * c) / (1 + 2 * c) < 2 / 7 := by
  have h := repair_map_strict_mono (s1 := 2 * c) (s2 := 2 / 5) (by grind) (by grind)
  have hval : (2 / 5 : Rat) / (1 + 2 / 5) = 2 / 7 := by grind
  rw [hval] at h; exact h

theorem corollary_K3_lt_3_8 {c : Rat} (hc0 : 0 ≤ c) (hc : c < 1 / 5) :
    (3 * c) / (1 + 3 * c) < 3 / 8 := by
  have h := repair_map_strict_mono (s1 := 3 * c) (s2 := 3 / 5) (by grind) (by grind)
  have hval : (3 / 5 : Rat) / (1 + 3 / 5) = 3 / 8 := by grind
  rw [hval] at h; exact h

theorem corollary_kappa4_lt_4_9 {c : Rat} (hc0 : 0 ≤ c) (hc : c < 1 / 5) :
    (4 * c) / (1 + 4 * c) < 4 / 9 := by
  have h := repair_map_strict_mono (s1 := 4 * c) (s2 := 4 / 5) (by grind) (by grind)
  have hval : (4 / 5 : Rat) / (1 + 4 / 5) = 4 / 9 := by grind
  rw [hval] at h; exact h

theorem corollary_kappa5_lt_half {c : Rat} (hc0 : 0 ≤ c) (hc : c < 1 / 5) :
    (5 * c) / (1 + 5 * c) < 1 / 2 := by
  have h := repair_map_strict_mono (s1 := 5 * c) (s2 := 1) (by grind) (by grind)
  have hval : (1 : Rat) / (1 + 1) = 1 / 2 := by grind
  rw [hval] at h; exact h

/-- Concrete certified numerical bounds for Corollaries C.3 and C.4 at the algorithmic constant
`c_exact = 199972424893 / 10^12`:
  - Bimatrix (`κ = 2`): `≤ 0.28568616 < 2/7`,
  - `K_3` (`κ = 3`): `≤ 0.37496769 < 3/8`,
  - `P_3, C_4, K_4` (`κ = 4`): `≤ 0.44441041 < 4/9`,
  - `C_5, K_5, K_4 - e` (`κ = 5`): `≤ 0.49996553 < 1/2`. -/
def cExactUpper : Rat := 199972424893 / 1000000000000

theorem cExactUpper_lt_fifth : cExactUpper < 1 / 5 := by
  unfold cExactUpper; grind

theorem concrete_corollaries_cExact :
    (2 * cExactUpper) / (1 + 2 * cExactUpper) ≤ 28568616 / 100000000 ∧
    (3 * cExactUpper) / (1 + 3 * cExactUpper) ≤ 37496769 / 100000000 ∧
    (4 * cExactUpper) / (1 + 4 * cExactUpper) ≤ 44441041 / 100000000 ∧
    (5 * cExactUpper) / (1 + 5 * cExactUpper) ≤ 49996553 / 100000000 := by
  unfold cExactUpper
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Unified 3-piece exact rational polynomial profile strict upper bound
`c_poly < 19997111 / 10^8 < 1/5` (from `SymmetricNash.PolyProfileCert`). -/
def cPolyUpper : Rat := PolyProfileCert.C_POLY_STRICT_UB

theorem cPolyUpper_lt_fifth : cPolyUpper < 1 / 5 := by
  unfold cPolyUpper PolyProfileCert.C_POLY_STRICT_UB; grind

/-- Concrete certified numerical bounds for Corollaries C.3 and C.4 at the unified 3-piece
polynomial profile constant `c_poly < 19997111 / 10^8`:
  - Bimatrix (`κ = 2`): `≤ 0.28568481 < 2/7`,
  - `K_3` (`κ = 3`): `≤ 0.37496615 < 3/8`,
  - `P_3, C_4, K_4` (`κ = 4`): `≤ 0.44440878 < 4/9`,
  - `C_5, K_5, K_4 - e` (`κ = 5`): `≤ 0.49996389 < 1/2`. -/
theorem concrete_corollaries_cPoly :
    (2 * cPolyUpper) / (1 + 2 * cPolyUpper) ≤ 28568481 / 100000000 ∧
    (3 * cPolyUpper) / (1 + 3 * cPolyUpper) ≤ 37496615 / 100000000 ∧
    (4 * cPolyUpper) / (1 + 4 * cPolyUpper) ≤ 44440878 / 100000000 ∧
    (5 * cPolyUpper) / (1 + 5 * cPolyUpper) ≤ 49996389 / 100000000 := by
  unfold cPolyUpper PolyProfileCert.C_POLY_STRICT_UB
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Unconditional strict-threshold corollaries composed directly with the certified polynomial
constant `c_poly_cert < C_POLY_STRICT_UB < 1/5` from `PolyProfileCert.lean`. -/
theorem unconditional_corollaries_c_poly_cert :
    (2 * PolyProfileCert.c_poly_cert) / (1 + 2 * PolyProfileCert.c_poly_cert) < 2 / 7 ∧
    (3 * PolyProfileCert.c_poly_cert) / (1 + 3 * PolyProfileCert.c_poly_cert) < 3 / 8 ∧
    (4 * PolyProfileCert.c_poly_cert) / (1 + 4 * PolyProfileCert.c_poly_cert) < 4 / 9 ∧
    (5 * PolyProfileCert.c_poly_cert) / (1 + 5 * PolyProfileCert.c_poly_cert) < 1 / 2 := by
  have h0 : 0 ≤ PolyProfileCert.c_poly_cert := by
    have hY := PolyProfileCert.Y_cert_pos
    have hI := PolyProfileCert.I_ub_cert_pos
    unfold PolyProfileCert.c_poly_cert
    exact rat_div_nonneg (by grind) (by grind)
  have hlt : PolyProfileCert.c_poly_cert < 1 / 5 := by
    have h1 := PolyProfileCert.c_poly_cert_lt_ub
    have h2 : PolyProfileCert.C_POLY_STRICT_UB < 1 / 5 := cPolyUpper_lt_fifth
    grind
  exact ⟨corollary_bimatrix_lt_2_7 h0 hlt,
         corollary_K3_lt_3_8 h0 hlt,
         corollary_kappa4_lt_4_9 h0 hlt,
         corollary_kappa5_lt_half h0 hlt⟩

end SymmetricNash
