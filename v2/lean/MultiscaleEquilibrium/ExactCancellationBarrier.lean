/-
MultiscaleEquilibrium/ExactCancellationBarrier.lean — Section 3 + Appendix B
Exact-cancellation barrier:
  1. Algebraic universal envelope & diagonal-vs-off-diagonal trade-off
     (showing any diagonal saving `Δ` is paid for in full off the diagonal).
  2. Pure-`Rat` Taylor-bracket enclosure of the exact-cancellation barrier:
       0.167108 < ρ_ec < 0.167109
     over the entire domain `0 ≤ t ≤ 382/1000` (which contains `[0, (3 - √5)/2]`).
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic

namespace MultiscaleEquilibrium

/-! ### Part 1: Exact algebraic envelope & trade-off inequality (Section 3) -/

/-- The primary-stream weight `b(t) = (1 - t)(2 - t)/2` in Theorem 3. -/
def barrierB (t : Rat) : Rat := (1 - t) * (2 - t) / 2

/-- The diagonal barrier curve `A(t) = b/4 - b^2 t^3 / (2(1-t))`. -/
def barrierA (t : Rat) : Rat :=
  let b := barrierB t
  b / 4 - b * b * (t ^ 3) / (2 * (1 - t))

/-- The exact envelope `F_b(h) = h^2 * b * (1 - b - h) / (1 - h)^2`. -/
def envelopeF (b h : Rat) : Rat :=
  h * h * b * (1 - b - h) / ((1 - h) * (1 - h))

/-- Simplified polynomial form of `barrierA` (cancelling `1 - t` identically). -/
theorem barrierA_poly (t : Rat) (ht : t ≠ 1) :
    barrierA t = (1 - t) * (2 - t) / 8 - (1 - t) * (2 - t) * (2 - t) * (t ^ 3) / 8 := by
  unfold barrierA barrierB
  have h1 : 1 - t ≠ 0 := by grind
  grind

/-- Universal envelope lower bound (Eq. (4) of paper):
    for `1/2 ≤ u`, `w = (1 - h) u ≤ b`, and `0 ≤ h < 1` with `b / (1 - h) ≤ 1`,
    we have `h^2 u (1 - u) ≥ F_b(h)`. -/
theorem exact_cancel_envelope_lower (b h u : Rat)
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hu_lo : (1 : Rat) / 2 ≤ u)
    (hw_le : (1 - h) * u ≤ b) (hb_hi : b ≤ 1 - h) :
    envelopeF b h ≤ h * h * u * (1 - u) := by
  unfold envelopeF
  have h1mh_pos : 0 < 1 - h := by grind
  have h1mh_ne : 1 - h ≠ 0 := by grind
  let umax := b / (1 - h)
  have hu_le : u ≤ umax := by
    dsimp only [umax]
    have hd := rat_div_nonneg (show 0 ≤ b - (1 - h) * u by grind) h1mh_pos
    have heq : (b - (1 - h) * u) / (1 - h) = b / (1 - h) - u := by grind
    grind
  have humax_le : umax ≤ 1 := by
    dsimp only [umax]
    have hd := rat_div_nonneg (show 0 ≤ (1 - h) - b by grind) h1mh_pos
    have heq : ((1 - h) - b) / (1 - h) = 1 - b / (1 - h) := by grind
    grind
  have hquad : umax * (1 - umax) ≤ u * (1 - u) := by
    have hdiff : u * (1 - u) - umax * (1 - umax) = (umax - u) * (u + umax - 1) := by grind
    have hprod := Rat.mul_nonneg (show 0 ≤ umax - u by grind) (show 0 ≤ u + umax - 1 by grind)
    grind
  have hF_eq : h * h * b * (1 - b - h) / ((1 - h) * (1 - h)) = h * h * (umax * (1 - umax)) := by
    dsimp only [umax]; grind
  rw [hF_eq]
  have hh2 : 0 ≤ h * h := Rat.mul_nonneg hh0 hh0
  have hmul := Rat.mul_nonneg hh2 (show 0 ≤ u * (1 - u) - umax * (1 - umax) by grind)
  grind

/-- Diagonal identity `h(1 - h)u = hu(1 - hu) - h^2 u(1 - u)`. -/
theorem exact_cancel_diag_identity (h u : Rat) :
    h * (1 - h) * u = h * u * (1 - h * u) - h * h * u * (1 - u) := by
  grind

/-- Exact-cancellation diagonal-vs-off-diagonal trade-off (Section 3):
    if `h_* u_* = 1/2`, `b ≤ u_*`, `0 ≤ Δ`, `A_+ ≥ A - b Δ`, `B_+ ≥ B + Δ / (2 h_*)`,
    and `0 ≤ B ≤ 1`, then `(A_+ + B_+) / (1 + A_+) ≥ (A + B) / (1 + A)`. -/
theorem exact_cancel_tradeoff (b hstar ustar Δ A B Aplus Bplus : Rat)
    (hhstar : 0 < hstar) (hprod : hstar * ustar = (1 : Rat) / 2)
    (hb_le : b ≤ ustar) (hb0 : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (hA0 : 0 ≤ A) (hAplus0 : 0 ≤ Aplus) (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hA : A - b * Δ ≤ Aplus) (hB : B + Δ / (2 * hstar) ≤ Bplus) :
    (A + B) / (1 + A) ≤ (Aplus + Bplus) / (1 + Aplus) := by
  have hB' : B + ustar * Δ ≤ Bplus := by
    have heq : Δ / (2 * hstar) = ustar * Δ := by
      have hne : hstar ≠ 0 := by grind
      grind
    grind
  have h1A_pos : 0 < 1 + A := by grind
  have h1Ap_pos : 0 < 1 + Aplus := by grind
  have h1A_ne : 1 + A ≠ 0 := by grind
  have h1Ap_ne : 1 + Aplus ≠ 0 := by grind
  have hterm1 : -(1 - B) * (b * Δ) ≤ (1 - B) * (Aplus - A) := by
    have := Rat.mul_nonneg (show 0 ≤ 1 - B by grind) (show 0 ≤ Aplus - (A - b * Δ) by grind)
    grind
  have hterm2 : (1 + A) * (b * Δ) ≤ (1 + A) * (Bplus - B) := by
    have h1 := Rat.mul_nonneg (show 0 ≤ ustar - b by grind) hΔ
    have h2 := Rat.mul_nonneg (show 0 ≤ 1 + A by grind) (show 0 ≤ (Bplus - B) - b * Δ by grind)
    grind
  have hterm3 : 0 ≤ (A + B) * (b * Δ) :=
    Rat.mul_nonneg (by grind) (Rat.mul_nonneg hb0 hΔ)
  have hnum : 0 ≤ (Aplus + Bplus) * (1 + A) - (A + B) * (1 + Aplus) := by grind
  have hden : 0 < (1 + A) * (1 + Aplus) := Rat.mul_pos h1A_pos h1Ap_pos
  have hd := rat_div_nonneg hnum hden
  have heq : ((Aplus + Bplus) * (1 + A) - (A + B) * (1 + Aplus)) / ((1 + A) * (1 + Aplus)) =
      (Aplus + Bplus) / (1 + Aplus) - (A + B) / (1 + A) := by grind
  grind

/-! ### Part 2: Pure-`Rat` Taylor-bracket enclosure `0.167108 < ρ_ec < 0.167109` -/

/-- `N`-term Taylor partial sum `∑_{k=1}^N t^k / k` of `-log(1 - t)`. -/
def negLogLo (N : Nat) (t : Rat) : Rat :=
  fsum N (fun k => t ^ (k.val + 1) / ((k.val + 1 : Nat) : Rat))

/-- Exact upper Taylor bracket of `-log(1 - t)` on `0 ≤ t < 1`:
    `negLogLo N t + t^{N+1} / ((N + 1)(1 - t))`. -/
def negLogHi (N : Nat) (t : Rat) : Rat :=
  negLogLo N t + t ^ (N + 1) / (((N + 1 : Nat) : Rat) * (1 - t))

/-- Lower bound for `B(t)` obtained by replacing `-log(1 - t)` with `negLogLo N t`. -/
def barrierBLo (N : Nat) (t : Rat) : Rat :=
  let b := barrierB t
  (b / 2) * (negLogLo N t - b * t / (1 - t) + t * t / (2 * (1 - t)))

/-- Upper bound for `B(t)` obtained by replacing `-log(1 - t)` with `negLogHi N t`. -/
def barrierBHi (N : Nat) (t : Rat) : Rat :=
  let b := barrierB t
  (b / 2) * (negLogHi N t - b * t / (1 - t) + t * t / (2 * (1 - t)))

/-- `r_0 = 0.167108`. -/
def rBarrierLo : Rat := 167108 / 1000000

/-- `r_1 = 0.167109`. -/
def rBarrierHi : Rat := 167109 / 1000000

/- Exact Taylor coefficients of `f_lo(7/20 + u) = (1 - r_0) A(7/20 + u) + B_lo(12, 7/20 + u) - r_0`. -/
private def sq00 : Rat := (41721761058589 : Rat) / 78643200000000000000
private def sq01 : Rat := (11317045574552947 : Rat) / 64880640000000000000
private def sq02 : Rat := (1128959884075625923 : Rat) / 6488064000000000000
private def sq03 : Rat := (-282167237749119 : Rat) / 819200000000000
private def sq04 : Rat := (34428004239583 : Rat) / 163840000000000
private def sq05 : Rat := (-1430048938441 : Rat) / 4096000000000
private def sq06 : Rat := (11797643641 : Rat) / 409600000000
private def sq07 : Rat := (-6885382661 : Rat) / 53760000000
private def sq08 : Rat := (-4298065031 : Rat) / 21504000000
private def sq09 : Rat := (-130988101 : Rat) / 537600000
private def sq10 : Rat := (-4513517 : Rat) / 23040000
private def sq11 : Rat := (-18151 : Rat) / 288000
private def sq12 : Rat := (3503 : Rat) / 70400
private def sq13 : Rat := (329 : Rat) / 5280
private def sq14 : Rat := (1 : Rat) / 48

private def shiftedQ2 (u : Rat) : Rat :=
  sq02 + u * (sq03 + u * (sq04 + u * (sq05 + u * (sq06 +
  u * (sq07 + u * (sq08 + u * (sq09 + u * (sq10 +
  u * (sq11 + u * (sq12 + u * (sq13 + u * sq14)))))))))))

private theorem barrierBLo_poly (N : Nat) (t : Rat) (ht : t ≠ 1) :
    barrierBLo N t =
    (barrierB t / 2) * negLogLo N t -
    (1 - t) * (2 - t) * (2 - t) * t / 8 +
    (2 - t) * (t * t) / 8 := by
  unfold barrierBLo barrierB
  have h1 : 1 - t ≠ 0 := by grind
  grind

private theorem shifted_identity (u : Rat) (hu : u ≠ 13 / 20) :
    sq00 + sq01 * u + shiftedQ2 u * (u * u) =
    (1 - rBarrierLo) * barrierA (7 / 20 + u) + barrierBLo 12 (7 / 20 + u) - rBarrierLo := by
  have hne : 7 / 20 + u ≠ 1 := by grind
  rw [barrierA_poly (7 / 20 + u) hne, barrierBLo_poly 12 (7 / 20 + u) hne]
  unfold shiftedQ2 barrierB negLogLo rBarrierLo
  unfold sq00 sq01 sq02 sq03 sq04 sq05 sq06 sq07 sq08 sq09 sq10 sq11 sq12 sq13 sq14
  simp only [fsum, Fin.val_last, Fin.val_castSucc]
  grind

/-- **Theorem 3a (Exact-cancellation lower bound)**:
    For every `t ∈ [0, 382/1000]` (covering the entire exact-cancellation domain
    `[0, (3 - √5)/2]`) and every `L ≥ negLogLo 12 t` (in particular `L = -log(1 - t)`),
    setting `B(t) = (b(t)/2) * (L - b(t) t / (1 - t) + t^2 / (2(1 - t)))`,
    we have `167108 / 1000000 < (barrierA t + B(t)) / (1 + barrierA t)`. -/
theorem exact_cancel_barrier_lower (t L : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 382 / 1000) (hL : negLogLo 12 t ≤ L) :
    let b := barrierB t
    let A := barrierA t
    let B := (b / 2) * (L - b * t / (1 - t) + t * t / (2 * (1 - t)))
    rBarrierLo < (A + B) / (1 + A) := by
  dsimp only []
  have hne1 : t ≠ 1 := by grind
  have hb_nonneg : 0 ≤ barrierB t := by
    unfold barrierB
    have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 2 - t by grind)
    grind
  have hf_pos : 0 < (1 - rBarrierLo) * barrierA t + barrierBLo 12 t - rBarrierLo := by
    let u := t - 7 / 20
    have htu : 7 / 20 + u = t := by dsimp only [u]; grind
    have hu_ne : u ≠ 13 / 20 := by dsimp only [u]; grind
    rw [← htu, ← shifted_identity u hu_ne]
    have hu_lo : -(7 / 20 : Rat) ≤ u := by dsimp only [u]; grind
    have hu_hi : u ≤ 32 / 1000 := by dsimp only [u]; grind
    have hq0 : (53 : Rat) / 100000000 ≤ sq00 := by unfold sq00; grind
    have hq1_lo : 0 ≤ sq01 := by unfold sq01; grind
    have hq1_hi : sq01 ≤ 175 / 1000000 := by unfold sq01; grind
    have hq2 : (17 : Rat) / 100 ≤ sq02 := by unfold sq02; grind
    have hq3_lo : -(1 : Rat) / 2 ≤ sq03 := by unfold sq03; grind
    have hq3_hi : sq03 ≤ 0 := by unfold sq03; grind
    have hq4_lo : 0 ≤ sq04 := by unfold sq04; grind
    have hq5_lo : -(1 : Rat) / 2 ≤ sq05 := by unfold sq05; grind
    have hq5_hi : sq05 ≤ 0 := by unfold sq05; grind
    have hq6_lo : 0 ≤ sq06 := by unfold sq06; grind
    have hq7_lo : -(1 : Rat) / 2 ≤ sq07 := by unfold sq07; grind
    have hq7_hi : sq07 ≤ 0 := by unfold sq07; grind
    have hq8_lo : -(1 : Rat) / 4 ≤ sq08 := by unfold sq08; grind
    have hq9_lo : -(1 : Rat) / 2 ≤ sq09 := by unfold sq09; grind
    have hq9_hi : sq09 ≤ 0 := by unfold sq09; grind
    have hq10_lo : -(1 : Rat) / 4 ≤ sq10 := by unfold sq10; grind
    have hq11_lo : -(1 : Rat) / 2 ≤ sq11 := by unfold sq11; grind
    have hq11_hi : sq11 ≤ 0 := by unfold sq11; grind
    have hq12_lo : 0 ≤ sq12 := by unfold sq12; grind
    have hq13_lo : 0 ≤ sq13 := by unfold sq13; grind
    have hq13_hi : sq13 ≤ 1 / 4 := by unfold sq13; grind
    have hq14_lo : 0 ≤ sq14 := by unfold sq14; grind
    have hQ2_ge : (1 : Rat) / 10 ≤ shiftedQ2 u := by
      unfold shiftedQ2
      by_cases hu0 : 0 ≤ u
      · have hstep : ∀ (a b : Rat), -(1 : Rat) / 2 ≤ a → -(1 : Rat) ≤ b →
            -(1 : Rat) ≤ a + u * b := by
          intro a b ha hb
          have h1 := Rat.mul_nonneg hu0 (show 0 ≤ b + 1 by grind)
          grind
        have t14 : -(1 : Rat) ≤ sq14 := by grind
        have t13 := hstep sq13 sq14 (by grind) t14
        have t12 := hstep sq12 _ (by grind) t13
        have t11 := hstep sq11 _ (by grind) t12
        have t10 := hstep sq10 _ (by grind) t11
        have t9  := hstep sq09 _ (by grind) t10
        have t8  := hstep sq08 _ (by grind) t9
        have t7  := hstep sq07 _ (by grind) t8
        have t6  := hstep sq06 _ (by grind) t7
        have t5  := hstep sq05 _ (by grind) t6
        have t4  := hstep sq04 _ (by grind) t5
        have t3  := hstep sq03 _ (by grind) t4
        have hm := Rat.mul_nonneg hu0 (show 0 ≤ (sq03 + u * (sq04 + u * (sq05 + u * (sq06 +
              u * (sq07 + u * (sq08 + u * (sq09 + u * (sq10 +
              u * (sq11 + u * (sq12 + u * (sq13 + u * sq14))))))))))) + 1 by grind)
        grind
      · let v := -u
        have hv0 : 0 ≤ v := by dsimp only [v]; grind
        have hv1 : v ≤ 7 / 20 := by dsimp only [v]; grind
        have hv_pow_le : ∀ (k : Nat), 0 ≤ v ^ k ∧ v ^ k ≤ (7 / 20 : Rat) ^ k := by
          intro k
          induction k with
          | zero => constructor <;> grind
          | succ k ih =>
            have h0 : 0 ≤ v ^ (k + 1) := by
              rw [Rat.pow_succ]; exact Rat.mul_nonneg ih.1 hv0
            have h1 : v ^ (k + 1) ≤ (7 / 20 : Rat) ^ (k + 1) := by
              rw [Rat.pow_succ, Rat.pow_succ]
              have a := Rat.mul_nonneg (show 0 ≤ (7 / 20 : Rat) ^ k - v ^ k by grind) hv0
              have b := Rat.mul_nonneg (show 0 ≤ (7 / 20 : Rat) ^ k by grind) (show 0 ≤ 7 / 20 - v by grind)
              grind
            exact ⟨h0, h1⟩
        have hexp :
            sq02 + u * (sq03 + u * (sq04 + u * (sq05 + u * (sq06 +
            u * (sq07 + u * (sq08 + u * (sq09 + u * (sq10 +
            u * (sq11 + u * (sq12 + u * (sq13 + u * sq14))))))))))) =
            sq02 + (-sq03) * v + sq04 * v ^ 2 + (-sq05) * v ^ 3 + sq06 * v ^ 4 +
            (-sq07) * v ^ 5 + sq08 * v ^ 6 + (-sq09) * v ^ 7 + sq10 * v ^ 8 +
            (-sq11) * v ^ 9 + sq12 * v ^ 10 + (-sq13) * v ^ 11 + sq14 * v ^ 12 := by
          dsimp only [v]; grind
        rw [hexp]
        have p3 := Rat.mul_nonneg (show 0 ≤ -sq03 by grind) hv0
        have p4 := Rat.mul_nonneg hq4_lo (hv_pow_le 2).1
        have p5 := Rat.mul_nonneg (show 0 ≤ -sq05 by grind) (hv_pow_le 3).1
        have p6 := Rat.mul_nonneg hq6_lo (hv_pow_le 4).1
        have p7 := Rat.mul_nonneg (show 0 ≤ -sq07 by grind) (hv_pow_le 5).1
        have p9 := Rat.mul_nonneg (show 0 ≤ -sq09 by grind) (hv_pow_le 7).1
        have p11 := Rat.mul_nonneg (show 0 ≤ -sq11 by grind) (hv_pow_le 9).1
        have p12 := Rat.mul_nonneg hq12_lo (hv_pow_le 10).1
        have p14 := Rat.mul_nonneg hq14_lo (hv_pow_le 12).1
        have b8 : -(1 : Rat) / 4 * ((7 / 20 : Rat) ^ 6) ≤ sq08 * v ^ 6 := by
          have h1 := Rat.mul_nonneg (show 0 ≤ sq08 + 1 / 4 by grind) (hv_pow_le 6).1
          have h2 := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 4 by grind) (show 0 ≤ (7 / 20 : Rat) ^ 6 - v ^ 6 by grind)
          grind
        have b10 : -(1 : Rat) / 4 * ((7 / 20 : Rat) ^ 8) ≤ sq10 * v ^ 8 := by
          have h1 := Rat.mul_nonneg (show 0 ≤ sq10 + 1 / 4 by grind) (hv_pow_le 8).1
          have h2 := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 4 by grind) (show 0 ≤ (7 / 20 : Rat) ^ 8 - v ^ 8 by grind)
          grind
        have b13 : -(1 : Rat) / 4 * ((7 / 20 : Rat) ^ 11) ≤ (-sq13) * v ^ 11 := by
          have h1 := Rat.mul_nonneg (show 0 ≤ -sq13 + 1 / 4 by grind) (hv_pow_le 11).1
          have h2 := Rat.mul_nonneg (show 0 ≤ (1 : Rat) / 4 by grind) (show 0 ≤ (7 / 20 : Rat) ^ 11 - v ^ 11 by grind)
          grind
        grind
    have hu2 : 0 ≤ u * u := by
      by_cases h : 0 ≤ u
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ -u by grind); grind
    have hQ2_mul : (1 : Rat) / 10 * (u * u) ≤ shiftedQ2 u * (u * u) := by
      have := Rat.mul_nonneg (show 0 ≤ shiftedQ2 u - 1 / 10 by grind) hu2; grind
    have hsq : 0 ≤ (u + 5 * sq01) * (u + 5 * sq01) := by
      by_cases h : 0 ≤ u + 5 * sq01
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (show 0 ≤ -(u + 5 * sq01) by grind) (show 0 ≤ -(u + 5 * sq01) by grind); grind
    have hq1_sq : sq01 * sq01 ≤ (175 / 1000000 : Rat) * (175 / 1000000 : Rat) := by
      have a := Rat.mul_nonneg (show 0 ≤ 175 / 1000000 - sq01 by grind) hq1_lo
      have b := Rat.mul_nonneg (show 0 ≤ (175 / 1000000 : Rat) by grind) (show 0 ≤ 175 / 1000000 - sq01 by grind)
      grind
    grind
  have hB_ge : barrierBLo 12 t ≤ (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t))) := by
    unfold barrierBLo
    have := Rat.mul_nonneg (show 0 ≤ barrierB t / 2 by grind) (show 0 ≤ L - negLogLo 12 t by grind)
    grind
  have hA_ge : 0 ≤ barrierA t := by
    rw [barrierA_poly t hne1]
    have h1 : 0 ≤ (1 - t) * (2 - t) := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ 2 - t by grind)
    have h2 : (2 - t) * (t ^ 3) ≤ 1 := by
      have ht2 : t * t ≤ (382 / 1000 : Rat) * (382 / 1000) := by
        have a := Rat.mul_nonneg (show 0 ≤ 382 / 1000 - t by grind) ht0
        have b := Rat.mul_nonneg (show 0 ≤ (382 / 1000 : Rat) by grind) (show 0 ≤ 382 / 1000 - t by grind)
        grind
      have ht3 : t ^ 3 ≤ (382 / 1000 : Rat) ^ 3 := by
        have heq : t ^ 3 = t * (t * t) := by grind
        rw [heq]
        have a := Rat.mul_nonneg (show 0 ≤ 382 / 1000 - t by grind) (Rat.mul_nonneg ht0 ht0)
        have b := Rat.mul_nonneg (show 0 ≤ (382 / 1000 : Rat) by grind) (show 0 ≤ (382/1000)*(382/1000) - t*t by grind)
        grind
      have ht3_0 : 0 ≤ t ^ 3 := by
        have heq : t ^ 3 = t * (t * t) := by grind
        rw [heq]; exact Rat.mul_nonneg ht0 (Rat.mul_nonneg ht0 ht0)
      have a := Rat.mul_nonneg (show 0 ≤ 2 - (2 - t) by grind) ht3_0
      have b := Rat.mul_nonneg (show 0 ≤ (2 : Rat) by grind) (show 0 ≤ (382 / 1000 : Rat) ^ 3 - t ^ 3 by grind)
      grind
    have hfact : (1 - t) * (2 - t) / 8 - (1 - t) * (2 - t) * (2 - t) * (t ^ 3) / 8 =
        ((1 - t) * (2 - t) / 8) * (1 - (2 - t) * (t ^ 3)) := by grind
    rw [hfact]
    exact Rat.mul_nonneg (by grind) (by grind)
  have h1A_pos : 0 < 1 + barrierA t := by grind
  have h1A_ne : 1 + barrierA t ≠ 0 := by grind
  have hnum_pos : 0 < (barrierA t + (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t)))) -
      rBarrierLo * (1 + barrierA t) := by grind
  have hdiv : 0 < ((barrierA t + (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t)))) -
      rBarrierLo * (1 + barrierA t)) / (1 + barrierA t) := by
    have hinv : 0 < (1 : Rat) / (1 + barrierA t) := by
      have h1 := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) h1A_pos
      have h2 : (1 : Rat) / (1 + barrierA t) ≠ 0 := by grind
      grind
    have hprod := Rat.mul_pos hnum_pos hinv
    have heq : ((barrierA t + (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t)))) -
        rBarrierLo * (1 + barrierA t)) / (1 + barrierA t) =
        ((barrierA t + (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t)))) -
        rBarrierLo * (1 + barrierA t)) * (1 / (1 + barrierA t)) := by grind
    rw [heq]; exact hprod
  generalize barrierA t = A at h1A_ne hdiv ⊢
  generalize (barrierB t / 2) * (L - barrierB t * t / (1 - t) + t * t / (2 * (1 - t))) = B at hdiv ⊢
  have heq : (A + B - rBarrierLo * (1 + A)) / (1 + A) = (A + B) / (1 + A) - rBarrierLo := by grind
  grind

/-- **Theorem 3b (Exact-cancellation upper bound at `t = 7/20 = 0.35`)**:
    At `t = 7/20`, for any `L ≤ negLogHi 12 (7/20)` (in particular `L = -log(1 - 7/20)`),
    `(A(7/20) + B(7/20)) / (1 + A(7/20)) < 167109 / 1000000`. -/
theorem exact_cancel_barrier_upper (L : Rat) (hL : L ≤ negLogHi 12 (7 / 20)) :
    let t : Rat := 7 / 20
    let b := barrierB t
    let A := barrierA t
    let B := (b / 2) * (L - b * t / (1 - t) + t * t / (2 * (1 - t)))
    (A + B) / (1 + A) < rBarrierHi := by
  dsimp only []
  have hB_le : (barrierB (7 / 20) / 2) * (L - barrierB (7 / 20) * (7 / 20) / (1 - 7 / 20) +
        (7 / 20) * (7 / 20) / (2 * (1 - 7 / 20))) ≤ barrierBHi 12 (7 / 20) := by
    unfold barrierBHi
    have hb : 0 ≤ barrierB (7 / 20) / 2 := by unfold barrierB; grind
    have := Rat.mul_nonneg hb (show 0 ≤ negLogHi 12 (7 / 20) - L by grind)
    grind
  have hnum : (barrierA (7 / 20) + barrierBHi 12 (7 / 20)) / (1 + barrierA (7 / 20)) < rBarrierHi := by
    unfold barrierA barrierBHi barrierB negLogHi negLogLo rBarrierHi
    simp only [fsum, Fin.val_last, Fin.val_castSucc]
    grind
  have h1A_pos : 0 < 1 + barrierA (7 / 20) := by unfold barrierA barrierB; grind
  have h1A_ne : 1 + barrierA (7 / 20) ≠ 0 := by grind
  have hd := rat_div_nonneg (show 0 ≤ barrierBHi 12 (7 / 20) -
      (barrierB (7 / 20) / 2) * (L - barrierB (7 / 20) * (7 / 20) / (1 - 7 / 20) +
        (7 / 20) * (7 / 20) / (2 * (1 - 7 / 20))) by grind) h1A_pos
  generalize barrierA (7 / 20) = A at h1A_ne hnum hd ⊢
  generalize barrierBHi 12 (7 / 20) = Bhi at hnum hd ⊢
  generalize (barrierB (7 / 20) / 2) * (L - barrierB (7 / 20) * (7 / 20) / (1 - 7 / 20) +
      (7 / 20) * (7 / 20) / (2 * (1 - 7 / 20))) = B at hd ⊢
  have heq : (Bhi - B) / (1 + A) = (A + Bhi) / (1 + A) - (A + B) / (1 + A) := by grind
  grind

end MultiscaleEquilibrium
