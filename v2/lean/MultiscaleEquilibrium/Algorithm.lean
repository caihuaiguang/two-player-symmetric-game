/-
MultiscaleEquilibrium/Algorithm.lean — Explicit deterministic causal online
multiscale best-response algorithm and Theorem 1 (Discrete Path-to-Strategy
Transfer Theorem) for two-player symmetric matrix games.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic
import MultiscaleEquilibrium.CoarserScale
import MultiscaleEquilibrium.DyadicOperator

namespace MultiscaleEquilibrium

/-- Causal forecast mixture `pHat_i(t) = ∑_{j < K} ∑_{c < m} B_{j,ic} Phat_j(u_c)(t)`. -/
def predMixStrategy {n K m : Nat} (B : Fin K → Fin m → Fin m → Rat)
    (x0 : Fin n → Rat) (u : Fin m → Fin (2 ^ K) → Fin n → Rat)
    (i : Fin m) (t : Fin (2 ^ K)) (a : Fin n) : Rat :=
  fsum K (fun j => fsum m (fun c =>
    B j i c * predPastVec K j.val n (by omega) x0 (u c) t a))

theorem mixStrategy_isDist {n K m : Nat} (B : Fin K → Fin m → Fin m → Rat)
    (hB0 : ∀ j i c, 0 ≤ B j i c)
    (hBrow : ∀ i, fsum K (fun j => fsum m (fun c => B j i c)) = 1)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat) (hu : ∀ c t, isDist n (u c t))
    (i : Fin m) (t : Fin (2 ^ K)) :
    isDist n (mixStrategy B u i t) := by
  constructor
  · intro a
    unfold mixStrategy
    apply fsum_nonneg; intro j
    apply fsum_nonneg; intro c
    exact Rat.mul_nonneg (hB0 j i c) ((blockAvgVec_isDist K j.val n (by omega) (u c) (hu c) t).1 a)
  · unfold mixStrategy
    rw [fsum_swap n K]
    have hinner : ∀ j : Fin K,
        fsum n (fun a => fsum m (fun c => B j i c * blockAvgVec K j.val n (by omega) (u c) t a)) =
        fsum m (fun c => B j i c) := by
      intro j
      rw [fsum_swap n m]
      apply fsum_congr; intro c
      rw [fsum_mul_left, (blockAvgVec_isDist K j.val n (by omega) (u c) (hu c) t).2]; grind
    rw [fsum_congr K _ _ hinner, hBrow i]

theorem predMixStrategy_isDist {n K m : Nat} (B : Fin K → Fin m → Fin m → Rat)
    (hB0 : ∀ j i c, 0 ≤ B j i c)
    (hBrow : ∀ i, fsum K (fun j => fsum m (fun c => B j i c)) = 1)
    (x0 : Fin n → Rat) (hx0 : isDist n x0)
    (u : Fin m → Fin (2 ^ K) → Fin n → Rat) (hu : ∀ c t, isDist n (u c t))
    (i : Fin m) (t : Fin (2 ^ K)) :
    isDist n (predMixStrategy B x0 u i t) := by
  constructor
  · intro a
    unfold predMixStrategy
    apply fsum_nonneg; intro j
    apply fsum_nonneg; intro c
    exact Rat.mul_nonneg (hB0 j i c) ((predPastVec_isDist K j.val n (by omega) x0 hx0 (u c) (hu c) t).1 a)
  · unfold predMixStrategy
    rw [fsum_swap n K]
    have hinner : ∀ j : Fin K,
        fsum n (fun a => fsum m (fun c => B j i c * predPastVec K j.val n (by omega) x0 (u c) t a)) =
        fsum m (fun c => B j i c) := by
      intro j
      rw [fsum_swap n m]
      apply fsum_congr; intro c
      rw [fsum_mul_left, (predPastVec_isDist K j.val n (by omega) x0 hx0 (u c) (hu c) t).2]; grind
    rw [fsum_congr K _ _ hinner, hBrow i]

/-! ### Explicit constructive causal online multiscale best-response algorithm -/

/-- Index bound proving causal lookback stays strictly below `t`. -/
theorem pred_lookback_lt {j t r : Nat} (ht : 2 ^ j ≤ t) (hr : r < 2 ^ j) :
    ((t - 2 ^ j) / 2 ^ j) * 2 ^ j + r < t := by
  have hdiv : ((t - 2 ^ j) / 2 ^ j) * 2 ^ j ≤ t - 2 ^ j := by
    have := Nat.div_mul_le_self (t - 2 ^ j) (2 ^ j)
    exact this
  omega

/-- Causal predecessor block average read strictly from history `prev : Fin t → Fin n → Rat`. -/
def predPastPrefix {n : Nat} (j : Nat) (x0 : Fin n → Rat) {t : Nat}
    (prev : Fin t → Fin n → Rat) (a : Fin n) : Rat :=
  if h : t < 2 ^ j then
    x0 a
  else
    fsum (2 ^ j) (fun r =>
      prev ⟨((t - 2 ^ j) / 2 ^ j) * 2 ^ j + r.val,
            pred_lookback_lt (by omega) r.isLt⟩ a) / ((2 ^ j : Nat) : Rat)

/-- Causal forecast mixture at round `t` computed strictly from rounds `< t`. -/
def predMixPrefix {n K m : Nat} (B : Fin K → Fin m → Fin m → Rat)
    (x0 : Fin n → Rat) {t : Nat} (prev : Fin t → Fin m → Fin n → Rat)
    (i : Fin m) (a : Fin n) : Rat :=
  fsum K (fun j => fsum m (fun c =>
    B j i c * predPastPrefix j.val x0 (fun s => prev s c) a))

/-- Constructive prefix of the online causal multiscale play up to horizon `t`. -/
def runOnlinePrefix {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat) :
    (t : Nat) → Fin t → Fin m → Fin n → Rat
  | 0 => fun s => Fin.elim0 s
  | t + 1 =>
    let prev := runOnlinePrefix G hn B x0 t
    let step : Fin m → Fin n → Rat := fun i => brDist G hn (predMixPrefix B x0 prev i)
    Fin.lastCases step prev

theorem runOnlinePrefix_succ_cast {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat) (t : Nat) (s : Fin t) :
    runOnlinePrefix G hn B x0 (t + 1) s.castSucc = runOnlinePrefix G hn B x0 t s := by
  simp [runOnlinePrefix]

theorem runOnlinePrefix_succ_last {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat) (t : Nat) :
    runOnlinePrefix G hn B x0 (t + 1) (Fin.last t) =
    fun i => brDist G hn (predMixPrefix B x0 (runOnlinePrefix G hn B x0 t) i) := by
  simp [runOnlinePrefix]

theorem runOnlinePrefix_congr {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat)
    {t₁ t₂ : Nat} (h : t₁ ≤ t₂) (s : Nat) (hs : s < t₁) :
    runOnlinePrefix G hn B x0 t₂ ⟨s, by omega⟩ =
    runOnlinePrefix G hn B x0 t₁ ⟨s, hs⟩ := by
  induction t₂ with
  | zero => omega
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; rfl
    · have hle : t₁ ≤ t₂ := by omega
      have hcast : (⟨s, by omega⟩ : Fin (t₂ + 1)) = (⟨s, by omega⟩ : Fin t₂).castSucc := by
        apply Fin.ext; rfl
      rw [hcast, runOnlinePrefix_succ_cast]
      exact ih hle

/-- Full online play trajectory `u : Fin m → Fin (2^K) → Fin n → Rat`. -/
def runOnline {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat) :
    Fin m → Fin (2 ^ K) → Fin n → Rat :=
  fun i t => runOnlinePrefix G hn B x0 (2 ^ K) t i

theorem runOnline_eq_brDist {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat)
    (i : Fin m) (t : Fin (2 ^ K)) :
    runOnline G hn B x0 i t =
    brDist G hn (predMixStrategy B x0 (runOnline G hn B x0) i t) := by
  unfold runOnline
  have hpref : runOnlinePrefix G hn B x0 (2 ^ K) t =
      runOnlinePrefix G hn B x0 (t.val + 1) (Fin.last t.val) := by
    have h1 := runOnlinePrefix_congr G hn B x0 (show t.val + 1 ≤ 2 ^ K by have := t.isLt; omega)
      t.val (by omega)
    exact h1
  rw [hpref, runOnlinePrefix_succ_last]
  dsimp only []
  congr 1
  funext a
  unfold predMixPrefix predMixStrategy
  apply fsum_congr; intro j
  apply fsum_congr; intro c
  congr 1
  unfold predPastPrefix predPastVec predPast
  by_cases hlt : t.val < 2 ^ j.val
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    unfold shiftPast blockAvg shiftPastIdx
    have h2j_pos : 0 < 2 ^ j.val := pow2_pos j.val
    have hsub_lt : t.val - 2 ^ j.val < 2 ^ K := by have := t.isLt; omega
    have hidx_eq : ((t.val + 2 ^ K - 2 ^ j.val) % 2 ^ K) = t.val - 2 ^ j.val := by
      have h1 : t.val + 2 ^ K - 2 ^ j.val = (t.val - 2 ^ j.val) + 2 ^ K := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    congr 1
    apply fsum_congr; intro r
    have hcongr := runOnlinePrefix_congr G hn B x0 (show t.val ≤ 2 ^ K by have := t.isLt; omega)
      (((t.val - 2 ^ j.val) / 2 ^ j.val) * 2 ^ j.val + r.val)
      (pred_lookback_lt (by omega) r.isLt)
    dsimp only []
    have hfin : (⟨((t.val + 2 ^ K - 2 ^ j.val) % 2 ^ K) / 2 ^ j.val * 2 ^ j.val + r.val,
        block_idx_lt (by omega) ((t.val + 2 ^ K - 2 ^ j.val) % 2 ^ K)
          (Nat.mod_lt _ (pow2_pos K)) r.val r.isLt⟩ : Fin (2 ^ K)) =
        ⟨((t.val - 2 ^ j.val) / 2 ^ j.val) * 2 ^ j.val + r.val, by
          have := pred_lookback_lt (j := j.val) (t := t.val) (r := r.val) (by omega) r.isLt
          have := t.isLt; omega⟩ := by
      apply Fin.ext; simp only [hidx_eq]
    rw [hfin, hcongr]

theorem runOnline_isDist {n K m : Nat} (G : SymGame n) (hn : 0 < n)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat)
    (i : Fin m) (t : Fin (2 ^ K)) :
    isDist n (runOnline G hn B x0 i t) := by
  rw [runOnline_eq_brDist]
  exact brDist_isDist G hn _

/-! ### Candidate pool selection (`mixStrategy` + `blockAvgVec`) -/

/-- Minimum-regret strategy over a nonempty indexed family `cand : Fin N → Fin n → Rat`. -/
def minRegretOf {n N : Nat} (G : SymGame n) (hn : 0 < n) (hN : 0 < N)
    (cand : Fin N → Fin n → Rat) : Fin n → Rat :=
  cand (fargmin N hN (fun idx => regret G hn (cand idx)))

theorem minRegretOf_le {n N : Nat} (G : SymGame n) (hn : 0 < n) (hN : 0 < N)
    (cand : Fin N → Fin n → Rat) (idx : Fin N) :
    regret G hn (minRegretOf G hn hN cand) ≤ regret G hn (cand idx) :=
  fargmin_le N hN (fun k => regret G hn (cand k)) idx

theorem minRegretOf_isDist {n N : Nat} (G : SymGame n) (hn : 0 < n) (hN : 0 < N)
    (cand : Fin N → Fin n → Rat) (h : ∀ idx, isDist n (cand idx)) :
    isDist n (minRegretOf G hn hN cand) :=
  h (fargmin N hN (fun k => regret G hn (cand k)))

/-- Full deterministic multiscale algorithm returning the best strategy among all
    `m * 2^K` mixtures `p_i(t)` and all `m * K * 2^K` dyadic block averages `X_{bj}(t)`. -/
def runMultiscale {n K m : Nat} (G : SymGame n) (hn : 0 < n) (hm : 0 < m)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat) : Fin n → Rat :=
  let u := runOnline G hn B x0
  let bestMix : Fin n → Rat :=
    minRegretOf G hn hm (fun i =>
      minRegretOf G hn (pow2_pos K) (fun t => mixStrategy B u i t))
  if hK : 0 < K then
    let bestBlk : Fin n → Rat :=
      minRegretOf G hn hm (fun b =>
        minRegretOf G hn hK (fun j =>
          minRegretOf G hn (pow2_pos K) (fun t =>
            blockAvgVec K j.val n (by omega) (u b) t)))
    if regret G hn bestMix ≤ regret G hn bestBlk then bestMix else bestBlk
  else
    bestMix

theorem runMultiscale_isDist {n K m : Nat} (G : SymGame n) (hn : 0 < n) (hm : 0 < m)
    (B : Fin K → Fin m → Fin m → Rat)
    (hB0 : ∀ j i c, 0 ≤ B j i c)
    (hBrow : ∀ i, fsum K (fun j => fsum m (fun c => B j i c)) = 1)
    (x0 : Fin n → Rat) :
    isDist n (runMultiscale G hn hm B x0) := by
  unfold runMultiscale
  dsimp only []
  have hmix : isDist n (minRegretOf G hn hm (fun i =>
      minRegretOf G hn (pow2_pos K) (fun t => mixStrategy B (runOnline G hn B x0) i t))) :=
    minRegretOf_isDist G hn hm _ (fun i =>
      minRegretOf_isDist G hn (pow2_pos K) _ (fun t =>
        mixStrategy_isDist B hB0 hBrow _ (runOnline_isDist G hn B x0) i t))
  split
  · rename_i hK
    have hblk : isDist n (minRegretOf G hn hm (fun b =>
        minRegretOf G hn hK (fun j =>
          minRegretOf G hn (pow2_pos K) (fun t =>
            blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t)))) :=
      minRegretOf_isDist G hn hm _ (fun b =>
        minRegretOf_isDist G hn hK _ (fun j =>
          minRegretOf_isDist G hn (pow2_pos K) _ (fun t =>
            blockAvgVec_isDist K j.val n (by omega) _ (runOnline_isDist G hn B x0 b) t)))
    split
    · exact hmix
    · exact hblk
  · exact hmix

theorem runMultiscale_le_mix {n K m : Nat} (G : SymGame n) (hn : 0 < n) (hm : 0 < m)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat)
    (i : Fin m) (t : Fin (2 ^ K)) :
    regret G hn (runMultiscale G hn hm B x0) ≤
    regret G hn (mixStrategy B (runOnline G hn B x0) i t) := by
  have hmix_le : regret G hn (minRegretOf G hn hm (fun i =>
      minRegretOf G hn (pow2_pos K) (fun t => mixStrategy B (runOnline G hn B x0) i t))) ≤
      regret G hn (mixStrategy B (runOnline G hn B x0) i t) := by
    have h1 := minRegretOf_le G hn hm (fun i =>
      minRegretOf G hn (pow2_pos K) (fun t => mixStrategy B (runOnline G hn B x0) i t)) i
    have h2 := minRegretOf_le G hn (pow2_pos K)
      (fun t => mixStrategy B (runOnline G hn B x0) i t) t
    grind
  unfold runMultiscale; dsimp only []
  split
  · split <;> grind
  · exact hmix_le

theorem runMultiscale_le_block {n K m : Nat} (G : SymGame n) (hn : 0 < n) (hm : 0 < m)
    (B : Fin K → Fin m → Fin m → Rat) (x0 : Fin n → Rat)
    (b : Fin m) (j : Fin K) (t : Fin (2 ^ K)) :
    regret G hn (runMultiscale G hn hm B x0) ≤
    regret G hn (blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t) := by
  have hK : 0 < K := by have := j.isLt; omega
  have hblk_le : regret G hn (minRegretOf G hn hm (fun b =>
      minRegretOf G hn hK (fun j =>
        minRegretOf G hn (pow2_pos K) (fun t =>
          blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t)))) ≤
      regret G hn (blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t) := by
    have h1 := minRegretOf_le G hn hm (fun b =>
      minRegretOf G hn hK (fun j =>
        minRegretOf G hn (pow2_pos K) (fun t =>
          blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t))) b
    have h2 := minRegretOf_le G hn hK (fun j =>
      minRegretOf G hn (pow2_pos K) (fun t =>
        blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t)) j
    have h3 := minRegretOf_le G hn (pow2_pos K) (fun t =>
      blockAvgVec K j.val n (by omega) (runOnline G hn B x0 b) t) t
    grind
  unfold runMultiscale; dsimp only []
  simp only [hK, ↓reduceDIte]
  split <;> grind

/-! ### Theorem 1: Discrete Path-to-Strategy Transfer Theorem -/

/-- `Apos` is always nonnegative. -/
theorem Apos_nonneg {K m : Nat} (lam : Fin m → Rat) (B : Fin K → Fin m → Fin m → Rat) :
    0 ≤ Apos lam B := by
  unfold Apos
  apply fsum_nonneg; intro j
  apply fsum_nonneg; intro b
  unfold posPart; split <;> grind

/-- **Theorem 1 (Discrete Path-to-Strategy Transfer Theorem)**:
    For ANY symmetric game `G : SymGame n` (`n > 0`), ANY `m > 0`, ANY weights
    `λ ∈ Δ_m`, ANY nonnegative schedule `B : Fin K → Fin m → Fin m → Rat` with
    row-stochastic total sum `∑_j B_j` and entry bound `B_{j,ic} ≤ MB`,
    the explicit deterministic causal multiscale algorithm `runMultiscale` returns
    a strategy `x ∈ Δ_n` satisfying
      `regret(x) ≤ (A_+ + B_+ + MB * m * (562 + 320 * dlog2Nat n)) / (1 + A_+)`. -/
theorem discrete_transfer_theorem {n K m : Nat} (G : SymGame n) (hn : 0 < n) (hm : 0 < m)
    (lam : Fin m → Rat) (hlam : isDist m lam)
    (B : Fin K → Fin m → Fin m → Rat)
    (hB0 : ∀ j i c, 0 ≤ B j i c)
    (hBrow : ∀ i, fsum K (fun j => fsum m (fun c => B j i c)) = 1)
    (MB : Rat) (hMB0 : 0 ≤ MB) (hBmax : ∀ j i c, B j i c ≤ MB)
    (x0 : Fin n → Rat) (hx0 : isDist n x0) :
    let x := runMultiscale G hn hm B x0
    isDist n x ∧
    regret G hn x ≤
      (Apos lam B + Bpos lam B +
        MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat))) / (1 + Apos lam B) := by
  dsimp only []
  refine ⟨runMultiscale_isDist G hn hm B hB0 hBrow x0, ?_⟩
  let u := runOnline G hn B x0
  let r := regret G hn (runMultiscale G hn hm B x0)
  have hu : ∀ c t, isDist n (u c t) := runOnline_isDist G hn B x0
  -- Step 1: Pointwise gap bound for every stream `i` and round `t`
  have hpt : ∀ (i : Fin m) (t : Fin (2 ^ K)),
      r ≤ payoff G (u i t) (mixStrategy B u i t) -
          payoff G (mixStrategy B u i t) (mixStrategy B u i t) +
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a)) := by
    intro i t
    have hr_le : r ≤ regret G hn (mixStrategy B u i t) :=
      runMultiscale_le_mix G hn hm B x0 i t
    have hgap := br_lipschitz_gap G hn
      (mixStrategy_isDist B hB0 hBrow u hu i t)
      (predMixStrategy_isDist B hB0 hBrow x0 hx0 u hu i t)
    have hubr : u i t = brDist G hn (predMixStrategy B x0 u i t) :=
      runOnline_eq_brDist G hn B x0 i t
    rw [← hubr] at hgap
    grind
  -- Step 2: Average over `t ∈ Fin (2^K)` and weight by `λ_i`
  have havg_i : ∀ i : Fin m,
      r ≤ (fsum (2 ^ K) (fun t =>
            payoff G (u i t) (mixStrategy B u i t) -
            payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat)) +
          (fsum (2 ^ K) (fun t =>
            fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
            ((2 ^ K : Nat) : Rat)) := by
    intro i
    have hsum := fsum_le (2 ^ K) (fun _ => r) _ (hpt i)
    rw [fsum_const, fsum_add] at hsum
    have h2K_pos := pow2_pos_rat K
    have h2K_ne := pow2_ne_zero_rat K
    have hdiv := rat_div_nonneg (show 0 ≤
      (fsum (2 ^ K) (fun t =>
        payoff G (u i t) (mixStrategy B u i t) -
        payoff G (mixStrategy B u i t) (mixStrategy B u i t)) +
      fsum (2 ^ K) (fun t =>
        fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a)))) -
      ((2 ^ K : Nat) : Rat) * r by grind) h2K_pos
    generalize fsum (2 ^ K) (fun t =>
      payoff G (u i t) (mixStrategy B u i t) -
      payoff G (mixStrategy B u i t) (mixStrategy B u i t)) = X at hdiv ⊢
    generalize fsum (2 ^ K) (fun t =>
      fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) = Y at hdiv ⊢
    generalize ((2 ^ K : Nat) : Rat) = Q at h2K_ne hdiv ⊢
    have heq : (X + Y - Q * r) / Q = X / Q + Y / Q - r := by grind
    grind
  have hweighted :
      r ≤ fsum m (fun i => lam i *
            (fsum (2 ^ K) (fun t =>
              payoff G (u i t) (mixStrategy B u i t) -
              payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) +
          fsum m (fun i => lam i *
            (fsum (2 ^ K) (fun t =>
              fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
              ((2 ^ K : Nat) : Rat))) := by
    have h1 : fsum m (fun i => lam i * r) ≤
        fsum m (fun i => lam i * (
          (fsum (2 ^ K) (fun t =>
            payoff G (u i t) (mixStrategy B u i t) -
            payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat)) +
          (fsum (2 ^ K) (fun t =>
            fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
            ((2 ^ K : Nat) : Rat)))) := by
      apply fsum_le; intro i
      have hhi := havg_i i
      have hm := Rat.mul_nonneg (hlam.1 i) (show 0 ≤
        ((fsum (2 ^ K) (fun t =>
          payoff G (u i t) (mixStrategy B u i t) -
          payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat)) +
        (fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
          ((2 ^ K : Nat) : Rat))) - r by grind)
      grind
    rw [fsum_mul_right, hlam.2] at h1
    have hsplit : fsum m (fun i => lam i * (
          (fsum (2 ^ K) (fun t =>
            payoff G (u i t) (mixStrategy B u i t) -
            payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat)) +
          (fsum (2 ^ K) (fun t =>
            fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
            ((2 ^ K : Nat) : Rat)))) =
        fsum m (fun i => lam i *
          (fsum (2 ^ K) (fun t =>
            payoff G (u i t) (mixStrategy B u i t) -
            payoff G (mixStrategy B u i t) (mixStrategy B u i t)) / ((2 ^ K : Nat) : Rat))) +
        fsum m (fun i => lam i *
          (fsum (2 ^ K) (fun t =>
            fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
            ((2 ^ K : Nat) : Rat))) := by
      rw [← fsum_add]; apply fsum_congr; intro i; grind
    rw [hsplit] at h1; grind
  -- Step 3: Coarser-scale variation bound (Lemma 3)
  have hvar := coarser_scale_variation_bound G hn lam B u hu r
    (fun b j t => runMultiscale_le_block G hn hm B x0 b j t)
  -- Step 4: Dyadic information bound on prediction error (Lemma 4)
  have herr_i : ∀ i : Fin m,
      fsum (2 ^ K) (fun t =>
        fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) ≤
      ((2 ^ K : Nat) : Rat) * (MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat))) := by
    intro i
    have hdiff_eq : ∀ t a,
        mixStrategy B u i t a - predMixStrategy B x0 u i t a =
        fsum m (fun c => causalOpVec K n (fun j => B j i c) x0 (u c) t a) := by
      intro t a
      unfold mixStrategy predMixStrategy causalOpVec
      rw [← fsum_sub]
      rw [fsum_congr K _ _ (fun j => by rw [← fsum_sub])]
      rw [fsum_swap K m]
      apply fsum_congr; intro c
      apply fsum_congr; intro j; grind
    have htri : ∀ t a,
        rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a) ≤
        fsum m (fun c => rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)) := by
      intro t a; rw [hdiff_eq t a]; exact rabs_fsum_le m _
    have h1 : fsum (2 ^ K) (fun t => fsum n (fun a =>
          rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) ≤
        fsum m (fun c => fsum (2 ^ K) (fun t => fsum n (fun a =>
          rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)))) := by
      have hle : fsum (2 ^ K) (fun t => fsum n (fun a =>
            rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) ≤
          fsum (2 ^ K) (fun t => fsum n (fun a =>
            fsum m (fun c => rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)))) :=
        fsum_le _ _ _ (fun t => fsum_le _ _ _ (fun a => htri t a))
      have hsw : fsum (2 ^ K) (fun t => fsum n (fun a =>
            fsum m (fun c => rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)))) =
          fsum m (fun c => fsum (2 ^ K) (fun t => fsum n (fun a =>
            rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)))) := by
        rw [fsum_congr (2 ^ K) _ _ (fun t => fsum_swap n m _), fsum_swap (2 ^ K) m]
      rw [← hsw]; exact hle
    have h2 : fsum m (fun c => fsum (2 ^ K) (fun t => fsum n (fun a =>
          rabs (causalOpVec K n (fun j => B j i c) x0 (u c) t a)))) ≤
        fsum m (fun _ => MB * (((2 ^ K : Nat) : Rat) * (562 + 320 * (dlog2Nat n : Rat)))) := by
      apply fsum_le; intro c
      exact dyadic_info_bound_scaled K n (fun j => B j i c) MB hMB0
        (fun j => by rw [rabs_of_nonneg (hB0 j i c)]; exact hBmax j i c)
        x0 hx0 (u c) (hu c)
    rw [fsum_const] at h2
    grind
  have herr_total :
      fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
          ((2 ^ K : Nat) : Rat))) ≤
      MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) := by
    have h2K_pos := pow2_pos_rat K
    have h2K_ne := pow2_ne_zero_rat K
    have h1 : fsum m (fun i => lam i *
        (fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
          ((2 ^ K : Nat) : Rat))) ≤
        fsum m (fun i => lam i * (MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)))) := by
      apply fsum_le; intro i
      have hi := herr_i i
      have hdiv : fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
          ((2 ^ K : Nat) : Rat) ≤ MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) := by
        have hd := rat_div_nonneg (show 0 ≤
          ((2 ^ K : Nat) : Rat) * (MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat))) -
          fsum (2 ^ K) (fun t =>
            fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) by grind) h2K_pos
        generalize ((2 ^ K : Nat) : Rat) = Q at h2K_ne hd ⊢
        generalize fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) = S at hd ⊢
        generalize MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) = E at hd ⊢
        have heq : (Q * E - S) / Q = E - S / Q := by grind
        grind
      have hm := Rat.mul_nonneg (hlam.1 i) (show 0 ≤
        MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) -
        fsum (2 ^ K) (fun t =>
          fsum n (fun a => rabs (mixStrategy B u i t a - predMixStrategy B x0 u i t a))) /
          ((2 ^ K : Nat) : Rat) by grind)
      grind
    rw [fsum_mul_right, hlam.2] at h1
    grind
  -- Step 5: Rearrange `r ≤ A_+ (1 - r) + B_+ + err` into `r ≤ (A_+ + B_+ + err) / (1 + A_+)`
  have hA0 := Apos_nonneg lam B
  have hden_pos : 0 < 1 + Apos lam B := by grind
  have hden_ne : 1 + Apos lam B ≠ 0 := by grind
  have hcomb : (1 + Apos lam B) * r ≤
      Apos lam B + Bpos lam B + MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) := by
    grind
  have hd := rat_div_nonneg (show 0 ≤
    (Apos lam B + Bpos lam B + MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat))) -
    (1 + Apos lam B) * r by grind) hden_pos
  generalize 1 + Apos lam B = D at hden_ne hd ⊢
  generalize Apos lam B + Bpos lam B + MB * (m : Rat) * (562 + 320 * (dlog2Nat n : Rat)) = N at hd ⊢
  have heq : (N - D * r) / D = N / D - r := by grind
  grind

end MultiscaleEquilibrium
