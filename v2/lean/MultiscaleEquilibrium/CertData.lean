/-
MultiscaleEquilibrium/CertData.lean — Section 6 & Appendix C 17-stream certificate
(`T = 69/200`, `v = 3/10`), exact knot/parameter verifications, pure-`Rat` continuous
score enclosure `0.166551857 < ρ < 0.166551858 < 1/6`, and zero-calculus curve
concavity / monotonicity lemmas for the discrete path construction.
-/
import Std.Tactic
import MultiscaleEquilibrium.FinSum
import MultiscaleEquilibrium.Dyadic
import MultiscaleEquilibrium.RankTwoAlgebra

namespace MultiscaleEquilibrium

/-! ### Part 1: Exact rational parameters and 17 knots -/

def certT : Rat := 69 / 200
def certV : Rat := 3 / 10
def certA : Rat := (1 - certT) * (2 - certT) / 2
def certM : Rat := certA * (2 - 2 * certA - 3 * certV + certV * certV) /
                   (2 * (1 - certV) * (1 - certV) * (1 - certV))
def certD : Rat := (certA - 1 / 2) / (2 * certM)
def certUd : Rat := certA / (1 - certD)

/-- Lower curve `h(u) = (u² - a u + d M) / (u² + M)` for `u ∈ [1/2, certUd]`. -/
def curveH (u : Rat) : Rat := (u * u - certA * u + certD * certM) / (u * u + certM)

/-- Exact algebraic derivative `h'(u) = (a u² + 2 (1 - d) M u - a M) / (u² + M)²`. -/
def curveH' (u : Rat) : Rat :=
  (certA * u * u + 2 * (1 - certD) * certM * u - certA * certM) /
  ((u * u + certM) * (u * u + certM))

/-- Upper curve `u(h) = a / (1 - h)` for `h ∈ [certD, certT]`. -/
def curveU (h : Rat) : Rat := certA / (1 - h)

/-- Exact algebraic derivative `h'(u) = (1 - h)² / a` on `[certD, certT]`. -/
def curveH'Upper (h : Rat) : Rat := (1 - h) * (1 - h) / certA

/-- The 17 knots `u_0, ..., u_16`. -/
def knotU (i : Fin 17) : Rat :=
  if i.val ≤ 10 then
    (1 : Rat) / 2 + (i.val : Rat) / 50
  else
    curveU ((27 : Rat) / 100 + (3 : Rat) / 200 * ((i.val - 11 : Nat) : Rat))

/-- The 17 knots `h_0, ..., h_16`. -/
def knotH (i : Fin 17) : Rat :=
  if i.val ≤ 10 then
    curveH ((1 : Rat) / 2 + (i.val : Rat) / 50)
  else
    (27 : Rat) / 100 + (3 : Rat) / 200 * ((i.val - 11 : Nat) : Rat)

/-- Exact `h'(u_i)` at each knot `i : Fin 17`. -/
def knotH' (i : Fin 17) : Rat :=
  if i.val ≤ 10 then curveH' (knotU i) else curveH'Upper (knotH i)

/-- Tangent slope `P_i = P(h_i²)` at knot `i`. -/
def knotP (i : Fin 17) : Rat := tangentP (knotH i) (knotU i) (knotH' i)

/-- Tangent intercept `J_i = J(h_i²)` at knot `i`. -/
def knotJ (i : Fin 17) : Rat := tangentJ (knotH i) (knotU i) (knotH' i)

/-- Auxiliary stream masses `q_i = P_{i-1} - P_i` (`i = 0..15` corresponds to paper `1..16`). -/
def certQ (i : Fin 16) : Rat := knotP i.castSucc - knotP i.succ

/-- Auxiliary stream second moments `s_i = J_i - J_{i-1}`. -/
def certS (i : Fin 16) : Rat := knotJ i.succ - knotJ i.castSucc

/-- Clipping thresholds `d_i = certD` for `i ≥ 13` (last 3 streams), `0` otherwise. -/
def certDclip (i : Fin 16) : Rat := if 13 ≤ i.val then certD else 0

/-- Eigenvector factors `k_i = 3 - 2 a - d_i`. -/
def certK (i : Fin 16) : Rat := 3 - 2 * certA - certDclip i

/-- Primary stream weight `b = (1 + ∑ k_i² q_i)⁻¹`. -/
def certB : Rat := 1 / (1 + fsum 16 (fun j => certK j * certK j * certQ j))

/-- Full 17-stream probability distribution `λ`. -/
def certLam : Fin 17 → Rat := rank2Lam certB certK certQ

/-- Continuous diagonal variation `A_+ = b (1/4 - J_16)`. -/
def certAplus : Rat := certB * ((1 : Rat) / 4 - knotJ ⟨16, by omega⟩)

/-- Exact integer witnesses `r_i = ⌊10^{12} √(q_i s_i)⌋` for `i : Fin 16`. -/
def certR (i : Fin 16) : Nat :=
  match i.val with
  | 0  => 15467294
  | 1  => 103517408
  | 2  => 277642772
  | 3  => 538134831
  | 4  => 884873133
  | 5  => 1317807522
  | 6  => 1836947396
  | 7  => 2442339860
  | 8  => 3134054167
  | 9  => 3912171603
  | 10 => 9095828277
  | 11 => 5326878424
  | 12 => 6350615859
  | 13 => 7551175308
  | 14 => 8959290109
  | _  => 10611531612

def certNscale : Nat := 1000000000000

def certBplusLo : Rat :=
  certB * fsum 16 (fun i => certK i * (certR i : Rat)) / (certNscale : Rat)

def certBplusHi : Rat :=
  certB * fsum 16 (fun i => certK i * ((certR i + 1 : Nat) : Rat)) / (certNscale : Rat)

/-! ### Part 2: Exact rational parameter & knot properties (pure kernel verification) -/

private theorem certA_val : certA = 43361 / 80000 := by
  unfold certA certT; grind

private theorem certM_val : certM = 183807279 / 2195200000 := by
  unfold certM certV; rw [certA_val]; grind

private theorem certD_val : certD = 46112920 / 183807279 := by
  unfold certD; rw [certA_val, certM_val]; grind

private theorem certUd_val : certUd = 7970067424719 / 11015548720000 := by
  unfold certUd; rw [certA_val, certD_val]; grind

private theorem cert_fsum16_telescope (f : Fin 17 → Rat) :
    fsum 16 (fun i => f i.castSucc - f i.succ) = f ⟨0, by omega⟩ - f ⟨16, by omega⟩ := by
  simp only [fsum, Fin.castSucc, Fin.succ, Fin.last]; grind

private theorem cert_fsum16_telescope_rev (f : Fin 17 → Rat) :
    fsum 16 (fun i => f i.succ - f i.castSucc) = f ⟨16, by omega⟩ - f ⟨0, by omega⟩ := by
  simp only [fsum, Fin.castSucc, Fin.succ, Fin.last]; grind

theorem cert_knots_endpoints :
    knotH ⟨0, by omega⟩ = 0 ∧
    knotU ⟨0, by omega⟩ = 1 / 2 ∧
    knotH ⟨13, by omega⟩ = certV ∧
    knotH ⟨16, by omega⟩ = certT ∧
    knotU ⟨16, by omega⟩ = 1 - certT / 2 ∧
    knotP ⟨0, by omega⟩ = 1 / 4 ∧
    knotP ⟨13, by omega⟩ = certM ∧
    knotP ⟨16, by omega⟩ = 0 ∧
    knotJ ⟨0, by omega⟩ = 0 ∧
    knotJ ⟨16, by omega⟩ = certT * certT * knotU ⟨16, by omega⟩ * (1 - knotU ⟨16, by omega⟩) ∧
    knotH ⟨10, by omega⟩ < certD ∧ certD < knotH ⟨11, by omega⟩ ∧
    knotU ⟨10, by omega⟩ < certUd ∧ certUd < knotU ⟨11, by omega⟩ ∧
    curveH certUd = certD ∧
    curveU certD = certUd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [knotP, knotJ, knotH', knotH, knotU, tangentP, tangentJ,
               curveH, curveH', curveU, curveH'Upper, certA_val, certM_val, certD_val, certUd_val,
               certT, certV]
    grind

private theorem certQ_sum_eq : fsum 16 certQ = 1 / 4 := by
  have h := cert_fsum16_telescope knotP
  unfold certQ
  rw [h, cert_knots_endpoints.2.2.2.2.2.1, cert_knots_endpoints.2.2.2.2.2.2.2.1]
  grind

private theorem certS_sum_eq : fsum 16 certS = knotJ ⟨16, by omega⟩ := by
  have h := cert_fsum16_telescope_rev knotJ
  unfold certS
  rw [h, cert_knots_endpoints.2.2.2.2.2.2.2.2.1]
  grind

private theorem certQ_tail3_eq :
    certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩ = certM := by
  unfold certQ
  have h13 := cert_knots_endpoints.2.2.2.2.2.2.1
  have h16 := cert_knots_endpoints.2.2.2.2.2.2.2.1
  simp only [Fin.castSucc, Fin.succ] at h13 h16 ⊢
  grind

private theorem certKQ_sum_eq : fsum 16 (fun j => certK j * certQ j) = 1 - certA := by
  have hsplit : fsum 16 (fun j => certK j * certQ j) =
      (3 - 2 * certA) * fsum 16 certQ -
      certD * (certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩) := by
    have hdiff : fsum 16 (fun j => certK j * certQ j) =
        fsum 16 (fun j => (3 - 2 * certA) * certQ j - certDclip j * certQ j) := by
      apply fsum_congr; intro j; unfold certK; grind
    rw [hdiff, fsum_sub, fsum_mul_left]
    have htail : fsum 16 (fun j => certDclip j * certQ j) =
        certD * (certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩) := by
      simp only [fsum, certDclip, Fin.val_last, Fin.val_castSucc]
      grind
    rw [htail]
  rw [hsplit, certQ_sum_eq, certQ_tail3_eq, certA_val, certM_val, certD_val]
  grind

private theorem certK2Q_sum_eq :
    fsum 16 (fun j => certK j * certK j * certQ j) =
      (3 - 2 * certA) * (3 - 2 * certA) * ((1 : Rat) / 4 - certM) +
      (3 - 2 * certA - certD) * (3 - 2 * certA - certD) * certM := by
  have hsplit : fsum 16 (fun j => certK j * certK j * certQ j) =
      (3 - 2 * certA) * (3 - 2 * certA) * fsum 16 certQ +
      ((3 - 2 * certA - certD) * (3 - 2 * certA - certD) - (3 - 2 * certA) * (3 - 2 * certA)) *
        (certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩) := by
    have h1 : fsum 16 (fun j => certK j * certK j * certQ j) =
        fsum 16 (fun j => (3 - 2 * certA) * (3 - 2 * certA) * certQ j +
          (certK j * certK j - (3 - 2 * certA) * (3 - 2 * certA)) * certQ j) := by
      apply fsum_congr; intro j; grind
    rw [h1, fsum_add, fsum_mul_left]
    have htail : fsum 16 (fun j => (certK j * certK j - (3 - 2 * certA) * (3 - 2 * certA)) * certQ j) =
        ((3 - 2 * certA - certD) * (3 - 2 * certA - certD) - (3 - 2 * certA) * (3 - 2 * certA)) *
          (certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩) := by
      simp only [fsum, certK, certDclip, Fin.val_last, Fin.val_castSucc]
      grind
    rw [htail]
  rw [hsplit, certQ_sum_eq, certQ_tail3_eq]
  grind

private theorem certB_val : certB = 1176366585600000000 / 2167473225531881677 := by
  unfold certB
  rw [certK2Q_sum_eq, certA_val, certM_val, certD_val]
  grind

theorem cert_params_basic :
    certA = 43361 / 80000 ∧
    certM = 183807279 / 2195200000 ∧
    certD = 46112920 / 183807279 ∧
    0 < certD ∧ certD < certV ∧ certV < certT ∧ certT < 1 ∧
    (1 : Rat) / 2 < certA ∧ certA < 1 ∧
    0 < certM ∧ certM < 1 / 4 ∧
    0 < certB ∧ certB < 1 ∧
    certB * (1 + fsum 16 (fun j => certK j * certK j * certQ j)) = 1 := by
  rw [certK2Q_sum_eq, certB_val, certA_val, certM_val, certD_val]
  unfold certV certT
  grind

private theorem forall_fin16 {P : Fin 16 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩)
    (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩)
    (h8 : P ⟨8, by omega⟩) (h9 : P ⟨9, by omega⟩) (h10 : P ⟨10, by omega⟩) (h11 : P ⟨11, by omega⟩)
    (h12 : P ⟨12, by omega⟩) (h13 : P ⟨13, by omega⟩) (h14 : P ⟨14, by omega⟩) (h15 : P ⟨15, by omega⟩) :
    ∀ i : Fin 16, P i := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, h => omega

private theorem forall_fin17 {P : Fin 17 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩)
    (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩) (h6 : P ⟨6, by omega⟩) (h7 : P ⟨7, by omega⟩)
    (h8 : P ⟨8, by omega⟩) (h9 : P ⟨9, by omega⟩) (h10 : P ⟨10, by omega⟩) (h11 : P ⟨11, by omega⟩)
    (h12 : P ⟨12, by omega⟩) (h13 : P ⟨13, by omega⟩) (h14 : P ⟨14, by omega⟩) (h15 : P ⟨15, by omega⟩)
    (h16 : P ⟨16, by omega⟩) :
    ∀ i : Fin 17, P i := by
  intro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | 16, _ => exact h16
  | _ + 17, h => omega

private def knotH_tab (i : Fin 17) : Rat := match i.val with
  | 0 => (0 : Rat)
  | 1 => (104927816 : Rat) / 3886946795
  | 2 => (218636432 : Rat) / 4119637995
  | 3 => (17953992 : Rat) / 229532105
  | 4 => (472396064 : Rat) / 4611362795
  | 5 => (122489416 : Rat) / 974079279
  | 6 => (761278896 : Rat) / 5138210795
  | 7 => (918891512 : Rat) / 5414805995
  | 8 => (1085284928 : Rat) / 5700181995
  | 9 => (1260459144 : Rat) / 5994338795
  | 10 => (288882832 : Rat) / 1259455279
  | 11 => (27 : Rat) / 100
  | 12 => (57 : Rat) / 200
  | 13 => (3 : Rat) / 10
  | 14 => (63 : Rat) / 200
  | 15 => (33 : Rat) / 100
  | _ => (69 : Rat) / 200

private def knotU_tab (i : Fin 17) : Rat := match i.val with
  | 0 => (1 : Rat) / 2
  | 1 => (13 : Rat) / 25
  | 2 => (27 : Rat) / 50
  | 3 => (14 : Rat) / 25
  | 4 => (29 : Rat) / 50
  | 5 => (3 : Rat) / 5
  | 6 => (31 : Rat) / 50
  | 7 => (16 : Rat) / 25
  | 8 => (33 : Rat) / 50
  | 9 => (17 : Rat) / 25
  | 10 => (7 : Rat) / 10
  | 11 => (43361 : Rat) / 58400
  | 12 => (43361 : Rat) / 57200
  | 13 => (43361 : Rat) / 56000
  | 14 => (43361 : Rat) / 54800
  | 15 => (43361 : Rat) / 53600
  | _ => (331 : Rat) / 400

private def knotHp_tab (i : Fin 17) : Rat := match i.val with
  | 0 => (1005374160 : Rat) / 732607279
  | 1 => (801917969962529840 : Rat) / 604334215486430881
  | 2 => (10733099218984240 : Rat) / 8380946770295121
  | 3 => (49417559371583760 : Rat) / 40040590291555579
  | 4 => (1010575743929633840 : Rat) / 850586673084408481
  | 5 => (361435794782116880 : Rat) / 316276813925719947
  | 6 => (1160128549310241840 : Rat) / 1056048406954181281
  | 7 => (1238039238821307440 : Rat) / 1172804958539517601
  | 8 => (439346484293182480 : Rat) / 433227663681629067
  | 9 => (1400129191484961840 : Rat) / 1437283903569682081
  | 10 => (1484308454637550640 : Rat) / 1586227599800967841
  | 11 => (42632 : Rat) / 43361
  | 12 => (40898 : Rat) / 43361
  | 13 => (39200 : Rat) / 43361
  | 14 => (37538 : Rat) / 43361
  | 15 => (35912 : Rat) / 43361
  | _ => (262 : Rat) / 331

private def knotP_tab (i : Fin 17) : Rat := match i.val with
  | 0 => (1 : Rat) / 4
  | 1 => (18206308876836863 : Rat) / 73061039537402500
  | 2 => (723845713212251 : Rat) / 2933609480407500
  | 3 => (364084312064231 : Rat) / 1500776219982500
  | 4 => (21793495298136833 : Rat) / 92071405241402500
  | 5 => (301630626871821 : Rat) / 1317185841042700
  | 6 => (7730519657999731 : Rat) / 35232281016467500
  | 7 => (23449414424563487 : Rat) / 112795120155002500
  | 8 => (7779871080769419 : Rat) / 40027923131667500
  | 9 => (2533483703971367 : Rat) / 14173643418822500
  | 10 => (870764482211777 : Rat) / 5409287371128100
  | 11 => (62049591 : Rat) / 497941760
  | 12 => (30829671 : Rat) / 292420700
  | 13 => (183807279 : Rat) / 2195200000
  | 14 => (15219711 : Rat) / 257135300
  | 15 => (12097719 : Rat) / 384976640
  | _ => (0 : Rat)

private def knotJ_tab (i : Fin 17) : Rat := match i.val with
  | 0 => (0 : Rat)
  | 1 => (105251380752622790896 : Rat) / 354980466836593662499984375
  | 2 => (1904379471714596769536 : Rat) / 407882556381789396549984375
  | 3 => (10018266597745317072 : Rat) / 430595406133157860203125
  | 4 => (38417995755063140478976 : Rat) / 530718315766964352649984375
  | 5 => (167437061563096979696 : Rat) / 962282575763911368159975
  | 6 => (11484688728432996631296 : Rat) / 32326944044872657369046875
  | 7 => (494819334978529052064496 : Rat) / 763454616027566082799984375
  | 8 => (931702377821675115708416 : Rat) / 855624175246406616849984375
  | 9 => (182449308310307740873584 : Rat) / 106202025764930181211109375
  | 10 => (4392897765174645051136 : Rat) / 1703188883798829432559975
  | 11 => (12086053286643 : Rat) / 2489708800000000
  | 12 => (118533098367153 : Rat) / 18714924800000000
  | 13 => (17983844667 : Rat) / 2195200000000
  | 14 => (173053758241287 : Rat) / 16456659200000000
  | 15 => (25806414360177 : Rat) / 1924883200000000
  | _ => (108736479 : Rat) / 6400000000

private theorem knotU_eq (i : Fin 17) : knotU i = knotU_tab i := by
  revert i; apply forall_fin17
  all_goals
    simp only [knotU, knotU_tab, curveU, certA_val]; grind

private theorem knotH_eq (i : Fin 17) : knotH i = knotH_tab i := by
  revert i; apply forall_fin17
  all_goals
    simp only [knotH, knotH_tab, curveH, certA_val, certM_val, certD_val]; grind

private theorem knotH'_eq (i : Fin 17) : knotH' i = knotHp_tab i := by
  revert i; apply forall_fin17
  all_goals
    simp only [knotH', knotU_eq, knotH_eq, knotU_tab, knotH_tab, knotHp_tab,
               curveH', curveH'Upper, certA_val, certM_val, certD_val]; grind

private theorem knotP_eq (i : Fin 17) : knotP i = knotP_tab i := by
  revert i; apply forall_fin17
  all_goals
    simp only [knotP, tangentP, knotH_eq, knotU_eq, knotH'_eq,
               knotH_tab, knotU_tab, knotHp_tab, knotP_tab]; grind

private theorem knotJ_eq (i : Fin 17) : knotJ i = knotJ_tab i := by
  revert i; apply forall_fin17
  all_goals
    simp only [knotJ, tangentJ, knotH_eq, knotU_eq, knotH'_eq,
               knotH_tab, knotU_tab, knotHp_tab, knotJ_tab]; grind

private theorem knot_pointwise (i : Fin 17) :
    ((1 : Rat) / 2 ≤ knotU i ∧ knotU i ≤ 1) ∧
    (0 ≤ knotH i ∧ knotH i ≤ certT) ∧
    0 < knotH' i ∧
    knotH i * knotH i * knotU i * (1 - knotU i) = knotH i * knotH i * knotP i + knotJ i := by
  revert i; apply forall_fin17
  all_goals
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp only [knotU_eq, knotH_eq, knotH'_eq, knotP_eq, knotJ_eq,
                 knotU_tab, knotH_tab, knotHp_tab, knotP_tab, knotJ_tab, certT]
      grind

private theorem knot_stepwise (i : Fin 16) :
    knotH i.castSucc < knotH i.succ ∧
    knotU i.castSucc < knotU i.succ ∧
    (1 : Rat) / 50 ≤ knotH i.succ := by
  revert i; apply forall_fin16
  all_goals
    refine ⟨?_, ?_, ?_⟩
    all_goals
      simp only [knotH_eq, knotU_eq, knotH_tab, knotU_tab, Fin.val_castSucc, Fin.val_succ]
      grind

theorem cert_knots_ordered :
    (∀ i : Fin 16, knotH i.castSucc < knotH i.succ) ∧
    (∀ i : Fin 16, knotU i.castSucc < knotU i.succ) ∧
    (∀ i : Fin 17, (1 : Rat) / 2 ≤ knotU i ∧ knotU i ≤ 1) ∧
    (∀ i : Fin 17, 0 ≤ knotH i ∧ knotH i ≤ certT) ∧
    (∀ i : Fin 17, 0 < knotH' i) ∧
    (∀ i : Fin 17, knotH i * knotH i * knotU i * (1 - knotU i) =
                   knotH i * knotH i * knotP i + knotJ i) ∧
    (∀ i : Fin 16, (1 : Rat) / 50 ≤ knotH i.succ) :=
  ⟨fun i => (knot_stepwise i).1,
   fun i => (knot_stepwise i).2.1,
   fun i => (knot_pointwise i).1,
   fun i => (knot_pointwise i).2.1,
   fun i => (knot_pointwise i).2.2.1,
   fun i => (knot_pointwise i).2.2.2,
   fun i => (knot_stepwise i).2.2⟩

theorem cert_breakpoint_tangent_ordering :
    let PdL := tangentP certD certUd (curveH' certUd)
    let JdL := tangentJ certD certUd (curveH' certUd)
    let PdR := tangentP certD certUd (curveH'Upper certD)
    let JdR := tangentJ certD certUd (curveH'Upper certD)
    0 < curveH' certUd ∧ 0 < curveH'Upper certD ∧
    knotP ⟨11, by omega⟩ ≤ PdL ∧ PdL ≤ knotP ⟨10, by omega⟩ ∧
    knotP ⟨11, by omega⟩ ≤ PdR ∧ PdR ≤ knotP ⟨10, by omega⟩ ∧
    knotJ ⟨10, by omega⟩ ≤ JdL ∧ JdL ≤ knotJ ⟨11, by omega⟩ ∧
    knotJ ⟨10, by omega⟩ ≤ JdR ∧ JdR ≤ knotJ ⟨11, by omega⟩ := by
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [knotP_eq, knotJ_eq, knotP_tab, knotJ_tab, tangentP, tangentJ,
               curveH', curveH'Upper, certA_val, certM_val, certD_val, certUd_val]
    grind

private theorem stream_pointwise (i : Fin 16) :
    (0 < certQ i ∧ certQ i ≤ 1 / 4) ∧
    0 < certS i ∧
    ((3 : Rat) / 2 ≤ certK i ∧ certK i ≤ 2) ∧
    (0 ≤ certDclip i ∧ certDclip i ≤ certD) ∧
    ((1 : Rat) / 2 ≤ certS i / (certQ i * knotH i.succ * knotH i.succ) ∧
      certS i / (certQ i * knotH i.succ * knotH i.succ) ≤ 1) ∧
    certS i / certQ i ≤ 1 / 4 ∧
    (8 : Rat) / 10000 ≤ certQ i := by
  revert i; apply forall_fin16
  all_goals
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp only [certQ, certS, certK, certDclip, knotP_eq, knotJ_eq, knotH_eq,
                 knotP_tab, knotJ_tab, knotH_tab, Fin.val_castSucc, Fin.val_succ,
                 certA_val, certD_val]
      grind

theorem cert_streams_basic :
    (∀ i : Fin 16, 0 < certQ i ∧ certQ i ≤ 1 / 4) ∧
    (∀ i : Fin 16, 0 < certS i) ∧
    (∀ i : Fin 16, (3 : Rat) / 2 ≤ certK i ∧ certK i ≤ 2) ∧
    (∀ i : Fin 16, certK i = 3 - 2 * certA - certDclip i) ∧
    (∀ i : Fin 16, 0 ≤ certDclip i ∧ certDclip i ≤ certD) ∧
    (∀ i : Fin 16, (1 : Rat) / 2 ≤ certS i / (certQ i * knotH i.succ * knotH i.succ) ∧
                   certS i / (certQ i * knotH i.succ * knotH i.succ) ≤ 1) ∧
    (∀ i : Fin 16, certS i / certQ i ≤ 1 / 4) ∧
    fsum 16 certQ = 1 / 4 ∧
    fsum 16 certS = knotJ ⟨16, by omega⟩ ∧
    fsum 16 (fun j => certK j * certQ j) = 1 - certA ∧
    certQ ⟨13, by omega⟩ + certQ ⟨14, by omega⟩ + certQ ⟨15, by omega⟩ = certM ∧
    (∀ i : Fin 16, (8 : Rat) / 10000 ≤ certQ i) :=
  ⟨fun i => (stream_pointwise i).1,
   fun i => (stream_pointwise i).2.1,
   fun i => (stream_pointwise i).2.2.1,
   fun _ => rfl,
   fun i => (stream_pointwise i).2.2.2.1,
   fun i => (stream_pointwise i).2.2.2.2.1,
   fun i => (stream_pointwise i).2.2.2.2.2.1,
   certQ_sum_eq,
   certS_sum_eq,
   certKQ_sum_eq,
   certQ_tail3_eq,
   fun i => (stream_pointwise i).2.2.2.2.2.2⟩

theorem certLam_isDist : isDist 17 certLam := by
  apply rank2Lam_isDist
  · have := cert_params_basic; grind
  · intro j; have := (cert_streams_basic.1 j).1; grind
  · exact cert_params_basic.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Exact witness verification for `r_i = ⌊10^{12} √(q_i s_i)⌋`. -/
theorem certR_bracket :
    ∀ i : Fin 16,
      ((certR i : Rat) / (certNscale : Rat)) * ((certR i : Rat) / (certNscale : Rat)) ≤
        certQ i * certS i ∧
      certQ i * certS i <
        (((certR i + 1 : Nat) : Rat) / (certNscale : Rat)) *
        (((certR i + 1 : Nat) : Rat) / (certNscale : Rat)) := by
  apply forall_fin16
  all_goals
    refine ⟨?_, ?_⟩
    all_goals
      simp only [certR, certNscale, certQ, certS, knotP_eq, knotJ_eq,
                 knotP_tab, knotJ_tab, Fin.val_castSucc, Fin.val_succ]
      grind

/-- **Theorem 4 (Exact continuous certificate score enclosure)**:
    For ANY sequence `σ : Fin 16 → Rat` of nonnegative numbers satisfying `σ_i² = q_i s_i`
    (i.e. `σ_i = √(q_i s_i)`), setting `B_+ = b ∑ k_i σ_i`, we have
      `0.166551857 < (certAplus + B_+) / (1 + certAplus) < 0.166551858 < 1 / 6`.
    Moreover, even with `10⁻⁶` diagonal and `2 × 10⁻⁶` off-diagonal slack, the ratio
    stays strictly below `16656 / 100000 < 1 / 6`. -/
theorem cert_score_numeric :
    (12646296472 : Rat) / 100000000000 < certAplus ∧
    certAplus < (12646296473 : Rat) / 100000000000 ∧
    (6115153405 : Rat) / 100000000000 < certBplusLo ∧
    certBplusHi < (6115153408 : Rat) / 100000000000 ∧
    (166551857 : Rat) / 1000000000 < (certAplus + certBplusLo) / (1 + certAplus) ∧
    (certAplus + certBplusHi) / (1 + certAplus) < (166551858 : Rat) / 1000000000 ∧
    (certAplus + (1 : Rat) / 1000000 + certBplusHi + (2 : Rat) / 1000000) /
      (1 + certAplus + (1 : Rat) / 1000000) < 16656 / 100000 ∧
    (16656 : Rat) / 100000 < 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [certAplus, certBplusLo, certBplusHi, certNscale, certB_val,
                   knotJ_eq, knotJ_tab, fsum, certK, certDclip, certR,
                   Fin.val_last, Fin.val_castSucc, certA_val, certD_val]
    grind

theorem cert_continuous_score_enclosure (σ : Fin 16 → Rat)
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ2 : ∀ i, σ i * σ i = certQ i * certS i) :
    let Bplus := certB * fsum 16 (fun i => certK i * σ i)
    (166551857 : Rat) / 1000000000 < (certAplus + Bplus) / (1 + certAplus) ∧
    (certAplus + Bplus) / (1 + certAplus) < (166551858 : Rat) / 1000000000 := by
  dsimp only []
  have hσ_lo : ∀ i : Fin 16, (certR i : Rat) / (certNscale : Rat) ≤ σ i := by
    intro i
    have hbr := (certR_bracket i).1
    have hsq := hσ2 i
    have hr0 : (0 : Rat) ≤ (certR i : Rat) / (certNscale : Rat) := by
      unfold certNscale
      exact rat_div_nonneg (by grind) (by grind)
    if hle : (certR i : Rat) / (certNscale : Rat) ≤ σ i then exact hle
    else
      have hp := Rat.mul_pos (show 0 < (certR i : Rat) / (certNscale : Rat) - σ i by grind)
                             (show 0 < (certR i : Rat) / (certNscale : Rat) + σ i by have := hσ0 i; grind)
      grind
  have hσ_hi : ∀ i : Fin 16, σ i ≤ ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) := by
    intro i
    have hbr := (certR_bracket i).2
    have hsq := hσ2 i
    have hr0 : (0 : Rat) ≤ ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) := by
      unfold certNscale
      exact rat_div_nonneg (by grind) (by grind)
    if hle : σ i ≤ ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) then exact hle
    else
      have hp := Rat.mul_pos (show 0 < σ i - ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) by grind)
                             (show 0 < σ i + ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) by have := hσ0 i; grind)
      grind
  have hB_lo : certBplusLo ≤ certB * fsum 16 (fun i => certK i * σ i) := by
    unfold certBplusLo
    have hN : (certNscale : Rat) ≠ 0 := by unfold certNscale; grind
    have hrew : certB * fsum 16 (fun i => certK i * (certR i : Rat)) / (certNscale : Rat) =
        certB * fsum 16 (fun i => certK i * ((certR i : Rat) / (certNscale : Rat))) := by
      have h1 : fsum 16 (fun i => certK i * ((certR i : Rat) / (certNscale : Rat))) =
          (1 / (certNscale : Rat)) * fsum 16 (fun i => certK i * (certR i : Rat)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [h1]; grind
    rw [hrew]
    have hsum : fsum 16 (fun i => certK i * ((certR i : Rat) / (certNscale : Rat))) ≤
        fsum 16 (fun i => certK i * σ i) := by
      apply fsum_le; intro i
      have hk := (cert_streams_basic.2.2.1 i).1
      have := Rat.mul_nonneg (show 0 ≤ certK i by grind)
        (show 0 ≤ σ i - (certR i : Rat) / (certNscale : Rat) by have := hσ_lo i; grind)
      grind
    have hb := cert_params_basic.2.2.2.2.2.2.2.2.2.2.2.1
    have := Rat.mul_nonneg (show 0 ≤ certB by grind)
      (show 0 ≤ fsum 16 (fun i => certK i * σ i) -
                fsum 16 (fun i => certK i * ((certR i : Rat) / (certNscale : Rat))) by grind)
    grind
  have hB_hi : certB * fsum 16 (fun i => certK i * σ i) ≤ certBplusHi := by
    unfold certBplusHi
    have hN : (certNscale : Rat) ≠ 0 := by unfold certNscale; grind
    have hrew : certB * fsum 16 (fun i => certK i * ((certR i + 1 : Nat) : Rat)) / (certNscale : Rat) =
        certB * fsum 16 (fun i => certK i * (((certR i + 1 : Nat) : Rat) / (certNscale : Rat))) := by
      have h1 : fsum 16 (fun i => certK i * (((certR i + 1 : Nat) : Rat) / (certNscale : Rat))) =
          (1 / (certNscale : Rat)) * fsum 16 (fun i => certK i * ((certR i + 1 : Nat) : Rat)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro i; grind
      rw [h1]; grind
    rw [hrew]
    have hsum : fsum 16 (fun i => certK i * σ i) ≤
        fsum 16 (fun i => certK i * (((certR i + 1 : Nat) : Rat) / (certNscale : Rat))) := by
      apply fsum_le; intro i
      have hk := (cert_streams_basic.2.2.1 i).1
      have := Rat.mul_nonneg (show 0 ≤ certK i by grind)
        (show 0 ≤ ((certR i + 1 : Nat) : Rat) / (certNscale : Rat) - σ i by have := hσ_hi i; grind)
      grind
    have hb := cert_params_basic.2.2.2.2.2.2.2.2.2.2.2.1
    have := Rat.mul_nonneg (show 0 ≤ certB by grind)
      (show 0 ≤ fsum 16 (fun i => certK i * (((certR i + 1 : Nat) : Rat) / (certNscale : Rat))) -
                fsum 16 (fun i => certK i * σ i) by grind)
    grind
  have hnum := cert_score_numeric
  have h1A_pos : 0 < 1 + certAplus := by grind
  have h1A_ne : 1 + certAplus ≠ 0 := by grind
  constructor
  · have hd := rat_div_nonneg (show 0 ≤ certB * fsum 16 (fun i => certK i * σ i) - certBplusLo by grind) h1A_pos
    generalize certB * fsum 16 (fun i => certK i * σ i) = Bp at hd hB_lo ⊢
    have heq : (Bp - certBplusLo) / (1 + certAplus) =
        (certAplus + Bp) / (1 + certAplus) - (certAplus + certBplusLo) / (1 + certAplus) := by grind
    grind
  · have hd := rat_div_nonneg (show 0 ≤ certBplusHi - certB * fsum 16 (fun i => certK i * σ i) by grind) h1A_pos
    generalize certB * fsum 16 (fun i => certK i * σ i) = Bp at hd hB_hi ⊢
    have heq : (certBplusHi - Bp) / (1 + certAplus) =
        (certAplus + certBplusHi) / (1 + certAplus) - (certAplus + Bp) / (1 + certAplus) := by grind
    grind

/-! ### Part 3: Zero-calculus curve concavity & monotonicity lemmas -/

/-- Exact rational equation `(1 - h) u² - a u + (d - h) M = 0` on the lower piece. -/
theorem curveH_eq (u : Rat) :
    (1 - curveH u) * (u * u) - certA * u + (certD - curveH u) * certM = 0 := by
  unfold curveH
  have hM : 0 < certM := cert_params_basic.2.2.2.2.2.2.2.2.2.1
  have hu2 : 0 ≤ u * u := by
    by_cases h : 0 ≤ u
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ -u by grind); grind
  have hden : u * u + certM ≠ 0 := by grind
  grind

/-- Exact positivity of `curveH' u` for all `u ≥ 1/2`. -/
theorem curveH'_pos {u : Rat} (hu : (1 : Rat) / 2 ≤ u) : 0 < curveH' u := by
  unfold curveH'
  have ha : certA = 43361 / 80000 := cert_params_basic.1
  have hM : certM = 183807279 / 2195200000 := cert_params_basic.2.1
  have hd : certD = 46112920 / 183807279 := cert_params_basic.2.2.1
  rw [ha, hM, hd]
  let t := u - 1 / 2
  have ht : 0 ≤ t := by dsimp only [t]; grind
  have ht2 : 0 ≤ t * t := Rat.mul_nonneg ht ht
  have hu_eq : u = 1 / 2 + t := by dsimp only [t]; grind
  rw [hu_eq]
  have hden : 0 < ((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000) *
                  ((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000) := by
    have h1 : 0 < (1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000 := by grind
    exact Rat.mul_pos h1 h1
  have hnum : 0 < 43361 / 80000 * (1 / 2 + t) * (1 / 2 + t) +
      2 * (1 - 46112920 / 183807279) * (183807279 / 2195200000) * (1 / 2 + t) -
      43361 / 80000 * (183807279 / 2195200000) := by grind
  have hinv : 0 < (1 : Rat) / (((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000) *
                               ((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000)) := by
    have h1 := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hden
    have h2 : (1 : Rat) / (((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000) *
                           ((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000)) ≠ 0 := by
      have : (((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000) *
              ((1 / 2 + t) * (1 / 2 + t) + 183807279 / 2195200000)) ≠ 0 := by grind
      grind
    grind
  have hprod := Rat.mul_pos hnum hinv
  grind

private theorem curveH_Q_nonneg (x y : Rat) (hx : (1 : Rat) / 2 ≤ x) (hy : (1 : Rat) / 2 ≤ y) :
    0 ≤ certA * x * x * y + (1 - certD) * certM * x * x +
        2 * (1 - certD) * certM * x * y -
        certA * certM * (2 * x + y) - (1 - certD) * certM * certM := by
  rw [certA_val, certM_val, certD_val]
  let tx := x - 1 / 2
  let ty := y - 1 / 2
  have htx : 0 ≤ tx := by dsimp only [tx]; grind
  have hty : 0 ≤ ty := by dsimp only [ty]; grind
  have htx2 : 0 ≤ tx * tx := Rat.mul_nonneg htx htx
  have htxy : 0 ≤ tx * ty := Rat.mul_nonneg htx hty
  have htx2y : 0 ≤ tx * tx * ty := Rat.mul_nonneg htx2 hty
  have hx_eq : x = 1 / 2 + tx := by dsimp only [tx]; grind
  have hy_eq : y = 1 / 2 + ty := by dsimp only [ty]; grind
  rw [hx_eq, hy_eq]; grind

/-- **Zero-calculus secant concavity of `curveH` on `[1/2, ∞)`**:
    For ALL `1/2 ≤ u₁ < u₂`, `0 < h'(u₂) ≤ (h(u₂) - h(u₁)) / (u₂ - u₁) ≤ h'(u₁)`
    (hence `curveH` is strictly increasing and strictly concave on `[1/2, ∞)`!). -/
theorem curveH_secant_concave {u₁ u₂ : Rat} (hu₁ : (1 : Rat) / 2 ≤ u₁) (hlt : u₁ < u₂) :
    curveH' u₂ * (u₂ - u₁) ≤ curveH u₂ - curveH u₁ ∧
    curveH u₂ - curveH u₁ ≤ curveH' u₁ * (u₂ - u₁) := by
  have hMpos : 0 < certM := cert_params_basic.2.2.2.2.2.2.2.2.2.1
  have hd1 : 0 < u₁ * u₁ + certM := by
    have := Rat.mul_nonneg (show 0 ≤ u₁ by grind) (show 0 ≤ u₁ by grind); grind
  have hd2 : 0 < u₂ * u₂ + certM := by
    have := Rat.mul_nonneg (show 0 ≤ u₂ by grind) (show 0 ≤ u₂ by grind); grind
  have hd1_ne : u₁ * u₁ + certM ≠ 0 := by grind
  have hd2_ne : u₂ * u₂ + certM ≠ 0 := by grind
  have hdu2 : 0 ≤ (u₂ - u₁) * (u₂ - u₁) := Rat.mul_nonneg (by grind) (by grind)
  constructor
  · have hq := curveH_Q_nonneg u₂ u₁ (by grind) hu₁
    have hd2sq : 0 < (u₂ * u₂ + certM) * (u₂ * u₂ + certM) := Rat.mul_pos hd2 hd2
    have hden : 0 < (u₁ * u₁ + certM) * ((u₂ * u₂ + certM) * (u₂ * u₂ + certM)) :=
      Rat.mul_pos hd1 hd2sq
    have hd2sq_ne : (u₂ * u₂ + certM) * (u₂ * u₂ + certM) ≠ 0 := by grind
    have hden_ne : (u₁ * u₁ + certM) * ((u₂ * u₂ + certM) * (u₂ * u₂ + certM)) ≠ 0 := by grind
    have hdiv := rat_div_nonneg (Rat.mul_nonneg hdu2 hq) hden
    have heq : (u₂ - u₁) * (u₂ - u₁) *
        (certA * u₂ * u₂ * u₁ + (1 - certD) * certM * u₂ * u₂ +
          2 * (1 - certD) * certM * u₂ * u₁ -
          certA * certM * (2 * u₂ + u₁) - (1 - certD) * certM * certM) /
        ((u₁ * u₁ + certM) * ((u₂ * u₂ + certM) * (u₂ * u₂ + certM))) =
        (curveH u₂ - curveH u₁) - curveH' u₂ * (u₂ - u₁) := by
      unfold curveH curveH'; grind
    grind
  · have hq := curveH_Q_nonneg u₁ u₂ hu₁ (by grind)
    have hd1sq : 0 < (u₁ * u₁ + certM) * (u₁ * u₁ + certM) := Rat.mul_pos hd1 hd1
    have hden : 0 < (u₂ * u₂ + certM) * ((u₁ * u₁ + certM) * (u₁ * u₁ + certM)) :=
      Rat.mul_pos hd2 hd1sq
    have hd1sq_ne : (u₁ * u₁ + certM) * (u₁ * u₁ + certM) ≠ 0 := by grind
    have hden_ne : (u₂ * u₂ + certM) * ((u₁ * u₁ + certM) * (u₁ * u₁ + certM)) ≠ 0 := by grind
    have hdiv := rat_div_nonneg (Rat.mul_nonneg hdu2 hq) hden
    have heq : (u₂ - u₁) * (u₂ - u₁) *
        (certA * u₁ * u₁ * u₂ + (1 - certD) * certM * u₁ * u₁ +
          2 * (1 - certD) * certM * u₁ * u₂ -
          certA * certM * (2 * u₁ + u₂) - (1 - certD) * certM * certM) /
        ((u₂ * u₂ + certM) * ((u₁ * u₁ + certM) * (u₁ * u₁ + certM))) =
        curveH' u₁ * (u₂ - u₁) - (curveH u₂ - curveH u₁) := by
      unfold curveH curveH'; grind
    grind

/-- **Zero-calculus secant concavity of `h(u) = 1 - a / u` on `[certD, certT]`**:
    For ALL `0 ≤ h₁ < h₂ < 1` with `u_k = curveU h_k`,
    `curveH'Upper h₂ * (u₂ - u₁) ≤ h₂ - h₁ ≤ curveH'Upper h₁ * (u₂ - u₁)`. -/
theorem curveU_secant_concave {h₁ h₂ : Rat} (_hh₁ : 0 ≤ h₁) (hlt : h₁ < h₂) (hh₂ : h₂ < 1) :
    let u₁ := curveU h₁
    let u₂ := curveU h₂
    u₁ < u₂ ∧
    curveH'Upper h₂ * (u₂ - u₁) ≤ h₂ - h₁ ∧
    h₂ - h₁ ≤ curveH'Upper h₁ * (u₂ - u₁) := by
  dsimp only []
  have ha_pos : 0 < certA := by have := cert_params_basic; grind
  have ha_ne : certA ≠ 0 := by grind
  have h1m1 : 0 < 1 - h₁ := by grind
  have h1m2 : 0 < 1 - h₂ := by grind
  have h1m1_ne : 1 - h₁ ≠ 0 := by grind
  have h1m2_ne : 1 - h₂ ≠ 0 := by grind
  have hdu : curveU h₂ - curveU h₁ = certA * (h₂ - h₁) / ((1 - h₁) * (1 - h₂)) := by
    unfold curveU; grind
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < certA * (h₂ - h₁) / ((1 - h₁) * (1 - h₂)) := by
      have hnum : 0 < certA * (h₂ - h₁) := Rat.mul_pos ha_pos (by grind)
      have hden : 0 < (1 - h₁) * (1 - h₂) := Rat.mul_pos h1m1 h1m2
      have hinv : 0 < (1 : Rat) / ((1 - h₁) * (1 - h₂)) := by
        have h1 := rat_div_nonneg (show 0 ≤ (1 : Rat) by grind) hden
        have h2 : (1 : Rat) / ((1 - h₁) * (1 - h₂)) ≠ 0 := by grind
        grind
      have hprod := Rat.mul_pos hnum hinv
      grind
    grind
  · have h1 : (h₂ - h₁) - curveH'Upper h₂ * (curveU h₂ - curveU h₁) =
        (h₂ - h₁) * (h₂ - h₁) / (1 - h₁) := by
      rw [hdu]; unfold curveH'Upper; grind
    have hnn := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ - h₁ by grind) (show 0 ≤ h₂ - h₁ by grind)) h1m1
    grind
  · have h1 : curveH'Upper h₁ * (curveU h₂ - curveU h₁) - (h₂ - h₁) =
        (h₂ - h₁) * (h₂ - h₁) / (1 - h₂) := by
      rw [hdu]; unfold curveH'Upper; grind
    have hnn := rat_div_nonneg (Rat.mul_nonneg (show 0 ≤ h₂ - h₁ by grind) (show 0 ≤ h₂ - h₁ by grind)) h1m2
    grind

/-- **Zero-calculus monotonicity of `(1 - h) u(h)` on Phase 1 (`h ∈ [certT, 1]`)**:
    For `certT ≤ h₂ ≤ h₁ ≤ 1`, `0 ≤ J ≤ knotJ 16`, and `R_k ≥ 1 - certT` satisfying
    `R_k² ≤ 1 - 4 J / h_k² ≤ R_k² + ε` (`0 ≤ ε`), setting `u_k = (1 + R_k) / 2`, we have:
      `(1 - h₁) u₁ ≤ (1 - h₂) u₂ + ε`. -/
theorem upper_w_almost_mono {h₁ h₂ J R₁ R₂ ε : Rat}
    (hT : certT ≤ h₂) (h12 : h₂ ≤ h₁) (h1 : h₁ ≤ 1)
    (_hJ0 : 0 ≤ J) (hJ_hi : J ≤ knotJ ⟨16, by omega⟩)
    (hR1_lo : 1 - certT ≤ R₁) (hR2_lo : 1 - certT ≤ R₂)
    (hR1_sq : R₁ * R₁ ≤ 1 - 4 * J / (h₁ * h₁))
    (hR2_sq : 1 - 4 * J / (h₂ * h₂) ≤ R₂ * R₂ + ε)
    (hε : 0 ≤ ε) :
    (1 - h₁) * ((1 + R₁) / 2) ≤ (1 - h₂) * ((1 + R₂) / 2) + ε := by
  have hT_val : certT = 69 / 200 := rfl
  have hJ16_eq : 4 * knotJ ⟨16, by omega⟩ = certT * certT * certT * (2 - certT) := by
    rw [cert_knots_endpoints.2.2.2.2.2.2.2.2.2.1, cert_knots_endpoints.2.2.2.2.1]
    grind
  have hh2_pos : 0 < h₂ := by grind
  have hh1_pos : 0 < h₁ := by grind
  have hRsum_pos : 0 < R₁ + R₂ := by grind
  have hRsum_ge : 2 * (1 - certT) ≤ R₁ + R₂ := by grind
  have h1pR2_ge : 2 - certT ≤ 1 + R₂ := by grind
  have hRdiff_sq : R₁ * R₁ - R₂ * R₂ ≤
      4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂)) + ε := by
    have hh1_sq : h₁ * h₁ ≠ 0 := by have := Rat.mul_pos hh1_pos hh1_pos; grind
    have hh2_sq : h₂ * h₂ ≠ 0 := by have := Rat.mul_pos hh2_pos hh2_pos; grind
    have heq : (1 - 4 * J / (h₁ * h₁)) - (1 - 4 * J / (h₂ * h₂)) =
        4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂)) := by grind
    grind
  -- Multiply `(1 + R₂) * (R₁ + R₂) ≥ 2 (2 - T)(1 - T)` and `T³ (1 - h₁) (h₁ + h₂) ≤ 2 (1 - T) h₁² h₂²`
  have hT3_le : certT * certT * certT ≤ h₁ * (h₂ * h₂) := by
    have a := Rat.mul_nonneg (show 0 ≤ certT by grind) (show 0 ≤ h₂ - certT by grind)
    have b := Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₂ - certT by grind)
    have hT2 : certT * certT ≤ h₂ * h₂ := by grind
    have c := Rat.mul_nonneg (show 0 ≤ certT * certT by exact Rat.mul_nonneg (by grind) (by grind))
      (show 0 ≤ h₁ - certT by grind)
    have d := Rat.mul_nonneg (show 0 ≤ h₁ by grind) (show 0 ≤ h₂ * h₂ - certT * certT by grind)
    grind
  have hkey : 4 * J * (1 - h₁) * (h₁ + h₂) ≤
      (h₁ * h₁) * (h₂ * h₂) * (1 + R₂) * (R₁ + R₂) := by
    have h1 : 4 * J ≤ certT * certT * certT * (2 - certT) := by grind
    have h2 : certT * certT * certT * (1 - h₁) * (h₁ + h₂) ≤
        2 * (1 - certT) * ((h₁ * h₁) * (h₂ * h₂)) := by
      have p1 : (1 - h₁) * (h₁ + h₂) ≤ (1 - certT) * (2 * h₁) := by
        have a := Rat.mul_nonneg (show 0 ≤ (1 - certT) - (1 - h₁) by grind) (show 0 ≤ h₁ + h₂ by grind)
        have b := Rat.mul_nonneg (show 0 ≤ 1 - certT by grind) (show 0 ≤ 2 * h₁ - (h₁ + h₂) by grind)
        grind
      have p2 := Rat.mul_nonneg (show 0 ≤ h₁ * (h₂ * h₂) - certT * certT * certT by grind)
        (Rat.mul_nonneg (show 0 ≤ 1 - h₁ by grind) (show 0 ≤ h₁ + h₂ by grind))
      have p3 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₁ by grind) (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₂ by grind)))
        (show 0 ≤ (1 - certT) * (2 * h₁) - (1 - h₁) * (h₁ + h₂) by grind)
      grind
    have h3 : 2 * (2 - certT) * (1 - certT) ≤ (1 + R₂) * (R₁ + R₂) := by
      have a := Rat.mul_nonneg (show 0 ≤ (1 + R₂) - (2 - certT) by grind) (show 0 ≤ R₁ + R₂ by grind)
      have b := Rat.mul_nonneg (show 0 ≤ 2 - certT by grind) (show 0 ≤ (R₁ + R₂) - 2 * (1 - certT) by grind)
      grind
    have h4 : 4 * J * (1 - h₁) * (h₁ + h₂) ≤
        (2 - certT) * (2 * (1 - certT) * ((h₁ * h₁) * (h₂ * h₂))) := by
      have a := Rat.mul_nonneg (show 0 ≤ certT * certT * certT * (2 - certT) - 4 * J by grind)
        (Rat.mul_nonneg (show 0 ≤ 1 - h₁ by grind) (show 0 ≤ h₁ + h₂ by grind))
      have b := Rat.mul_nonneg (show 0 ≤ 2 - certT by grind)
        (show 0 ≤ 2 * (1 - certT) * ((h₁ * h₁) * (h₂ * h₂)) - certT * certT * certT * (1 - h₁) * (h₁ + h₂) by grind)
      grind
    have h5 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ h₁ by grind) (show 0 ≤ h₁ by grind))
        (Rat.mul_nonneg (show 0 ≤ h₂ by grind) (show 0 ≤ h₂ by grind)))
      (show 0 ≤ (1 + R₂) * (R₁ + R₂) - 2 * (2 - certT) * (1 - certT) by grind)
    grind
  -- Now divide `hkey` by `(h₁² h₂²) (R₁ + R₂) > 0` and combine with `hRdiff_sq`
  have hden_pos : 0 < (h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂) :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) (Rat.mul_pos hh2_pos hh2_pos)) hRsum_pos
  have hden_ne : (h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂) ≠ 0 := by grind
  have hRsum_ne : R₁ + R₂ ≠ 0 := by grind
  have hhsq_ne : (h₁ * h₁) * (h₂ * h₂) ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos hh1_pos hh1_pos) (Rat.mul_pos hh2_pos hh2_pos); grind
  have hdiv := rat_div_nonneg
    (show 0 ≤ (h₁ * h₁) * (h₂ * h₂) * (1 + R₂) * (R₁ + R₂) - 4 * J * (1 - h₁) * (h₁ + h₂) by grind)
    hden_pos
  have hdiv_eq : ((h₁ * h₁) * (h₂ * h₂) * (1 + R₂) * (R₁ + R₂) - 4 * J * (1 - h₁) * (h₁ + h₂)) /
      ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) =
      (1 + R₂) - 4 * J * (1 - h₁) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) := by grind
  have hstep1 : 4 * J * (1 - h₁) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) ≤ 1 + R₂ := by grind
  have hstep2 := Rat.mul_nonneg (show 0 ≤ h₁ - h₂ by grind)
    (show 0 ≤ (1 + R₂) - 4 * J * (1 - h₁) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) by grind)
  -- `R₁ - R₂ = (R₁² - R₂²) / (R₁ + R₂) ≤ 4 J (h₁ - h₂)(h₁ + h₂) / (h₁² h₂² (R₁ + R₂)) + ε / (R₁ + R₂)`
  have hRdiff_lin : R₁ - R₂ ≤
      4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) + ε / (R₁ + R₂) := by
    have hd := rat_div_nonneg
      (show 0 ≤ 4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂)) + ε - (R₁ * R₁ - R₂ * R₂) by grind)
      hRsum_pos
    have heq : (4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂)) + ε - (R₁ * R₁ - R₂ * R₂)) / (R₁ + R₂) =
        4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) + ε / (R₁ + R₂) - (R₁ - R₂) := by
      grind
    grind
  have hε_bound : (1 - h₁) * (ε / (R₁ + R₂)) ≤ 2 * ε := by
    -- `1 - h₁ ≤ 1 - certT` and `R₁ + R₂ ≥ 2(1 - certT)`, so `(1 - h₁) / (R₁ + R₂) ≤ 1/2 ≤ 2`!
    have hd := rat_div_nonneg (show 0 ≤ 2 * (R₁ + R₂) - (1 - h₁) by grind) hRsum_pos
    have heq : (2 * (R₁ + R₂) - (1 - h₁)) / (R₁ + R₂) = 2 - (1 - h₁) / (R₁ + R₂) := by grind
    have hmul := Rat.mul_nonneg (show 0 ≤ 2 - (1 - h₁) / (R₁ + R₂) by grind) hε
    have heq2 : (1 - h₁) * (ε / (R₁ + R₂)) = ((1 - h₁) / (R₁ + R₂)) * ε := by grind
    grind
  have hmul1 := Rat.mul_nonneg (show 0 ≤ 1 - h₁ by grind)
    (show 0 ≤ 4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂)) + ε / (R₁ + R₂) - (R₁ - R₂) by grind)
  have heq3 : (1 - h₁) * (4 * J * (h₁ - h₂) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂))) =
      (h₁ - h₂) * (4 * J * (1 - h₁) * (h₁ + h₂) / ((h₁ * h₁) * (h₂ * h₂) * (R₁ + R₂))) := by grind
  grind

end MultiscaleEquilibrium
