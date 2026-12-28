/-
SymmetricNash/Poly.lean — Pure-stdlib exact polynomial algebra, exact rational integration,
zero-calculus universal rational integral positivity, 1D Bernstein positivity certificates,
and 2D trapezoid/rectangle polynomial integration over `Rat`.

Zero Mathlib, zero `Real`, zero `sorry`, zero `native_decide`.
-/
import SymmetricNash.FinSum

namespace SymmetricNash

/-- Univariate polynomial over `Rat` in ascending monomial order:
`[c_0, c_1, ..., c_d]` represents `c_0 + c_1 x + ... + c_d x^d`. -/
abbrev Poly := List Rat

namespace Poly

/-! ### Elementary `Rat` Inequality and Power Helpers -/

theorem rat_mul_le_mul_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have := Rat.mul_nonneg hc (show 0 ≤ b - a by grind)
  grind

theorem rat_mul_le_mul_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have := Rat.mul_nonneg (show 0 ≤ b - a by grind) hc
  grind

theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := rat_mul_le_mul_left ha hcd
  have h2 : a * d ≤ b * d := rat_mul_le_mul_right hd hab
  grind

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => grind
  | succ n ih =>
    have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    grind

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ m =>
    have h0 := rat_natCast_nonneg m
    have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
    grind

theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  induction h with
  | refl => grind
  | @step k _ ih =>
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

/-- Rational absolute value. -/
def ratAbs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem ratAbs_nonneg (x : Rat) : 0 ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

theorem ratAbs_neg (x : Rat) : ratAbs (-x) = ratAbs x := by
  unfold ratAbs; split <;> split <;> grind

theorem neg_ratAbs_le (x : Rat) : -ratAbs x ≤ x := by
  unfold ratAbs; split <;> grind

theorem le_ratAbs (x : Rat) : x ≤ ratAbs x := by
  unfold ratAbs; split <;> grind

theorem ratAbs_le_iff (x b : Rat) : ratAbs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold ratAbs; split <;> grind

theorem ratAbs_add (x y : Rat) : ratAbs (x + y) ≤ ratAbs x + ratAbs y := by
  unfold ratAbs; split <;> split <;> split <;> grind

theorem ratAbs_mul (x y : Rat) : ratAbs (x * y) = ratAbs x * ratAbs y := by
  unfold ratAbs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : 0 ≤ -y := by grind
    have hxy' : 0 ≤ x * (-y) := Rat.mul_nonneg hx hy'
    have hxy : x * y ≤ 0 := by grind
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hn : ¬ 0 ≤ x * y := by grind
      simp [hx, hy, hn]; grind
  · have hx' : 0 ≤ -x := by grind
    have hxy' : 0 ≤ (-x) * y := Rat.mul_nonneg hx' hy
    have hxy : x * y ≤ 0 := by grind
    by_cases h0 : x * y = 0
    · simp [hx, hy, h0]; grind
    · have hn : ¬ 0 ≤ x * y := by grind
      simp [hx, hy, hn]; grind
  · have hx' : 0 ≤ -x := by grind
    have hy' : 0 ≤ -y := by grind
    have hxy' : 0 ≤ (-x) * (-y) := Rat.mul_nonneg hx' hy'
    have hxy : 0 ≤ x * y := by grind
    simp [hx, hy, hxy]; grind

/-- Elementary recursive natural-exponent power over `Rat`. -/
def rpow (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => x * rpow x k

@[simp] theorem rpow_zero (x : Rat) : rpow x 0 = 1 := rfl
@[simp] theorem rpow_succ (x : Rat) (k : Nat) : rpow x (k + 1) = x * rpow x k := rfl
@[simp] theorem rpow_one (x : Rat) : rpow x 1 = x := by simp [rpow]

theorem rpow_add (x : Rat) (m n : Nat) : rpow x (m + n) = rpow x m * rpow x n := by
  induction m with
  | zero => simp [rpow]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1, rpow_succ, rpow_succ, ih]
    grind

theorem rpow_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ rpow x k := by
  induction k with
  | zero => simp [rpow]; grind
  | succ k ih => rw [rpow_succ]; exact Rat.mul_nonneg hx ih

theorem ratAbs_rpow (x : Rat) (k : Nat) : ratAbs (rpow x k) = rpow (ratAbs x) k := by
  induction k with
  | zero => unfold ratAbs rpow; grind
  | succ k ih => rw [rpow_succ, rpow_succ, ratAbs_mul, ih]

theorem rpow_le_rpow {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (k : Nat) :
    rpow x k ≤ rpow y k := by
  induction k with
  | zero => simp [rpow]
  | succ k ih =>
    rw [rpow_succ, rpow_succ]
    exact rat_mul_le_mul hx (rpow_nonneg (by grind) k) hxy ih

theorem rpow_mono_exp {R : Rat} (hR : 1 ≤ R) {j k : Nat} (hjk : j ≤ k) :
    rpow R j ≤ rpow R k := by
  induction hjk with
  | refl => grind
  | @step m _ ih =>
    rw [rpow_succ]
    have hm := rpow_nonneg (show 0 ≤ R by grind) m
    have hstep := rat_mul_le_mul_right hm hR
    grind

theorem intCast_ofNat_eq_natCast (m : Nat) : ((Int.ofNat m : Int) : Rat) = (m : Rat) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hA : ((Int.ofNat (m + 1) : Int) : Rat) = ((Int.ofNat m : Int) : Rat) + 1 := by
      have : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      rw [this]; grind
    have hB : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
    grind

theorem rat_archimedean (q : Rat) : ∃ N : Nat, 0 < N ∧ q < (N : Rat) := by
  refine ⟨q.ceil.toNat + 1, by omega, ?_⟩
  have h1 : q ≤ (q.ceil : Rat) := Rat.le_ceil
  have h2 : (q.ceil : Rat) ≤ (q.ceil.toNat : Rat) := by
    cases h : q.ceil with
    | ofNat m =>
      have hto : (Int.ofNat m).toNat = m := rfl
      rw [hto, intCast_ofNat_eq_natCast]
      grind
    | negSucc m =>
      have hto : (Int.negSucc m).toNat = 0 := rfl
      rw [hto]
      have hneg : ((Int.negSucc m : Int) : Rat) = -((m + 1 : Nat) : Rat) := by
        rw [Int.negSucc_eq]
        have hnat := intCast_ofNat_eq_natCast (m + 1)
        grind
      rw [hneg]
      have := rat_natCast_nonneg (m + 1)
      grind
  have h3 : ((q.ceil.toNat + 1 : Nat) : Rat) = (q.ceil.toNat : Rat) + 1 := by grind
  grind

/-! ### Univariate Polynomial Operations & Exact Algebra -/

/-- Evaluate `p` at `x : Rat` via Horner's rule. -/
def eval : Poly → Rat → Rat
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

@[simp] theorem eval_nil (x : Rat) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (c : Rat) (cs : Poly) (x : Rat) :
    eval (c :: cs) x = c + x * eval cs x := rfl

/-- Constant polynomial `c`. -/
def const (c : Rat) : Poly := [c]

@[simp] theorem eval_const (c x : Rat) : eval (const c) x = c := by
  simp [const]; grind

/-- Affine polynomial `a + b * x`. -/
def affine (a b : Rat) : Poly := [a, b]

@[simp] theorem eval_affine (a b x : Rat) : eval (affine a b) x = a + b * x := by
  simp [affine]; grind

/-- Addition of polynomials. -/
def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

theorem eval_add (p q : Poly) (x : Rat) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add]; grind
  | cons a as ih =>
    cases q with
    | nil => simp [add]; grind
    | cons b bs =>
      simp only [add, eval_cons, ih bs]
      grind

/-- Scalar multiplication `c * p`. -/
def scale (c : Rat) : Poly → Poly
  | [] => []
  | a :: as => (c * a) :: scale c as

theorem eval_scale (c : Rat) (p : Poly) (x : Rat) :
    eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale]
  | cons a as ih =>
    simp only [scale, eval_cons, ih]
    grind

/-- Negation `-p`. -/
def neg (p : Poly) : Poly := scale (-1) p

theorem eval_neg (p : Poly) (x : Rat) : eval (neg p) x = -eval p x := by
  unfold neg; rw [eval_scale]; grind

/-- Subtraction `p - q`. -/
def sub (p q : Poly) : Poly := add p (neg q)

theorem eval_sub (p q : Poly) (x : Rat) : eval (sub p q) x = eval p x - eval q x := by
  unfold sub; rw [eval_add, eval_neg]; grind

/-- Multiplication `p * q`. -/
def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

theorem eval_mul (p q : Poly) (x : Rat) :
    eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul]
  | cons a as ih =>
    simp only [mul, eval_add, eval_scale, eval_cons, ih]
    grind

/-- Exact algebraic derivative `p'` via `(c + x * cs)' = cs + x * cs'`. -/
def deriv : Poly → Poly
  | [] => []
  | _ :: cs => add cs (0 :: deriv cs)

@[simp] theorem deriv_nil : deriv [] = [] := rfl
@[simp] theorem deriv_cons (c : Rat) (cs : Poly) : deriv (c :: cs) = add cs (0 :: deriv cs) := rfl

theorem eval_deriv_add (p q : Poly) (x : Rat) :
    eval (deriv (add p q)) x = eval (deriv p) x + eval (deriv q) x := by
  induction p generalizing q with
  | nil => simp [add]; grind
  | cons a as ih =>
    cases q with
    | nil => simp [add]; grind
    | cons b bs =>
      simp only [add, deriv_cons, eval_add, eval_cons, ih bs]
      grind

theorem eval_deriv_scale (c : Rat) (p : Poly) (x : Rat) :
    eval (deriv (scale c p)) x = c * eval (deriv p) x := by
  induction p with
  | nil => simp [scale]
  | cons a as ih =>
    simp only [scale, deriv_cons, eval_add, eval_scale, eval_cons, ih]
    grind

theorem eval_deriv_neg (p : Poly) (x : Rat) :
    eval (deriv (neg p)) x = -eval (deriv p) x := by
  unfold neg; rw [eval_deriv_scale]; grind

theorem eval_deriv_sub (p q : Poly) (x : Rat) :
    eval (deriv (sub p q)) x = eval (deriv p) x - eval (deriv q) x := by
  unfold sub; rw [eval_deriv_add, eval_deriv_neg]; grind

/-- Algebraic product rule `(p * q)' = p' * q + p * q'`. -/
theorem eval_deriv_mul (p q : Poly) (x : Rat) :
    eval (deriv (mul p q)) x = eval (deriv p) x * eval q x + eval p x * eval (deriv q) x := by
  induction p with
  | nil => simp [mul]; grind
  | cons a as ih =>
    simp only [mul, eval_deriv_add, eval_deriv_scale, deriv_cons, eval_add, eval_cons, eval_mul, ih]
    grind

/-- Polynomial composition `p(q(x))` via Horner's rule. -/
def compose : Poly → Poly → Poly
  | [], _ => []
  | c :: cs, q => add [c] (mul q (compose cs q))

theorem eval_compose (p q : Poly) (x : Rat) :
    eval (compose p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [compose]
  | cons c cs ih =>
    simp only [compose, eval_add, eval_cons, eval_nil, eval_mul, ih]
    grind

/-- Affine substitution `p(a + b * x)`. -/
def composeLinear (p : Poly) (a b : Rat) : Poly :=
  compose p (affine a b)

theorem eval_composeLinear (p : Poly) (a b x : Rat) :
    eval (composeLinear p a b) x = eval p (a + b * x) := by
  unfold composeLinear; rw [eval_compose, eval_affine]

/-- Chain rule for affine composition `(p(a + b * x))' = b * p'(a + b * x)`. -/
theorem eval_deriv_composeLinear (p : Poly) (a b x : Rat) :
    eval (deriv (composeLinear p a b)) x = b * eval (deriv p) (a + b * x) := by
  induction p with
  | nil => simp [composeLinear, compose]
  | cons c cs ih =>
    change eval (deriv (add [c] (mul (affine a b) (composeLinear cs a b)))) x =
      b * eval (add cs (0 :: deriv cs)) (a + b * x)
    rw [eval_deriv_add, eval_deriv_mul, eval_composeLinear, ih]
    have h1 : eval (deriv [c]) x = 0 := by simp [deriv, add]; grind
    have h2 : eval (deriv (affine a b)) x = b := by simp [affine, deriv, add]; grind
    rw [h1, h2, eval_affine, eval_add, eval_cons]
    grind

/-! ### Exact Algebraic Antiderivative and Definite Integral -/

/-- Auxiliary shifted antiderivative: divides coefficient `j` by `(k + 1 + j)`. -/
def antiderivAux (k : Nat) : Poly → Poly
  | [] => []
  | c :: cs => (c / ((k + 1 : Nat) : Rat)) :: antiderivAux (k + 1) cs

/-- Exact antiderivative `P(x) = ∫_0^x p(t) dt` with `P(0) = 0`. -/
def antideriv (p : Poly) : Poly := 0 :: antiderivAux 0 p

/-- Exact definite integral `∫_a^b p(t) dt = P(b) - P(a)`. -/
def int (p : Poly) (a b : Rat) : Rat :=
  eval (antideriv p) b - eval (antideriv p) a

@[simp] theorem eval_antideriv_zero (p : Poly) : eval (antideriv p) 0 = 0 := by
  simp [antideriv]; grind

theorem eval_antiderivAux_add (k : Nat) (p q : Poly) (x : Rat) :
    eval (antiderivAux k (add p q)) x = eval (antiderivAux k p) x + eval (antiderivAux k q) x := by
  induction p generalizing k q with
  | nil => simp [add, antiderivAux]; grind
  | cons a as ih =>
    cases q with
    | nil => simp [add, antiderivAux]; grind
    | cons b bs =>
      simp only [add, antiderivAux, eval_cons, ih (k + 1) bs]
      have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
      have hnz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      grind

theorem eval_antiderivAux_scale (k : Nat) (c : Rat) (p : Poly) (x : Rat) :
    eval (antiderivAux k (scale c p)) x = c * eval (antiderivAux k p) x := by
  induction p generalizing k with
  | nil => simp [scale, antiderivAux]
  | cons a as ih =>
    simp only [scale, antiderivAux, eval_cons, ih (k + 1)]
    grind

theorem eval_antideriv_add (p q : Poly) (x : Rat) :
    eval (antideriv (add p q)) x = eval (antideriv p) x + eval (antideriv q) x := by
  simp only [antideriv, eval_cons, eval_antiderivAux_add]; grind

theorem eval_antideriv_scale (c : Rat) (p : Poly) (x : Rat) :
    eval (antideriv (scale c p)) x = c * eval (antideriv p) x := by
  simp only [antideriv, eval_cons, eval_antiderivAux_scale]; grind

theorem eval_antideriv_neg (p : Poly) (x : Rat) :
    eval (antideriv (neg p)) x = -eval (antideriv p) x := by
  unfold neg; rw [eval_antideriv_scale]; grind

theorem eval_antideriv_sub (p q : Poly) (x : Rat) :
    eval (antideriv (sub p q)) x = eval (antideriv p) x - eval (antideriv q) x := by
  unfold sub; rw [eval_antideriv_add, eval_antideriv_neg]; grind

theorem int_zero (a b : Rat) : int [] a b = 0 := by
  simp [int, antideriv, antiderivAux]; grind

theorem int_const (c a b : Rat) : int (const c) a b = c * (b - a) := by
  simp [int, const, antideriv, antiderivAux]; grind

theorem int_add (p q : Poly) (a b : Rat) :
    int (add p q) a b = int p a b + int q a b := by
  unfold int; rw [eval_antideriv_add, eval_antideriv_add]; grind

theorem int_scale (c : Rat) (p : Poly) (a b : Rat) :
    int (scale c p) a b = c * int p a b := by
  unfold int; rw [eval_antideriv_scale, eval_antideriv_scale]; grind

theorem int_neg (p : Poly) (a b : Rat) : int (neg p) a b = -int p a b := by
  unfold int; rw [eval_antideriv_neg, eval_antideriv_neg]; grind

theorem int_sub (p q : Poly) (a b : Rat) :
    int (sub p q) a b = int p a b - int q a b := by
  unfold int; rw [eval_antideriv_sub, eval_antideriv_sub]; grind

theorem int_split (p : Poly) (a m b : Rat) :
    int p a m + int p m b = int p a b := by
  unfold int; grind

theorem int_self (p : Poly) (a : Rat) : int p a a = 0 := by
  unfold int; grind

/-- Core algebraic identity: `antiderivAux k ((k+1)*q + x*q')` evaluates to `q(x)`. -/
theorem eval_antiderivAux_deriv_combo (k : Nat) (q : Poly) (x : Rat) :
    eval (antiderivAux k (add (scale ((k + 1 : Nat) : Rat) q) (0 :: deriv q))) x = eval q x := by
  induction q generalizing k with
  | nil => simp [scale, deriv, add, antiderivAux]; grind
  | cons c qs ih =>
    simp only [scale, deriv_cons, add, antiderivAux, eval_cons]
    have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
    have hnz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    have hhead : (((k + 1 : Nat) : Rat) * c + 0) / ((k + 1 : Nat) : Rat) = c := by grind
    rw [hhead]
    have htail : eval (antiderivAux (k + 1) (add (scale ((k + 1 : Nat) : Rat) qs) (add qs (0 :: deriv qs)))) x =
        eval (antiderivAux (k + 1) (add (scale ((k + 2 : Nat) : Rat) qs) (0 :: deriv qs))) x := by
      rw [eval_antiderivAux_add, eval_antiderivAux_add, eval_antiderivAux_add,
          eval_antiderivAux_scale, eval_antiderivAux_scale]
      have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by grind
      rw [hcast]; grind
    rw [htail, ih (k + 1)]

/-- Algebraic Fundamental Theorem of Calculus: `∫_0^x p'(t) dt = p(x) - p(0)`. -/
theorem eval_antideriv_deriv (p : Poly) (x : Rat) :
    eval (antideriv (deriv p)) x = eval p x - eval p 0 := by
  cases p with
  | nil => simp [deriv, antideriv, antiderivAux]; grind
  | cons c cs =>
    simp only [deriv_cons, antideriv, eval_cons]
    have h1 := eval_antiderivAux_deriv_combo 0 cs x
    have hscale1 : scale ((0 + 1 : Nat) : Rat) cs = cs := by
      clear h1; induction cs with
      | nil => rfl
      | cons a as ih => simp only [scale]; congr 1; grind
    rw [hscale1] at h1
    rw [h1]; grind

/-- **Exact Algebraic FTC**: `∫_a^b p'(t) dt = p(b) - p(a)` for arbitrary degree. -/
theorem int_deriv (p : Poly) (a b : Rat) :
    int (deriv p) a b = eval p b - eval p a := by
  unfold int
  rw [eval_antideriv_deriv, eval_antideriv_deriv]
  grind

/-! ### Zero-Calculus Universal Rational Integral Positivity -/

/-- Exact monomial definite integral `∫_a^b x^k dx = (b^{k+1} - a^{k+1}) / (k + 1)`. -/
def powInt (k : Nat) (a b : Rat) : Rat :=
  (rpow b (k + 1) - rpow a (k + 1)) / ((k + 1 : Nat) : Rat)

/-- Expanded monomial-by-monomial integral matching `int p a b`. -/
def intAux (k : Nat) : Poly → Rat → Rat → Rat
  | [], _, _ => 0
  | c :: cs, a, b => c * powInt k a b + intAux (k + 1) cs a b

theorem eval_antiderivAux_eq_intAux (k : Nat) (p : Poly) (a b : Rat) :
    eval (antiderivAux k p) b * rpow b (k + 1) - eval (antiderivAux k p) a * rpow a (k + 1) =
      intAux k p a b := by
  induction p generalizing k with
  | nil => simp [antiderivAux, intAux]; grind
  | cons c cs ih =>
    simp only [antiderivAux, eval_cons, intAux, powInt]
    have h1 := ih (k + 1)
    have hpowb : b * rpow b (k + 1) = rpow b (k + 2) := rfl
    have hpowa : a * rpow a (k + 1) = rpow a (k + 2) := rfl
    have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
    have hnz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
    rw [← h1, ← hpowb, ← hpowa]
    grind

theorem int_eq_intAux (p : Poly) (a b : Rat) : int p a b = intAux 0 p a b := by
  unfold int antideriv
  have h := eval_antiderivAux_eq_intAux 0 p a b
  have h1 : eval (0 :: antiderivAux 0 p) b = eval (antiderivAux 0 p) b * rpow b 1 := by
    simp only [eval_cons, rpow_one]; grind
  have h2 : eval (0 :: antiderivAux 0 p) a = eval (antiderivAux 0 p) a * rpow a 1 := by
    simp only [eval_cons, rpow_one]; grind
  rw [h1, h2]
  exact h

/-- Uniform `N`-point left Riemann sum of `f` on `[a, b]`. -/
def riemannSum (f : Rat → Rat) (a b : Rat) (N : Nat) : Rat :=
  ((b - a) / (N : Rat)) * fsum N (fun j => f (a + (j.val : Rat) * ((b - a) / (N : Rat))))

/-- Difference of powers bound: if `|u|, |v| ≤ R` with `1 ≤ R`, then `|u^j - v^j| ≤ j R^j |u - v|`. -/
theorem rpow_sub_bound {u v R : Rat} (hR : 1 ≤ R)
    (hu : ratAbs u ≤ R) (hv : ratAbs v ≤ R) (j : Nat) :
    ratAbs (rpow u j - rpow v j) ≤ (j : Rat) * rpow R j * ratAbs (u - v) := by
  induction j with
  | zero => simp [rpow, ratAbs]; grind
  | succ j ih =>
    have hsplit : rpow u (j + 1) - rpow v (j + 1) =
        u * (rpow u j - rpow v j) + (u - v) * rpow v j := by
      rw [rpow_succ, rpow_succ]; grind
    rw [hsplit]
    have htri := ratAbs_add (u * (rpow u j - rpow v j)) ((u - v) * rpow v j)
    rw [ratAbs_mul, ratAbs_mul, ratAbs_rpow] at htri
    have hR0 : 0 ≤ R := by grind
    have hRj := rpow_nonneg hR0 j
    have hvj : rpow (ratAbs v) j ≤ rpow R j := rpow_le_rpow (ratAbs_nonneg v) hv j
    have hrhs_nonneg : 0 ≤ (j : Rat) * rpow R j * ratAbs (u - v) :=
      Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg j) hRj) (ratAbs_nonneg (u - v))
    have hterm1 : ratAbs u * ratAbs (rpow u j - rpow v j) ≤
        R * ((j : Rat) * rpow R j * ratAbs (u - v)) :=
      rat_mul_le_mul (ratAbs_nonneg u) hrhs_nonneg hu ih
    have hmono : rpow R j ≤ rpow R (j + 1) := rpow_mono_exp hR (Nat.le_succ j)
    have hterm2 : ratAbs (u - v) * rpow (ratAbs v) j ≤ ratAbs (u - v) * rpow R (j + 1) :=
      rat_mul_le_mul_left (ratAbs_nonneg (u - v)) (by grind)
    have hpow : R * ((j : Rat) * rpow R j * ratAbs (u - v)) =
        (j : Rat) * rpow R (j + 1) * ratAbs (u - v) := by
      rw [rpow_succ]; grind
    have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by grind
    rw [hcast]
    grind

/-- Geometric telescoping identity `u^{k+1} - v^{k+1} = (u - v) * ∑_{j=0}^k u^j v^{k-j}`. -/
theorem rpow_sub_geom (u v : Rat) (k : Nat) :
    rpow u (k + 1) - rpow v (k + 1) =
      (u - v) * fsum (k + 1) (fun j => rpow u j.val * rpow v (k - j.val)) := by
  induction k with
  | zero =>
    simp [fsum, rpow]; grind
  | succ k ih =>
    have hsplit : fsum (k + 2) (fun j => rpow u j.val * rpow v (k + 1 - j.val)) =
        fsum (k + 1) (fun j => rpow u j.val * rpow v (k + 1 - j.val)) +
          rpow u (k + 1) * rpow v (k + 1 - (k + 1)) := rfl
    rw [hsplit]
    have htail : fsum (k + 1) (fun j : Fin (k + 1) => rpow u j.val * rpow v (k + 1 - j.val)) =
        v * fsum (k + 1) (fun j : Fin (k + 1) => rpow u j.val * rpow v (k - j.val)) := by
      rw [← fsum_mul_left]
      apply fsum_congr
      intro j
      have hsub : k + 1 - j.val = (k - j.val) + 1 := by omega
      rw [hsub, rpow_succ]
      grind
    rw [htail]
    have hlast : k + 1 - (k + 1) = 0 := by omega
    rw [hlast, rpow_zero]
    have h1 : (u - v) * (v * fsum (k + 1) (fun j : Fin (k + 1) => rpow u j.val * rpow v (k - j.val)) + rpow u (k + 1) * 1) =
        v * ((u - v) * fsum (k + 1) (fun j : Fin (k + 1) => rpow u j.val * rpow v (k - j.val))) + (u - v) * rpow u (k + 1) := by
      grind
    rw [h1, ← ih, rpow_succ u (k + 1), rpow_succ v (k + 1)]
    grind

theorem ratAbs_fsum_le (m : Nat) (f : Fin m → Rat) :
    ratAbs (fsum m f) ≤ fsum m (fun j => ratAbs (f j)) := by
  induction m with
  | zero => simp [fsum, ratAbs]
  | succ m ih =>
    have hL : fsum (m + 1) f = fsum m (fun j => f j.castSucc) + f (Fin.last m) := rfl
    have hR : fsum (m + 1) (fun j => ratAbs (f j)) =
        fsum m (fun j => ratAbs (f j.castSucc)) + ratAbs (f (Fin.last m)) := rfl
    rw [hL, hR]
    have htri := ratAbs_add (fsum m (fun j => f j.castSucc)) (f (Fin.last m))
    have hih := ih (fun j => f j.castSucc)
    grind

/-- Single-panel monomial quadrature error:
if `|u|, |v| ≤ R` (`1 ≤ R`) and `v ≤ u`, then `|powInt k v u - (u - v) v^k| ≤ k R^k (u - v)^2`. -/
theorem powInt_panel_err {u v R : Rat} (hR : 1 ≤ R) (hvu : v ≤ u)
    (hu : ratAbs u ≤ R) (hv : ratAbs v ≤ R) (k : Nat) :
    ratAbs (powInt k v u - (u - v) * rpow v k) ≤ (k : Rat) * rpow R k * (u - v) * (u - v) := by
  unfold powInt
  have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
  have hk0 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
  have hdiff : (rpow u (k + 1) - rpow v (k + 1)) / ((k + 1 : Nat) : Rat) - (u - v) * rpow v k =
      ((u - v) * fsum (k + 1) (fun j => (rpow u j.val - rpow v j.val) * rpow v (k - j.val))) /
        ((k + 1 : Nat) : Rat) := by
    rw [rpow_sub_geom u v k]
    have hconst : fsum (k + 1) (fun _ : Fin (k + 1) => rpow v k) = ((k + 1 : Nat) : Rat) * rpow v k :=
      fsum_const (k + 1) (rpow v k)
    have hsub : fsum (k + 1) (fun j : Fin (k + 1) => (rpow u j.val - rpow v j.val) * rpow v (k - j.val)) =
        fsum (k + 1) (fun j : Fin (k + 1) => rpow u j.val * rpow v (k - j.val)) -
          fsum (k + 1) (fun _ : Fin (k + 1) => rpow v k) := by
      rw [← fsum_sub]
      apply fsum_congr
      intro j
      have hexp : j.val + (k - j.val) = k := by omega
      have hvpow : rpow v j.val * rpow v (k - j.val) = rpow v k := by rw [← rpow_add, hexp]
      grind
    rw [hsub, hconst]; grind
  rw [hdiff]
  let S := fsum (k + 1) (fun j => (rpow u j.val - rpow v j.val) * rpow v (k - j.val))
  change ratAbs (((u - v) * S) / ((k + 1 : Nat) : Rat)) ≤ _
  have hdiv : ratAbs (((u - v) * S) / ((k + 1 : Nat) : Rat)) =
      (u - v) * ratAbs S / ((k + 1 : Nat) : Rat) := by
    have hdiv_eq : ∀ x y : Rat, x / y = x * ((1 : Rat) / y) := fun x y => by grind
    rw [hdiv_eq ((u - v) * S), hdiv_eq ((u - v) * ratAbs S), ratAbs_mul, ratAbs_mul]
    have huv : ratAbs (u - v) = u - v := by unfold ratAbs; grind
    have hinv : ratAbs ((1 : Rat) / ((k + 1 : Nat) : Rat)) = (1 : Rat) / ((k + 1 : Nat) : Rat) := by
      unfold ratAbs
      have hpos := rat_inv_pos hkpos
      have hge : 0 ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by grind
      grind
    rw [huv, hinv]
  rw [hdiv]
  have hsum_le : ratAbs S ≤ ((k + 1 : Nat) : Rat) * ((k : Rat) * rpow R k * (u - v)) := by
    calc ratAbs S
        ≤ fsum (k + 1) (fun j => ratAbs ((rpow u j.val - rpow v j.val) * rpow v (k - j.val))) :=
          ratAbs_fsum_le _ _
      _ ≤ fsum (k + 1) (fun _ : Fin (k + 1) => (k : Rat) * rpow R k * (u - v)) := by
          apply fsum_le
          intro j
          rw [ratAbs_mul, ratAbs_rpow]
          have h1 := rpow_sub_bound hR hu hv j.val
          have huv : ratAbs (u - v) = u - v := by unfold ratAbs; grind
          rw [huv] at h1
          have h2 : rpow (ratAbs v) (k - j.val) ≤ rpow R (k - j.val) :=
            rpow_le_rpow (ratAbs_nonneg v) hv (k - j.val)
          have h3 : (j.val : Rat) ≤ (k : Rat) := rat_natCast_le (by omega)
          have hexp : rpow R j.val * rpow R (k - j.val) = rpow R k := by
            rw [← rpow_add]; congr 1; omega
          have hR0 : 0 ≤ R := by grind
          have hRkj := rpow_nonneg hR0 (k - j.val)
          have hRk := rpow_nonneg hR0 k
          have hprod1 : ratAbs (rpow u j.val - rpow v j.val) * rpow (ratAbs v) (k - j.val) ≤
              ((j.val : Rat) * rpow R j.val * (u - v)) * rpow R (k - j.val) :=
            rat_mul_le_mul (ratAbs_nonneg _) hRkj h1 h2
          have hprod2 : ((j.val : Rat) * rpow R j.val * (u - v)) * rpow R (k - j.val) =
              (j.val : Rat) * rpow R k * (u - v) := by
            rw [← hexp]; grind
          have hprod3 : (j.val : Rat) * (rpow R k * (u - v)) ≤ (k : Rat) * (rpow R k * (u - v)) :=
            rat_mul_le_mul_right (Rat.mul_nonneg hRk (by grind)) h3
          grind
      _ = ((k + 1 : Nat) : Rat) * ((k : Rat) * rpow R k * (u - v)) := fsum_const _ _
  have hmul := rat_mul_le_mul_left (show 0 ≤ u - v by grind) hsum_le
  have hdivle := rat_div_le_div_of_le hmul hkpos
  have hcancel : (u - v) * (((k + 1 : Nat) : Rat) * ((k : Rat) * rpow R k * (u - v))) / ((k + 1 : Nat) : Rat) =
      (k : Rat) * rpow R k * (u - v) * (u - v) := by grind
  grind

/-- Telescoping sum of `powInt` across `N` uniform panels of `[a, b]`. -/
theorem powInt_telescope (k : Nat) (a b : Rat) (N : Nat) (hN : 0 < N) :
    fsum N (fun j =>
      powInt k (a + (j.val : Rat) * ((b - a) / (N : Rat)))
               (a + ((j.val + 1 : Nat) : Rat) * ((b - a) / (N : Rat)))) =
      powInt k a b := by
  let h := (b - a) / (N : Rat)
  have hNpos : (0 : Rat) < (N : Rat) := rat_natCast_pos hN
  have hN0 : (N : Rat) ≠ 0 := by grind
  have hgen : ∀ m : Nat,
      fsum m (fun j =>
        powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h)) =
      powInt k a (a + (m : Rat) * h) := by
    intro m
    induction m with
    | zero => simp [fsum, powInt]; grind
    | succ m ih =>
      have hsplit : fsum (m + 1) (fun j =>
          powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h)) =
          fsum m (fun j =>
            powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h)) +
          powInt k (a + (m : Rat) * h) (a + ((m + 1 : Nat) : Rat) * h) := rfl
      rw [hsplit, ih]
      unfold powInt
      have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
      have hk0 : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
      grind
  change fsum N (fun j => powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h)) = powInt k a b
  rw [hgen N]
  have hNend : a + (N : Rat) * h = b := by
    change a + (N : Rat) * ((b - a) / (N : Rat)) = b
    grind
  rw [hNend]

/-- Full `N`-panel monomial Riemann error bound. -/
theorem powInt_riemann_err (k : Nat) (a b : Rat) (hab : a ≤ b) (N : Nat) (hN : 0 < N) :
    ratAbs (powInt k a b - riemannSum (fun x => rpow x k) a b N) ≤
      ((k : Rat) * rpow (ratAbs a + ratAbs b + 1) k * (b - a) * (b - a)) / (N : Rat) := by
  let R := ratAbs a + ratAbs b + 1
  let h := (b - a) / (N : Rat)
  have hNpos : (0 : Rat) < (N : Rat) := rat_natCast_pos hN
  have hR : 1 ≤ R := by
    have := ratAbs_nonneg a; have := ratAbs_nonneg b; grind
  have hh : 0 ≤ h := rat_div_nonneg (by grind) hNpos
  rw [← powInt_telescope k a b N hN]
  unfold riemannSum
  rw [← fsum_mul_left, ← fsum_sub]
  change ratAbs (fsum N (fun j =>
      powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h) -
        h * rpow (a + (j.val : Rat) * h) k)) ≤
    ((k : Rat) * rpow R k * (b - a) * (b - a)) / (N : Rat)
  calc ratAbs (fsum N (fun j =>
        powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h) -
          h * rpow (a + (j.val : Rat) * h) k))
      ≤ fsum N (fun j =>
          ratAbs (powInt k (a + (j.val : Rat) * h) (a + ((j.val + 1 : Nat) : Rat) * h) -
            h * rpow (a + (j.val : Rat) * h) k)) := ratAbs_fsum_le _ _
    _ ≤ fsum N (fun _ : Fin N => (k : Rat) * rpow R k * h * h) := by
        apply fsum_le
        intro j
        let v := a + (j.val : Rat) * h
        let u := a + ((j.val + 1 : Nat) : Rat) * h
        have huv_eq : u - v = h := by
          have hcast : ((j.val + 1 : Nat) : Rat) = (j.val : Rat) + 1 := by grind
          grind
        have hv_ge : a ≤ v := by
          have := Rat.mul_nonneg (rat_natCast_nonneg j.val) hh
          grind
        have hu_le : u ≤ b := by
          have hjle : ((j.val + 1 : Nat) : Rat) ≤ (N : Rat) := rat_natCast_le j.isLt
          have hmul := rat_mul_le_mul_right hh hjle
          have hN0 : (N : Rat) ≠ 0 := by grind
          have hNend : (N : Rat) * h = b - a := by
            change (N : Rat) * ((b - a) / (N : Rat)) = b - a; grind
          grind
        have hv_abs : ratAbs v ≤ R := by
          have ha1 := neg_ratAbs_le a
          have hb1 := le_ratAbs b
          have ha0 := ratAbs_nonneg a
          have hb0 := ratAbs_nonneg b
          rw [ratAbs_le_iff]; grind
        have hu_abs : ratAbs u ≤ R := by
          have ha1 := neg_ratAbs_le a
          have hb1 := le_ratAbs b
          have ha0 := ratAbs_nonneg a
          have hb0 := ratAbs_nonneg b
          rw [ratAbs_le_iff]; grind
        have hpanel := powInt_panel_err hR (by grind : v ≤ u) hu_abs hv_abs k
        rw [huv_eq] at hpanel
        exact hpanel
    _ = (N : Rat) * ((k : Rat) * rpow R k * h * h) := fsum_const _ _
    _ = ((k : Rat) * rpow R k * (b - a) * (b - a)) / (N : Rat) := by
        change (N : Rat) * ((k : Rat) * rpow R k * ((b - a) / (N : Rat)) * ((b - a) / (N : Rat))) = _
        have hN0 : (N : Rat) ≠ 0 := by grind
        grind

/-- Polynomial Riemann-sum convergence over `Rat`. -/
theorem intAux_riemann_err (k : Nat) (p : Poly) (a b : Rat) (hab : a ≤ b) :
    ∃ C : Rat, 0 ≤ C ∧ ∀ N : Nat, 0 < N →
      ratAbs (intAux k p a b - riemannSum (fun x => rpow x k * eval p x) a b N) ≤ C / (N : Rat) := by
  induction p generalizing k with
  | nil =>
    refine ⟨0, by grind, ?_⟩
    intro N hN
    simp only [intAux, eval_nil, riemannSum]
    have h0 : fsum N (fun _ : Fin N => (0 : Rat)) = 0 := by rw [fsum_const]; grind
    have hcongr : fsum N (fun j => rpow (a + (j.val : Rat) * ((b - a) / (N : Rat))) k * 0) = 0 := by
      rw [← h0]; apply fsum_congr; intro j; grind
    rw [hcongr]; simp [ratAbs]; grind
  | cons c cs ih =>
    obtain ⟨Ctail, hCtail0, htail⟩ := ih (k + 1)
    let R := ratAbs a + ratAbs b + 1
    let Chead := ratAbs c * ((k : Rat) * rpow R k * (b - a) * (b - a))
    have hR0 : 0 ≤ R := by
      have := ratAbs_nonneg a; have := ratAbs_nonneg b; grind
    have hChead0 : 0 ≤ Chead :=
      Rat.mul_nonneg (ratAbs_nonneg c)
        (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_natCast_nonneg k) (rpow_nonneg hR0 k))
          (by grind)) (by grind))
    refine ⟨Chead + Ctail, by grind, ?_⟩
    intro N hN
    have hNpos : (0 : Rat) < (N : Rat) := rat_natCast_pos hN
    have hsplit_r : riemannSum (fun x => rpow x k * eval (c :: cs) x) a b N =
        c * riemannSum (fun x => rpow x k) a b N +
          riemannSum (fun x => rpow x (k + 1) * eval cs x) a b N := by
      unfold riemannSum
      have hadd : fsum N (fun j =>
          rpow (a + (j.val : Rat) * ((b - a) / (N : Rat))) k *
            (c + (a + (j.val : Rat) * ((b - a) / (N : Rat))) *
              eval cs (a + (j.val : Rat) * ((b - a) / (N : Rat))))) =
          c * fsum N (fun j => rpow (a + (j.val : Rat) * ((b - a) / (N : Rat))) k) +
            fsum N (fun j =>
              rpow (a + (j.val : Rat) * ((b - a) / (N : Rat))) (k + 1) *
                eval cs (a + (j.val : Rat) * ((b - a) / (N : Rat)))) := by
        rw [← fsum_mul_left, ← fsum_add]
        apply fsum_congr
        intro j
        rw [rpow_succ]; grind
      simp only [eval_cons]
      rw [hadd]; grind
    simp only [intAux]
    rw [hsplit_r]
    have hrew : (c * powInt k a b + intAux (k + 1) cs a b) -
        (c * riemannSum (fun x => rpow x k) a b N +
          riemannSum (fun x => rpow x (k + 1) * eval cs x) a b N) =
        c * (powInt k a b - riemannSum (fun x => rpow x k) a b N) +
          (intAux (k + 1) cs a b - riemannSum (fun x => rpow x (k + 1) * eval cs x) a b N) := by
      grind
    rw [hrew]
    have htri := ratAbs_add (c * (powInt k a b - riemannSum (fun x => rpow x k) a b N))
      (intAux (k + 1) cs a b - riemannSum (fun x => rpow x (k + 1) * eval cs x) a b N)
    rw [ratAbs_mul] at htri
    have h1 := powInt_riemann_err k a b hab N hN
    have h2 := htail N hN
    have h1' := rat_mul_le_mul_left (ratAbs_nonneg c) h1
    have hN0 : (N : Rat) ≠ 0 := by grind
    grind

/-- **Universal Zero-Calculus Rational Integral Positivity**:
If `p(x) ≥ 0` for every rational `x ∈ [a, b]`, then `int p a b ≥ 0`. -/
theorem int_nonneg_of_pointwise (p : Poly) (a b : Rat) (hab : a ≤ b)
    (hp : ∀ x : Rat, a ≤ x → x ≤ b → 0 ≤ eval p x) : 0 ≤ int p a b := by
  apply Classical.byContradiction
  intro hlt
  let eps := -int p a b
  have heps : 0 < eps := by grind
  obtain ⟨C, hC0, herr⟩ := intAux_riemann_err 0 p a b hab
  obtain ⟨N, hN, hNgt⟩ := rat_archimedean (C / eps)
  have hNpos : (0 : Rat) < (N : Rat) := rat_natCast_pos hN
  have hbound := herr N hN
  rw [← int_eq_intAux] at hbound
  have hr_eq : riemannSum (fun x => rpow x 0 * eval p x) a b N = riemannSum (eval p) a b N := by
    unfold riemannSum; congr 1; apply fsum_congr; intro j; simp [rpow]
  rw [hr_eq] at hbound
  have hh : 0 ≤ (b - a) / (N : Rat) := rat_div_nonneg (by grind) hNpos
  have hr_nonneg : 0 ≤ riemannSum (eval p) a b N := by
    unfold riemannSum
    apply Rat.mul_nonneg hh
    apply fsum_nonneg
    intro j
    apply hp
    · have := Rat.mul_nonneg (rat_natCast_nonneg j.val) hh; grind
    · have hjle : (j.val : Rat) ≤ (N : Rat) := rat_natCast_le (Nat.le_of_lt j.isLt)
      have hmul := rat_mul_le_mul_right hh hjle
      have hN0 : (N : Rat) ≠ 0 := by grind
      have hNend : (N : Rat) * ((b - a) / (N : Rat)) = b - a := by grind
      grind
  have hlow := ((ratAbs_le_iff _ _).1 hbound).1
  have hmul_lt : C < eps * (N : Rat) := by
    have hlt_eps : 0 < eps * ((N : Rat) - C / eps) := Rat.mul_pos heps (by grind)
    have heps0 : eps ≠ 0 := by grind
    have hrew : eps * ((N : Rat) - C / eps) = eps * (N : Rat) - C := by grind
    grind
  have hCN : C / (N : Rat) < eps := by
    have hdiv := rat_div_pos (show 0 < eps * (N : Rat) - C by grind) hNpos
    have hN0 : (N : Rat) ≠ 0 := by grind
    have hrew : (eps * (N : Rat) - C) / (N : Rat) = eps - C / (N : Rat) := by grind
    grind
  grind

/-- Pointwise comparison of polynomial integrals on `[a, b]`. -/
theorem int_le_of_pointwise (p q : Poly) (a b : Rat) (hab : a ≤ b)
    (hpq : ∀ x : Rat, a ≤ x → x ≤ b → eval p x ≤ eval q x) :
    int p a b ≤ int q a b := by
  have h := int_nonneg_of_pointwise (sub q p) a b hab (fun x h1 h2 => by
    rw [eval_sub]; have := hpq x h1 h2; grind)
  rw [int_sub] at h
  grind

/-- Congruence of polynomial integrals: if `eval p x = eval q x` for all `x`, `int p a b = int q a b`. -/
theorem int_congr (p q : Poly) (a b : Rat)
    (hpq : ∀ x : Rat, eval p x = eval q x) : int p a b = int q a b := by
  by_cases hab : a ≤ b
  · have h1 := int_le_of_pointwise p q a b hab (fun x _ _ => by rw [hpq x]; grind)
    have h2 := int_le_of_pointwise q p a b hab (fun x _ _ => by rw [hpq x]; grind)
    grind
  · have hba : b ≤ a := by grind
    have h1 := int_le_of_pointwise p q b a hba (fun x _ _ => by rw [hpq x]; grind)
    have h2 := int_le_of_pointwise q p b a hba (fun x _ _ => by rw [hpq x]; grind)
    have hflip : ∀ r : Poly, int r a b = -int r b a := fun r => by unfold int; grind
    rw [hflip p, hflip q]; grind

/-- **Exact Algebraic Integration by Parts** for arbitrary-degree polynomials `P, M`:
`∫_a^b (-P'(t)) M(t) dt = P(a) M(a) - P(b) M(b) + ∫_a^b P(t) M'(t) dt`. -/
theorem int_ibp (P M : Poly) (a b : Rat) :
    int (mul (neg (deriv P)) M) a b =
      eval P a * eval M a - eval P b * eval M b + int (mul P (deriv M)) a b := by
  have hprod : int (deriv (mul P M)) a b =
      int (add (mul (deriv P) M) (mul P (deriv M))) a b := by
    apply int_congr
    intro x
    rw [eval_deriv_mul, eval_add, eval_mul, eval_mul]
  rw [int_deriv, eval_mul, eval_mul, int_add] at hprod
  have hneg : int (mul (neg (deriv P)) M) a b = -int (mul (deriv P) M) a b := by
    rw [← int_neg]
    apply int_congr
    intro x
    rw [eval_mul, eval_neg, eval_neg, eval_mul]; grind
  grind

/-- Exact affine change of variables: `L * ∫_0^1 p(a + L z) dz = ∫_a^{a+L} p(t) dt`. -/
theorem int_change_of_var (p : Poly) (a L : Rat) :
    L * int (composeLinear p a L) 0 1 = int p a (a + L) := by
  have hda : ∀ y : Rat, eval (deriv (antideriv p)) y = eval p y := by
    intro y
    have haux : ∀ k q,
        ((k + 1 : Nat) : Rat) * eval (antiderivAux k q) y +
          y * eval (deriv (antiderivAux k q)) y = eval q y := by
      intro k q
      induction q generalizing k with
      | nil => simp [antiderivAux]; grind
      | cons c cs ih =>
        simp only [antiderivAux, deriv_cons, eval_add, eval_cons]
        have hpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
        have hnz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
        have hih := ih (k + 1)
        have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by grind
        grind
    have h0 := haux 0 p
    simp only [antideriv, deriv_cons, eval_add, eval_cons] at h0 ⊢
    grind
  have hint := int_congr (deriv (composeLinear (antideriv p) a L))
    (scale L (composeLinear p a L)) 0 1 (fun x => by
      rw [eval_deriv_composeLinear, eval_scale, eval_composeLinear, hda])
  rw [int_deriv, int_scale, eval_composeLinear, eval_composeLinear] at hint
  have h1 : a + L * 1 = a + L := by grind
  have h0 : a + L * 0 = a := by grind
  rw [h1, h0] at hint
  unfold int
  exact hint.symm

/-- Monotonicity from nonnegative derivative on `[a, b]`. -/
theorem mono_of_deriv_nonneg (p : Poly) (a b : Rat)
    (hd : ∀ x : Rat, a ≤ x → x ≤ b → 0 ≤ eval (deriv p) x)
    {x y : Rat} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    eval p x ≤ eval p y := by
  have h := int_nonneg_of_pointwise (deriv p) x y hxy (fun z hz1 hz2 => hd z (by grind) (by grind))
  rw [int_deriv] at h
  grind

/-- Antitonicity from nonpositive derivative on `[a, b]`. -/
theorem anti_of_deriv_nonpos (p : Poly) (a b : Rat)
    (hd : ∀ x : Rat, a ≤ x → x ≤ b → eval (deriv p) x ≤ 0)
    {x y : Rat} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    eval p y ≤ eval p x := by
  have h := int_nonneg_of_pointwise (neg (deriv p)) x y hxy (fun z hz1 hz2 => by
    rw [eval_neg]; have := hd z (by grind) (by grind); grind)
  rw [int_neg, int_deriv] at h
  grind

/-! ### Exact 1D Bernstein Positivity Certificates -/

/-- Binomial coefficient `choose n k` via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
@[simp] theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose_succ_succ]
      rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [choose_succ_succ]
      have := ih (k := k') (by omega)
      omega

/-- Absorption identity `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' => simp [choose_succ_succ]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 := ih 0
      simp only [choose_succ_succ, choose_zero_right] at h1 ⊢
      omega
    | succ k' =>
      have h1 := ih k'
      have h2 := ih (k' + 1)
      simp only [choose_succ_succ] at h1 h2 ⊢
      grind

/-- Key Bernstein binomial identity:
`choose d k * choose (d - k) (j - k) = choose d j * choose j k` for `k ≤ j ≤ d`. -/
theorem choose_mul_choose {d j k : Nat} (hkj : k ≤ j) (hjd : j ≤ d) :
    choose d k * choose (d - k) (j - k) = choose d j * choose j k := by
  induction d generalizing j k with
  | zero =>
    have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hj0; subst hk0; rfl
  | succ d ih =>
    cases k with
    | zero =>
      simp only [choose_zero_right, Nat.sub_zero, Nat.one_mul, Nat.mul_one]
    | succ k' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hsub1 : d + 1 - (k' + 1) = d - k' := by omega
        have hsub2 : j' + 1 - (k' + 1) = j' - k' := by omega
        rw [hsub1, hsub2]
        have hmul : (k' + 1) * (choose (d + 1) (k' + 1) * choose (d - k') (j' - k')) =
            (k' + 1) * (choose (d + 1) (j' + 1) * choose (j' + 1) (k' + 1)) := by
          have hL : (k' + 1) * (choose (d + 1) (k' + 1) * choose (d - k') (j' - k')) =
              ((k' + 1) * choose (d + 1) (k' + 1)) * choose (d - k') (j' - k') := by
            rw [Nat.mul_assoc]
          rw [hL, succ_mul_choose_eq d k']
          have hR : (k' + 1) * (choose (d + 1) (j' + 1) * choose (j' + 1) (k' + 1)) =
              choose (d + 1) (j' + 1) * ((k' + 1) * choose (j' + 1) (k' + 1)) := by
            rw [Nat.mul_left_comm]
          rw [hR, succ_mul_choose_eq j' k']
          have hR2 : choose (d + 1) (j' + 1) * ((j' + 1) * choose j' k') =
              ((j' + 1) * choose (d + 1) (j' + 1)) * choose j' k' := by
            rw [Nat.mul_left_comm, Nat.mul_assoc]
          rw [hR2, succ_mul_choose_eq d j']
          rw [Nat.mul_assoc, Nat.mul_assoc]
          congr 1
          exact ih (by omega) (by omega)
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k') hmul

private theorem fsum_shift (n : Nat) (g : Fin (n + 1) → Rat) :
    fsum (n + 1) g = g ⟨0, by omega⟩ + fsum n (fun j => g ⟨j.val + 1, by omega⟩) := by
  induction n with
  | zero => simp [fsum]; grind
  | succ n ihn =>
    have h1 : fsum (n + 2) g = fsum (n + 1) (fun j => g j.castSucc) + g (Fin.last (n + 1)) := rfl
    have h2 : fsum (n + 1) (fun j => g ⟨j.val + 1, by omega⟩) =
        fsum n (fun j => g ⟨j.val + 1, by omega⟩) + g (Fin.last (n + 1)) := rfl
    have h0 : g (⟨0, by omega⟩ : Fin (n + 1)).castSucc = g ⟨0, by omega⟩ := rfl
    have hs : fsum n (fun j => g (⟨j.val + 1, by omega⟩ : Fin (n + 1)).castSucc) =
        fsum n (fun j => g ⟨j.val + 1, by omega⟩) := rfl
    rw [h1, ihn (fun j => g j.castSucc), h0, hs, h2]
    grind

private theorem fsum_eq_of_eq {m n : Nat} (h : m = n) (f : Fin m → Rat) (g : Fin n → Rat)
    (heq : ∀ (i : Nat) (hi : i < m), f ⟨i, hi⟩ = g ⟨i, h ▸ hi⟩) :
    fsum m f = fsum n g := by
  subst h
  apply fsum_congr
  intro i
  exact heq i.val i.isLt

/-- Binomial theorem over `Rat`:
`rpow (u + v) m = ∑_{j=0}^m choose m j * rpow u j * rpow v (m - j)`. -/
theorem rpow_add_binomial (u v : Rat) (m : Nat) :
    rpow (u + v) m =
      fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m - j.val)) := by
  induction m with
  | zero => simp [fsum, rpow]; grind
  | succ m ih =>
    rw [rpow_succ, ih]
    -- Split `u * sum + v * sum` and align indices
    have hsplit : (u + v) * fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m - j.val)) =
        fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) +
        fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) := by
      have h1 : u * fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m - j.val)) =
          fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j; rw [rpow_succ]; grind
      have h2 : v * fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m - j.val)) =
          fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro j
        have hsub : m + 1 - j.val = (m - j.val) + 1 := by omega
        rw [hsub, rpow_succ]; grind
      grind
    rw [hsplit]
    -- Peel off top term of first sum and bottom term of second sum
    have hA : fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) =
        fsum m (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) +
          rpow u (m + 1) := by
      have hdef : fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) =
          fsum m (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) +
            (choose m m : Rat) * rpow u (m + 1) * rpow v (m - m) := rfl
      rw [hdef, choose_self, Nat.sub_self, rpow_zero]; grind
    have hB : fsum (m + 1) (fun j => (choose m j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) =
        rpow v (m + 1) +
          fsum m (fun j => (choose m (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) := by
      rw [fsum_shift m]
      simp only [choose_zero_right, rpow_zero, Nat.sub_zero]
      have hcongr : fsum m (fun j : Fin m => (choose m (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m + 1 - (j.val + 1))) =
          fsum m (fun j : Fin m => (choose m (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) := by
        apply fsum_congr; intro j; congr 2; omega
      rw [hcongr]; grind
    -- Similarly peel top and bottom of RHS
    have hRHS : fsum (m + 2) (fun j => (choose (m + 1) j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) =
        rpow v (m + 1) +
          fsum m (fun j => (choose (m + 1) (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) +
          rpow u (m + 1) := by
      have htop : fsum (m + 2) (fun j => (choose (m + 1) j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) =
          fsum (m + 1) (fun j => (choose (m + 1) j.val : Rat) * rpow u j.val * rpow v (m + 1 - j.val)) +
            (choose (m + 1) (m + 1) : Rat) * rpow u (m + 1) * rpow v (m + 1 - (m + 1)) := rfl
      rw [htop, choose_self, Nat.sub_self, rpow_zero]
      rw [fsum_shift m]
      simp only [choose_zero_right, rpow_zero, Nat.sub_zero]
      have hcongr : fsum m (fun j : Fin m => (choose (m + 1) (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m + 1 - (j.val + 1))) =
          fsum m (fun j : Fin m => (choose (m + 1) (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) := by
        apply fsum_congr; intro j; congr 2; omega
      rw [hcongr]; grind
    rw [hA, hB, hRHS]
    have hmid : fsum m (fun j => (choose m j.val : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) +
        fsum m (fun j => (choose m (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) =
        fsum m (fun j => (choose (m + 1) (j.val + 1) : Rat) * rpow u (j.val + 1) * rpow v (m - j.val)) := by
      rw [← fsum_add]
      apply fsum_congr; intro j
      simp only [choose_succ_succ]
      have hcast : ((choose m j.val + choose m (j.val + 1) : Nat) : Rat) =
          (choose m j.val : Rat) + (choose m (j.val + 1) : Rat) := by grind
      rw [hcast]; grind
    grind

/-- Coefficient-indexed form of polynomial evaluation. -/
theorem eval_eq_fsum (p : Poly) (d : Nat) (hlen : p.length ≤ d + 1) (u : Rat) :
    eval p u = fsum (d + 1) (fun k => p.getD k.val 0 * rpow u k.val) := by
  induction p generalizing d with
  | nil =>
    simp only [eval_nil]
    have h0 : fsum (d + 1) (fun k : Fin (d + 1) => ([] : List Rat).getD k.val 0 * rpow u k.val) = 0 := by
      rw [← fsum_zero (d + 1)]; apply fsum_congr; intro k; simp [List.getD]
    exact h0.symm
  | cons c cs ih =>
    simp only [eval_cons]
    cases d with
    | zero =>
      simp only [List.length_cons] at hlen
      have hcs : cs = [] := by cases cs with | nil => rfl | cons _ _ => simp at hlen
      subst hcs
      simp [fsum, List.getD]; grind
    | succ d' =>
      simp only [List.length_cons] at hlen
      rw [ih d' (by omega)]
      rw [fsum_shift (d' + 1)]
      have h0 : (c :: cs).getD 0 0 = c := rfl
      have htail : u * fsum (d' + 1) (fun k => cs.getD k.val 0 * rpow u k.val) =
          fsum (d' + 1) (fun k => (c :: cs).getD (k.val + 1) 0 * rpow u (k.val + 1)) := by
        rw [← fsum_mul_left]; apply fsum_congr; intro k
        have hget : (c :: cs).getD (k.val + 1) 0 = cs.getD k.val 0 := rfl
        rw [hget, rpow_succ]; grind
      rw [h0, rpow_zero, htail]; grind

/-- Bernstein basis polynomial `B_j^d(u) = C(d, j) u^j (1 - u)^{d - j}`. -/
def bernsteinBasis (d j : Nat) (u : Rat) : Rat :=
  (choose d j : Rat) * rpow u j * rpow (1 - u) (d - j)

theorem bernsteinBasis_nonneg (d j : Nat) {u : Rat} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bernsteinBasis d j u := by
  unfold bernsteinBasis
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (rat_natCast_nonneg (choose d j)) (rpow_nonneg hu0 j))
    (rpow_nonneg (by grind) (d - j))

theorem fsum_bernsteinBasis (d : Nat) (u : Rat) :
    fsum (d + 1) (fun j => bernsteinBasis d j.val u) = 1 := by
  have h := rpow_add_binomial u (1 - u) d
  have h1 : u + (1 - u) = 1 := by grind
  rw [h1] at h
  have hpow1 : ∀ m : Nat, rpow 1 m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ t iht => rw [rpow_succ, iht]; grind
  rw [hpow1] at h
  exact h.symm

/-- `j`-th degree-`d` Bernstein coefficient of `p` on `[0, 1]`. -/
def bernsteinCoeff (p : Poly) (d j : Nat) : Rat :=
  fsum (d + 1) (fun k =>
    if k.val ≤ j then p.getD k.val 0 * ((choose j k.val : Rat) / (choose d k.val : Rat)) else 0)

/-- Exact Bernstein representation of any polynomial `p` of length `≤ d + 1` on `[0, 1]`. -/
theorem eval_eq_bernstein (p : Poly) (d : Nat) (hlen : p.length ≤ d + 1) (u : Rat) :
    fsum (d + 1) (fun j => bernsteinCoeff p d j.val * bernsteinBasis d j.val u) = eval p u := by
  rw [eval_eq_fsum p d hlen u]
  unfold bernsteinCoeff
  have hexp : fsum (d + 1) (fun j =>
      fsum (d + 1) (fun k =>
        if k.val ≤ j.val then p.getD k.val 0 * ((choose j.val k.val : Rat) / (choose d k.val : Rat)) else 0) *
        bernsteinBasis d j.val u) =
      fsum (d + 1) (fun j =>
        fsum (d + 1) (fun k =>
          (if k.val ≤ j.val then p.getD k.val 0 * ((choose j.val k.val : Rat) / (choose d k.val : Rat)) else 0) *
            bernsteinBasis d j.val u)) := by
    apply fsum_congr; intro j; rw [fsum_mul_right]
  rw [hexp, fsum_swap]
  apply fsum_congr
  intro k
  -- Show `∑_{j=0}^d 1_{k ≤ j} c_k (C(j,k)/C(d,k)) B_j^d(u) = c_k u^k`
  have hterm : ∀ j : Fin (d + 1),
      (if k.val ≤ j.val then p.getD k.val 0 * ((choose j.val k.val : Rat) / (choose d k.val : Rat)) else 0) *
        bernsteinBasis d j.val u =
      p.getD k.val 0 * (if k.val ≤ j.val then
        (choose (d - k.val) (j.val - k.val) : Rat) * rpow u j.val * rpow (1 - u) (d - j.val) else 0) := by
    intro j
    by_cases hkj : k.val ≤ j.val
    · simp only [hkj, ↓reduceIte]
      unfold bernsteinBasis
      have hcd_pos : (0 : Rat) < (choose d k.val : Rat) :=
        rat_natCast_pos (choose_pos (by omega))
      have hcd_nz : (choose d k.val : Rat) ≠ 0 := by grind
      have hcomb : (choose d k.val : Rat) * (choose (d - k.val) (j.val - k.val) : Rat) =
          (choose d j.val : Rat) * (choose j.val k.val : Rat) := by
        have hnat := choose_mul_choose hkj (by omega : j.val ≤ d)
        exact_mod_cast hnat
      have hfrac : ((choose j.val k.val : Rat) / (choose d k.val : Rat)) * (choose d j.val : Rat) =
          (choose (d - k.val) (j.val - k.val) : Rat) := by
        grind
      have hrew : p.getD k.val 0 * ((choose j.val k.val : Rat) / (choose d k.val : Rat)) *
          ((choose d j.val : Rat) * rpow u j.val * rpow (1 - u) (d - j.val)) =
          p.getD k.val 0 * ((((choose j.val k.val : Rat) / (choose d k.val : Rat)) * (choose d j.val : Rat)) *
            rpow u j.val * rpow (1 - u) (d - j.val)) := by grind
      rw [hrew, hfrac]
    · simp [hkj]
  have hcongr1 := fsum_congr (d + 1) _ _ hterm
  rw [hcongr1, fsum_mul_left]
  congr 1
  -- Show `∑_{j=0}^d 1_{k ≤ j} C(d-k, j-k) u^j (1-u)^{d-j} = u^k`
  have hshift_sum : fsum (d + 1) (fun j =>
      if k.val ≤ j.val then
        (choose (d - k.val) (j.val - k.val) : Rat) * rpow u j.val * rpow (1 - u) (d - j.val)
      else 0) =
      rpow u k.val * fsum (d - k.val + 1) (fun r =>
        (choose (d - k.val) r.val : Rat) * rpow u r.val * rpow (1 - u) (d - k.val - r.val)) := by
    rw [← fsum_mul_left]
    -- General offset sum lemma: for any `a b : Nat`, `fsum (a + b + 1) (fun j => if a ≤ j then g (j - a) else 0) = fsum (b + 1) g`
    have hoff : ∀ (a b : Nat) (g : Nat → Rat),
        fsum (a + b + 1) (fun j => if a ≤ j.val then g (j.val - a) else 0) =
        fsum (b + 1) (fun r => g r.val) := by
      intro a b g
      induction b with
      | zero =>
        have hzero : ∀ n : Nat, fsum n (fun j : Fin n => if n ≤ j.val then g (j.val - n) else 0) = 0 := by
          intro n; rw [← fsum_zero n]; apply fsum_congr; intro j
          have hlt : ¬ n ≤ j.val := by omega
          simp [hlt]
        have htop : fsum (a + 0 + 1) (fun j => if a ≤ j.val then g (j.val - a) else 0) =
            fsum a (fun j => if a ≤ j.val then g (j.val - a) else 0) +
              (if a ≤ a then g (a - a) else 0) := rfl
        rw [htop, hzero a]
        simp [fsum]
      | succ b ihb =>
        have h1 : fsum (a + (b + 1) + 1) (fun j => if a ≤ j.val then g (j.val - a) else 0) =
            fsum (a + b + 1) (fun j => if a ≤ j.val then g (j.val - a) else 0) +
              (if a ≤ a + b + 1 then g (a + b + 1 - a) else 0) := rfl
        have h2 : fsum (b + 2) (fun r => g r.val) =
            fsum (b + 1) (fun r => g r.val) + g (b + 1) := rfl
        rw [h1, ihb, h2]
        have hge : a ≤ a + b + 1 := by omega
        have hsub : a + b + 1 - a = b + 1 := by omega
        simp [hge, hsub]
    have hdk : d + 1 = k.val + (d - k.val) + 1 := by omega
    let g : Nat → Rat := fun r =>
      (choose (d - k.val) r : Rat) * rpow u (k.val + r) * rpow (1 - u) (d - k.val - r)
    have hL : fsum (d + 1) (fun j =>
        if k.val ≤ j.val then
          (choose (d - k.val) (j.val - k.val) : Rat) * rpow u j.val * rpow (1 - u) (d - j.val)
        else 0) =
        fsum (k.val + (d - k.val) + 1) (fun j => if k.val ≤ j.val then g (j.val - k.val) else 0) := by
      apply fsum_eq_of_eq hdk
      intro i hi
      by_cases hkj : k.val ≤ i
      · simp only [hkj, ↓reduceIte, g]
        have h1 : k.val + (i - k.val) = i := by omega
        have h2 : d - k.val - (i - k.val) = d - i := by omega
        rw [h1, h2]
      · simp [hkj]
    rw [hL, hoff k.val (d - k.val) g]
    apply fsum_congr; intro r
    simp only [g, rpow_add]; grind
  rw [hshift_sum, ← rpow_add_binomial u (1 - u) (d - k.val)]
  have h1 : u + (1 - u) = 1 := by grind
  rw [h1]
  have hpow1 : ∀ m : Nat, rpow 1 m = 1 := fun m => by
    induction m with | zero => rfl | succ t iht => rw [rpow_succ, iht]; grind
  rw [hpow1]; grind

/-- Single-interval Bernstein lower bound on `[0, 1]`. -/
theorem bernstein_ge_of_coeffs (p : Poly) (d : Nat) (hlen : p.length ≤ d + 1) (m : Rat)
    (hc : ∀ j : Fin (d + 1), m ≤ bernsteinCoeff p d j.val) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → m ≤ eval p u := by
  intro u hu0 hu1
  rw [← eval_eq_bernstein p d hlen u]
  have hsum1 := fsum_bernsteinBasis d u
  have hle : fsum (d + 1) (fun j => m * bernsteinBasis d j.val u) ≤
      fsum (d + 1) (fun j => bernsteinCoeff p d j.val * bernsteinBasis d j.val u) := by
    apply fsum_le; intro j
    exact rat_mul_le_mul_right (bernsteinBasis_nonneg d j.val hu0 hu1) (hc j)
  rw [fsum_mul_left, hsum1] at hle
  grind

/-- Single-interval strict Bernstein lower bound on `[0, 1]`. -/
theorem bernstein_gt_of_coeffs (p : Poly) (d : Nat) (hlen : p.length ≤ d + 1) (m : Rat)
    (hc : ∀ j : Fin (d + 1), m < bernsteinCoeff p d j.val) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → m < eval p u := by
  intro u hu0 hu1
  -- Find an index with strictly positive basis weight (since sum = 1 > 0)
  rw [← eval_eq_bernstein p d hlen u]
  have hsum1 := fsum_bernsteinBasis d u
  have hex : ∃ j0 : Fin (d + 1), 0 < bernsteinBasis d j0.val u := by
    apply Classical.byContradiction
    intro hno
    have hall0 : ∀ j : Fin (d + 1), bernsteinBasis d j.val u ≤ 0 := fun j => by
      have : ¬ 0 < bernsteinBasis d j.val u := fun h => hno ⟨j, h⟩
      grind
    have hsumle : fsum (d + 1) (fun j => bernsteinBasis d j.val u) ≤ 0 := by
      have := fsum_le (d + 1) (fun j => bernsteinBasis d j.val u) (fun _ => 0) hall0
      rw [fsum_zero] at this; exact this
    grind
  obtain ⟨j0, hj0⟩ := hex
  have hlt : fsum (d + 1) (fun j => m * bernsteinBasis d j.val u) <
      fsum (d + 1) (fun j => bernsteinCoeff p d j.val * bernsteinBasis d j.val u) := by
    apply fsum_lt_of_le_of_exists_lt
    · intro j
      exact rat_mul_le_mul_right (bernsteinBasis_nonneg d j.val hu0 hu1) (by have := hc j; grind)
    · refine ⟨j0, ?_⟩
      have hpos := Rat.mul_pos (show 0 < bernsteinCoeff p d j0.val - m by have := hc j0; grind) hj0
      grind
  rw [fsum_mul_left, hsum1] at hlt
  grind

/-- Computable Boolean verifier: checks that every Bernstein coefficient of `p` on
each of `K` uniform subintervals of `[0, 1]` is `≥ m`. -/
def subBernsteinCheck (p : Poly) (K : Nat) (m : Rat) : Bool :=
  (List.range K).all fun idx =>
    let q := composeLinear p ((idx : Rat) / (K : Rat)) (1 / (K : Rat))
    let d := q.length
    (List.range (d + 1)).all fun j => decide (m ≤ bernsteinCoeff q d j)

/-- Computable strict Boolean verifier (`> m`). -/
def subBernsteinCheckStrict (p : Poly) (K : Nat) (m : Rat) : Bool :=
  (List.range K).all fun idx =>
    let q := composeLinear p ((idx : Rat) / (K : Rat)) (1 / (K : Rat))
    let d := q.length
    (List.range (d + 1)).all fun j => decide (m < bernsteinCoeff q d j)

theorem list_range_all_true {n : Nat} {f : Nat → Bool}
    (h : (List.range n).all f = true) {i : Nat} (hi : i < n) : f i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.2 hi)

/-- Soundness of `subBernsteinCheck`: kernel-verified `true` implies `∀ u ∈ [0, 1], m ≤ p(u)`. -/
theorem subBernsteinCheck_sound (p : Poly) (K : Nat) (hK : 0 < K) (m : Rat)
    (hcheck : subBernsteinCheck p K m = true) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → m ≤ eval p u := by
  have hKpos : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hK0 : (K : Rat) ≠ 0 := by grind
  -- Induction on `n ≤ K`: holds on `[0, n/K]`
  have hstep : ∀ n : Nat, n ≤ K → ∀ u : Rat, 0 ≤ u → u ≤ (n : Rat) / (K : Rat) → m ≤ eval p u := by
    intro n hn
    induction n with
    | zero =>
      intro u hu0 hu1
      have hu_eq : u = 0 := by
        have h0 : ((0 : Nat) : Rat) / (K : Rat) = 0 := by grind
        grind
      rw [hu_eq]
      have hsub := list_range_all_true hcheck hK
      let q := composeLinear p (((0 : Nat) : Rat) / (K : Rat)) (1 / (K : Rat))
      have hcoeffs : ∀ j : Fin (q.length + 1), m ≤ bernsteinCoeff q q.length j.val := by
        intro j
        have hj := list_range_all_true hsub j.isLt
        exact of_decide_eq_true hj
      have h0 := bernstein_ge_of_coeffs q q.length (Nat.le_succ _) m hcoeffs 0 (by grind) (by grind)
      rw [eval_composeLinear] at h0
      have harg : ((0 : Nat) : Rat) / (K : Rat) + 1 / (K : Rat) * 0 = 0 := by grind
      rw [harg] at h0
      exact h0
    | succ n ih =>
      intro u hu0 hu1
      by_cases hle : u ≤ (n : Rat) / (K : Rat)
      · exact ih (by omega) u hu0 hle
      · have hsub := list_range_all_true hcheck (by omega : n < K)
        let q := composeLinear p ((n : Rat) / (K : Rat)) (1 / (K : Rat))
        have hcoeffs : ∀ j : Fin (q.length + 1), m ≤ bernsteinCoeff q q.length j.val := by
          intro j
          have hj := list_range_all_true hsub j.isLt
          exact of_decide_eq_true hj
        let z := (K : Rat) * u - (n : Rat)
        have hz0 : 0 ≤ z := by
          have hmul : (n : Rat) / (K : Rat) * (K : Rat) ≤ u * (K : Rat) :=
            rat_mul_le_mul_right (by grind) (by grind)
          have hcan : (n : Rat) / (K : Rat) * (K : Rat) = (n : Rat) := by grind
          grind
        have hz1 : z ≤ 1 := by
          have hmul : u * (K : Rat) ≤ ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) :=
            rat_mul_le_mul_right (by grind) hu1
          have hcan : ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) = (n : Rat) + 1 := by
            have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
            rw [hcast]; grind
          grind
        have hq := bernstein_ge_of_coeffs q q.length (Nat.le_succ _) m hcoeffs z hz0 hz1
        rw [eval_composeLinear] at hq
        have harg : (n : Rat) / (K : Rat) + 1 / (K : Rat) * z = u := by
          change (n : Rat) / (K : Rat) + 1 / (K : Rat) * ((K : Rat) * u - (n : Rat)) = u
          grind
        rw [harg] at hq
        exact hq
  intro u hu0 hu1
  apply hstep K (Nat.le_refl K) u hu0
  have hKK : (K : Rat) / (K : Rat) = 1 := by grind
  grind

/-- Soundness of `subBernsteinCheckStrict`: kernel-verified `true` implies `∀ u ∈ [0, 1], m < p(u)`. -/
theorem subBernsteinCheckStrict_sound (p : Poly) (K : Nat) (hK : 0 < K) (m : Rat)
    (hcheck : subBernsteinCheckStrict p K m = true) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → m < eval p u := by
  have hKpos : (0 : Rat) < (K : Rat) := rat_natCast_pos hK
  have hK0 : (K : Rat) ≠ 0 := by grind
  have hstep : ∀ n : Nat, n ≤ K → ∀ u : Rat, 0 ≤ u → u ≤ (n : Rat) / (K : Rat) → m < eval p u := by
    intro n hn
    induction n with
    | zero =>
      intro u hu0 hu1
      have hu_eq : u = 0 := by
        have h0 : ((0 : Nat) : Rat) / (K : Rat) = 0 := by grind
        grind
      rw [hu_eq]
      have hsub := list_range_all_true hcheck hK
      let q := composeLinear p (((0 : Nat) : Rat) / (K : Rat)) (1 / (K : Rat))
      have hcoeffs : ∀ j : Fin (q.length + 1), m < bernsteinCoeff q q.length j.val := by
        intro j
        have hj := list_range_all_true hsub j.isLt
        exact of_decide_eq_true hj
      have h0 := bernstein_gt_of_coeffs q q.length (Nat.le_succ _) m hcoeffs 0 (by grind) (by grind)
      rw [eval_composeLinear] at h0
      have harg : ((0 : Nat) : Rat) / (K : Rat) + 1 / (K : Rat) * 0 = 0 := by grind
      rw [harg] at h0
      exact h0
    | succ n ih =>
      intro u hu0 hu1
      by_cases hle : u ≤ (n : Rat) / (K : Rat)
      · exact ih (by omega) u hu0 hle
      · have hsub := list_range_all_true hcheck (by omega : n < K)
        let q := composeLinear p ((n : Rat) / (K : Rat)) (1 / (K : Rat))
        have hcoeffs : ∀ j : Fin (q.length + 1), m < bernsteinCoeff q q.length j.val := by
          intro j
          have hj := list_range_all_true hsub j.isLt
          exact of_decide_eq_true hj
        let z := (K : Rat) * u - (n : Rat)
        have hz0 : 0 ≤ z := by
          have hmul : (n : Rat) / (K : Rat) * (K : Rat) ≤ u * (K : Rat) :=
            rat_mul_le_mul_right (by grind) (by grind)
          have hcan : (n : Rat) / (K : Rat) * (K : Rat) = (n : Rat) := by grind
          grind
        have hz1 : z ≤ 1 := by
          have hmul : u * (K : Rat) ≤ ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) :=
            rat_mul_le_mul_right (by grind) hu1
          have hcan : ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) = (n : Rat) + 1 := by
            have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
            rw [hcast]; grind
          grind
        have hq := bernstein_gt_of_coeffs q q.length (Nat.le_succ _) m hcoeffs z hz0 hz1
        rw [eval_composeLinear] at hq
        have harg : (n : Rat) / (K : Rat) + 1 / (K : Rat) * z = u := by
          change (n : Rat) / (K : Rat) + 1 / (K : Rat) * ((K : Rat) * u - (n : Rat)) = u
          grind
        rw [harg] at hq
        exact hq
  intro u hu0 hu1
  apply hstep K (Nat.le_refl K) u hu0
  have hKK : (K : Rat) / (K : Rat) = 1 := by grind
  grind

/-! ### Exact 2D Separable Polynomial Calculus on Rectangles & Trapezoids -/

/-- Bivariate separable polynomial `∑_r f_r(s) * g_r(t)`. -/
abbrev Poly2 := List (Poly × Poly)

namespace Poly2

def eval2 : Poly2 → Rat → Rat → Rat
  | [], _, _ => 0
  | (f, g) :: rest, s, t => Poly.eval f s * Poly.eval g t + eval2 rest s t

def add2 (P Q : Poly2) : Poly2 := P ++ Q

def scale2 (c : Rat) : Poly2 → Poly2
  | [] => []
  | (f, g) :: rest => (Poly.scale c f, g) :: scale2 c rest

def neg2 (P : Poly2) : Poly2 := scale2 (-1) P

def sub2 (P Q : Poly2) : Poly2 := add2 P (neg2 Q)

/-- Slice `t ↦ Q(s, t)` as a univariate polynomial in `t`. -/
def sliceS : Poly2 → Rat → Poly
  | [], _ => []
  | (f, g) :: rest, s => Poly.add (Poly.scale (Poly.eval f s) g) (sliceS rest s)

theorem eval_sliceS (Q : Poly2) (s t : Rat) :
    Poly.eval (sliceS Q s) t = eval2 Q s t := by
  induction Q with
  | nil => rfl
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    simp only [sliceS, eval2, Poly.eval_add, Poly.eval_scale, ih]

theorem eval2_add2 (P Q : Poly2) (s t : Rat) :
    eval2 (add2 P Q) s t = eval2 P s t + eval2 Q s t := by
  induction P with
  | nil => simp [add2, eval2]; grind
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    change Poly.eval f s * Poly.eval g t + eval2 (add2 rest Q) s t =
      (Poly.eval f s * Poly.eval g t + eval2 rest s t) + eval2 Q s t
    rw [ih]; grind

theorem eval2_scale2 (c : Rat) (P : Poly2) (s t : Rat) :
    eval2 (scale2 c P) s t = c * eval2 P s t := by
  induction P with
  | nil => simp [scale2, eval2]
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    simp only [scale2, eval2, Poly.eval_scale, ih]; grind

theorem eval2_neg2 (P : Poly2) (s t : Rat) :
    eval2 (neg2 P) s t = -eval2 P s t := by
  unfold neg2; rw [eval2_scale2]; grind

theorem eval2_sub2 (P Q : Poly2) (s t : Rat) :
    eval2 (sub2 P Q) s t = eval2 P s t - eval2 Q s t := by
  unfold sub2; rw [eval2_add2, eval2_neg2]; grind

/-- Univariate outer integrand `s ↦ ∫_{ℓ0 + ℓ1 s}^{u0 + u1 s} Q(s, t) dt`. -/
def innerPoly (Q : Poly2) (ℓ0 ℓ1 u0 u1 : Rat) : Poly :=
  match Q with
  | [] => []
  | (f, g) :: rest =>
    let G := Poly.antideriv g
    Poly.add
      (Poly.mul f (Poly.sub (Poly.composeLinear G u0 u1) (Poly.composeLinear G ℓ0 ℓ1)))
      (innerPoly rest ℓ0 ℓ1 u0 u1)

theorem eval_innerPoly (Q : Poly2) (ℓ0 ℓ1 u0 u1 s : Rat) :
    Poly.eval (innerPoly Q ℓ0 ℓ1 u0 u1) s =
      Poly.int (sliceS Q s) (ℓ0 + ℓ1 * s) (u0 + u1 * s) := by
  induction Q with
  | nil => simp [innerPoly, sliceS, Poly.int_zero]
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    simp only [innerPoly, sliceS, Poly.eval_add, Poly.eval_mul, Poly.eval_sub,
      Poly.eval_composeLinear, Poly.int_add, Poly.int_scale, ih]
    unfold Poly.int
    grind

/-- Exact double integral over trapezoid `a ≤ s ≤ b`, `ℓ0 + ℓ1 s ≤ t ≤ u0 + u1 s`. -/
def intTrap (Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat) : Rat :=
  Poly.int (innerPoly Q ℓ0 ℓ1 u0 u1) a b

/-- Exact double integral over rectangle `[a, b] × [c, d]`. -/
def intRect : Poly2 → Rat → Rat → Rat → Rat → Rat
  | [], _, _, _, _ => 0
  | (f, g) :: rest, a, b, c, d => Poly.int f a b * Poly.int g c d + intRect rest a b c d

theorem intRect_eq_intTrap (Q : Poly2) (a b c d : Rat) :
    intRect Q a b c d = intTrap Q a b c 0 d 0 := by
  induction Q with
  | nil => simp [intRect, intTrap, innerPoly, Poly.int_zero]
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    simp only [intRect, intTrap, innerPoly, Poly.int_add] at ih ⊢
    rw [ih]
    congr 1
    have hconst : Poly.int (Poly.mul f
        (Poly.sub (Poly.composeLinear (Poly.antideriv g) d 0)
                  (Poly.composeLinear (Poly.antideriv g) c 0))) a b =
        Poly.int (Poly.scale (Poly.int g c d) f) a b := by
      apply Poly.int_congr; intro x
      rw [Poly.eval_mul, Poly.eval_sub, Poly.eval_composeLinear, Poly.eval_composeLinear,
        Poly.eval_scale]
      have hd0 : d + 0 * x = d := by grind
      have hc0 : c + 0 * x = c := by grind
      rw [hd0, hc0]; unfold Poly.int; grind
    rw [hconst, Poly.int_scale]; grind

theorem intTrap_add2 (P Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap (add2 P Q) a b ℓ0 ℓ1 u0 u1 =
      intTrap P a b ℓ0 ℓ1 u0 u1 + intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  unfold intTrap
  rw [← Poly.int_add]
  apply Poly.int_congr; intro s
  rw [Poly.eval_add, eval_innerPoly, eval_innerPoly, eval_innerPoly, ← Poly.int_add]
  apply Poly.int_congr; intro t
  rw [Poly.eval_add, eval_sliceS, eval_sliceS, eval_sliceS, eval2_add2]

theorem intTrap_scale2 (c : Rat) (Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap (scale2 c Q) a b ℓ0 ℓ1 u0 u1 = c * intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  unfold intTrap
  rw [← Poly.int_scale]
  apply Poly.int_congr; intro s
  rw [Poly.eval_scale, eval_innerPoly, eval_innerPoly, ← Poly.int_scale]
  apply Poly.int_congr; intro t
  rw [Poly.eval_scale, eval_sliceS, eval_sliceS, eval2_scale2]

theorem intTrap_sub2 (P Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap (sub2 P Q) a b ℓ0 ℓ1 u0 u1 =
      intTrap P a b ℓ0 ℓ1 u0 u1 - intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  unfold sub2 neg2; rw [intTrap_add2, intTrap_scale2]; grind

theorem intTrap_split_x (Q : Poly2) (a m b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap Q a m ℓ0 ℓ1 u0 u1 + intTrap Q m b ℓ0 ℓ1 u0 u1 =
      intTrap Q a b ℓ0 ℓ1 u0 u1 :=
  Poly.int_split _ a m b

theorem intTrap_split_y (Q : Poly2) (a b ℓ0 ℓ1 m0 m1 u0 u1 : Rat) :
    intTrap Q a b ℓ0 ℓ1 m0 m1 + intTrap Q a b m0 m1 u0 u1 =
      intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  unfold intTrap
  rw [← Poly.int_add]
  apply Poly.int_congr; intro s
  rw [Poly.eval_add, eval_innerPoly, eval_innerPoly, eval_innerPoly, Poly.int_split]

/-- **Universal 2D Rational Trapezoid Positivity** (6 lines from 1D positivity!). -/
theorem intTrap_nonneg_of_pointwise (Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat)
    (hab : a ≤ b)
    (hlu : ∀ s : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ u0 + u1 * s)
    (hQ : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s → 0 ≤ eval2 Q s t) :
    0 ≤ intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  unfold intTrap
  apply Poly.int_nonneg_of_pointwise _ a b hab
  intro s hs1 hs2
  rw [eval_innerPoly]
  apply Poly.int_nonneg_of_pointwise _ (ℓ0 + ℓ1 * s) (u0 + u1 * s) (hlu s hs1 hs2)
  intro t ht1 ht2
  rw [eval_sliceS]
  exact hQ s t hs1 hs2 ht1 ht2

theorem intTrap_le_of_pointwise (P Q : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat)
    (hab : a ≤ b)
    (hlu : ∀ s : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ u0 + u1 * s)
    (hPQ : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s → eval2 P s t ≤ eval2 Q s t) :
    intTrap P a b ℓ0 ℓ1 u0 u1 ≤ intTrap Q a b ℓ0 ℓ1 u0 u1 := by
  have h := intTrap_nonneg_of_pointwise (sub2 Q P) a b ℓ0 ℓ1 u0 u1 hab hlu (fun s t h1 h2 h3 h4 => by
    rw [eval2_sub2]; have := hPQ s t h1 h2 h3 h4; grind)
  rw [intTrap_sub2] at h; grind

theorem intRect_le_of_pointwise (P Q : Poly2) (a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hPQ : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → eval2 P s t ≤ eval2 Q s t) :
    intRect P a b c d ≤ intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap]
  exact intTrap_le_of_pointwise P Q a b c 0 d 0 hab (fun s _ _ => by grind)
    (fun s t h1 h2 h3 h4 => hPQ s t h1 h2 (by grind) (by grind))

theorem intRect_split_x (Q : Poly2) (a m b c d : Rat) :
    intRect Q a m c d + intRect Q m b c d = intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap, intRect_eq_intTrap]
  exact intTrap_split_x Q a m b c 0 d 0

theorem intRect_split_y (Q : Poly2) (a b c m d : Rat) :
    intRect Q a b c m + intRect Q a b m d = intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap, intRect_eq_intTrap]
  exact intTrap_split_y Q a b c 0 m 0 d 0

/-- Constant 2D polynomial `(s, t) ↦ c`. -/
def const2 (c : Rat) : Poly2 := [([c], [1])]

theorem eval2_const2 (c s t : Rat) : eval2 (const2 c) s t = c := by
  simp [const2, eval2, Poly.eval]; grind

/-- Product of two separable 2D polynomials. -/
def mul2 : Poly2 → Poly2 → Poly2
  | [], _ => []
  | (f, g) :: rest, Q =>
      add2 (Q.map (fun pq => (Poly.mul f pq.1, Poly.mul g pq.2))) (mul2 rest Q)

private theorem eval2_mulSingle (f g : Poly) (Q : Poly2) (s t : Rat) :
    eval2 (Q.map (fun pq => (Poly.mul f pq.1, Poly.mul g pq.2))) s t =
      (Poly.eval f s * Poly.eval g t) * eval2 Q s t := by
  induction Q with
  | nil => simp [eval2]
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [List.map, eval2, Poly.eval_mul, ih]; grind

theorem eval2_mul2 (P Q : Poly2) (s t : Rat) :
    eval2 (mul2 P Q) s t = eval2 P s t * eval2 Q s t := by
  induction P with
  | nil => simp [mul2, eval2]
  | cons fg rest ih =>
    rcases fg with ⟨f, g⟩
    simp only [mul2, eval2_add2, eval2_mulSingle, eval2, ih]; grind

theorem intTrap_zero (a b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap ([] : Poly2) a b ℓ0 ℓ1 u0 u1 = 0 := by
  simp [intTrap, innerPoly, Poly.int_zero]

theorem intTrap_self_x (Q : Poly2) (a ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap Q a a ℓ0 ℓ1 u0 u1 = 0 := by
  unfold intTrap Poly.int; grind

theorem intTrap_self_y (Q : Poly2) (a b m0 m1 : Rat) :
    intTrap Q a b m0 m1 m0 m1 = 0 := by
  unfold intTrap
  have h0 : Poly.int (innerPoly Q m0 m1 m0 m1) a b = Poly.int ([] : Poly) a b := by
    apply Poly.int_congr; intro s
    rw [eval_innerPoly, Poly.eval_nil]
    unfold Poly.int; grind
  rw [h0, Poly.int_zero]

theorem intRect_zero (a b c d : Rat) : intRect ([] : Poly2) a b c d = 0 := rfl

theorem intRect_self_x (Q : Poly2) (a c d : Rat) : intRect Q a a c d = 0 := by
  rw [intRect_eq_intTrap, intTrap_self_x]

theorem intRect_self_y (Q : Poly2) (a b c : Rat) : intRect Q a b c c = 0 := by
  rw [intRect_eq_intTrap, intTrap_self_y]

theorem intRect_add2 (P Q : Poly2) (a b c d : Rat) :
    intRect (add2 P Q) a b c d = intRect P a b c d + intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap, intRect_eq_intTrap, intTrap_add2]

theorem intRect_sub2 (P Q : Poly2) (a b c d : Rat) :
    intRect (sub2 P Q) a b c d = intRect P a b c d - intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap, intRect_eq_intTrap, intTrap_sub2]

theorem intRect_scale2 (k : Rat) (Q : Poly2) (a b c d : Rat) :
    intRect (scale2 k Q) a b c d = k * intRect Q a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap, intTrap_scale2]

theorem intRect_const2 (c a b u v : Rat) :
    intRect (const2 c) a b u v = c * (b - a) * (v - u) := by
  simp only [const2, intRect]
  have h1 : Poly.int [c] a b = c * (b - a) := by
    simp [Poly.int, Poly.antideriv, Poly.antiderivAux, Poly.eval]; grind
  have h2 : Poly.int [1] u v = v - u := by
    simp [Poly.int, Poly.antideriv, Poly.antiderivAux, Poly.eval]; grind
  rw [h1, h2]; grind

theorem intTrap_const2 (c a b ℓ0 ℓ1 u0 u1 : Rat) :
    intTrap (const2 c) a b ℓ0 ℓ1 u0 u1 =
      c * ((u0 - ℓ0) * (b - a) + (u1 - ℓ1) * (b * b - a * a) / 2) := by
  unfold intTrap
  have hlin : Poly.int (innerPoly (const2 c) ℓ0 ℓ1 u0 u1) a b =
      Poly.int [c * (u0 - ℓ0), c * (u1 - ℓ1)] a b := by
    apply Poly.int_congr; intro s
    rw [eval_innerPoly]
    have hslice : Poly.int (sliceS (const2 c) s) (ℓ0 + ℓ1 * s) (u0 + u1 * s) =
        Poly.int [c] (ℓ0 + ℓ1 * s) (u0 + u1 * s) := by
      apply Poly.int_congr; intro t
      rw [eval_sliceS, eval2_const2]; simp [Poly.eval]; grind
    rw [hslice]
    simp [Poly.int, Poly.antideriv, Poly.antiderivAux, Poly.eval]; grind
  rw [hlin]
  simp [Poly.int, Poly.antideriv, Poly.antiderivAux, Poly.eval]; grind

/-- Zero-`posPart` 2D majorant bound on a trapezoid: if `H ≤ M`, `0 ≤ M`, and `0 ≤ B ≤ 1`,
then `∬_T H·B ≤ ∬_T M`. -/
theorem intTrap_mul2_le_majorant (H M B : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat)
    (hab : a ≤ b)
    (hlu : ∀ s : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ u0 + u1 * s)
    (hHM : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s →
      eval2 H s t ≤ eval2 M s t)
    (hM0 : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s →
      0 ≤ eval2 M s t)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s →
      0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intTrap (mul2 H B) a b ℓ0 ℓ1 u0 u1 ≤ intTrap M a b ℓ0 ℓ1 u0 u1 := by
  apply intTrap_le_of_pointwise _ _ a b ℓ0 ℓ1 u0 u1 hab hlu
  intro s t hs1 hs2 ht1 ht2
  rw [eval2_mul2]
  have h1 := hHM s t hs1 hs2 ht1 ht2
  have h2 := hM0 s t hs1 hs2 ht1 ht2
  rcases hB s t hs1 hs2 ht1 ht2 with ⟨hb0, hb1⟩
  by_cases hH : eval2 H s t ≤ 0
  · have hprod : eval2 H s t * eval2 B s t ≤ 0 := by
      have hneg : 0 ≤ (-eval2 H s t) * eval2 B s t :=
        Rat.mul_nonneg (by grind) hb0
      grind
    grind
  · have hpos : 0 ≤ eval2 H s t := by grind
    have hmul : eval2 H s t * eval2 B s t ≤ eval2 H s t := by
      have hsub : 0 ≤ eval2 H s t * (1 - eval2 B s t) :=
        Rat.mul_nonneg hpos (by grind)
      grind
    grind

theorem intTrap_mul2_nonpos (H B : Poly2) (a b ℓ0 ℓ1 u0 u1 : Rat)
    (hab : a ≤ b)
    (hlu : ∀ s : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ u0 + u1 * s)
    (hH : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s →
      eval2 H s t ≤ 0)
    (hB0 : ∀ s t : Rat, a ≤ s → s ≤ b → ℓ0 + ℓ1 * s ≤ t → t ≤ u0 + u1 * s →
      0 ≤ eval2 B s t) :
    intTrap (mul2 H B) a b ℓ0 ℓ1 u0 u1 ≤ 0 := by
  have h := intTrap_le_of_pointwise (mul2 H B) ([] : Poly2) a b ℓ0 ℓ1 u0 u1 hab hlu
    (fun s t hs1 hs2 ht1 ht2 => by
      rw [eval2_mul2]; simp only [eval2]
      have h1 := hH s t hs1 hs2 ht1 ht2
      have h2 := hB0 s t hs1 hs2 ht1 ht2
      have hneg : 0 ≤ (-eval2 H s t) * eval2 B s t := Rat.mul_nonneg (by grind) h2
      grind)
  rw [intTrap_zero] at h; exact h

theorem intRect_mul2_le_majorant (H M B : Poly2) (a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hHM : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → eval2 H s t ≤ eval2 M s t)
    (hM0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 M s t)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intRect (mul2 H B) a b c d ≤ intRect M a b c d := by
  rw [intRect_eq_intTrap, intRect_eq_intTrap]
  exact intTrap_mul2_le_majorant H M B a b c 0 d 0 hab (fun s _ _ => by grind)
    (fun s t h1 h2 h3 h4 => hHM s t h1 h2 (by grind) (by grind))
    (fun s t h1 h2 h3 h4 => hM0 s t h1 h2 (by grind) (by grind))
    (fun s t h1 h2 h3 h4 => hB s t h1 h2 (by grind) (by grind))

theorem intRect_mul2_nonpos (H B : Poly2) (a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → eval2 H s t ≤ 0)
    (hB0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t) :
    intRect (mul2 H B) a b c d ≤ 0 := by
  rw [intRect_eq_intTrap]
  exact intTrap_mul2_nonpos H B a b c 0 d 0 hab (fun s _ _ => by grind)
    (fun s t h1 h2 h3 h4 => hH s t h1 h2 (by grind) (by grind))
    (fun s t h1 h2 h3 h4 => hB0 s t h1 h2 (by grind) (by grind))

/-! #### Partition-Invariant Cut Integrals (Horizontal, Diagonal, Anti-Diagonal) -/

/-- Clamp `x` to `[lo, hi]`. -/
def clamp (lo hi x : Rat) : Rat := min hi (max lo x)

theorem clamp_ge (lo hi x : Rat) (h : lo ≤ hi) : lo ≤ clamp lo hi x := by
  unfold clamp; grind

theorem clamp_le (lo hi x : Rat) : clamp lo hi x ≤ hi := by
  unfold clamp; grind

theorem clamp_mono (lo hi x y : Rat) (hxy : x ≤ y) : clamp lo hi x ≤ clamp lo hi y := by
  unfold clamp; grind

theorem clamp_ge_arg_of_ne (a b x y : Rat) (hxy : x ≤ y) (hne : clamp a b x ≠ clamp a b y) :
    x ≤ clamp a b x := by
  unfold clamp at hne ⊢; grind

theorem clamp_le_arg_of_ne (a b x y : Rat) (hxy : x ≤ y) (hne : clamp a b x ≠ clamp a b y) :
    clamp a b y ≤ y := by
  unfold clamp at hne ⊢; grind

theorem clamp_ge_arg_of_ne_hi (a b x : Rat) (hab : a ≤ b) (hne : clamp a b x ≠ b) :
    x ≤ clamp a b x := by
  unfold clamp at hne ⊢; grind

theorem clamp_le_arg_of_ne_lo (a b x : Rat) (hab : a ≤ b) (hne : clamp a b x ≠ a) :
    clamp a b x ≤ x := by
  unfold clamp at hne ⊢; grind

/-- Exact integral of `Q` over `{(s, t) ∈ [a, b] × [c, d] : t ≤ y0}`. -/
def intBelowConst (Q : Poly2) (y0 a b c d : Rat) : Rat :=
  intRect Q a b c (clamp c d y0)

theorem intBelowConst_split_x (Q : Poly2) (y0 a m b c d : Rat) :
    intBelowConst Q y0 a m c d + intBelowConst Q y0 m b c d = intBelowConst Q y0 a b c d :=
  intRect_split_x Q a m b c (clamp c d y0)

theorem intBelowConst_split_y (Q : Poly2) (y0 a b c m d : Rat) (hcm : c ≤ m) (hmd : m ≤ d) :
    intBelowConst Q y0 a b c m + intBelowConst Q y0 a b m d = intBelowConst Q y0 a b c d := by
  unfold intBelowConst clamp
  by_cases hy1 : y0 ≤ c
  · have e1 : min m (max c y0) = c := by grind
    have e2 : min d (max m y0) = m := by grind
    have e3 : min d (max c y0) = c := by grind
    rw [e1, e2, e3, intRect_self_y, intRect_self_y]; grind
  · by_cases hy2 : y0 ≤ m
    · have e1 : min m (max c y0) = y0 := by grind
      have e2 : min d (max m y0) = m := by grind
      have e3 : min d (max c y0) = y0 := by grind
      rw [e1, e2, e3, intRect_self_y]; grind
    · by_cases hy3 : y0 ≤ d
      · have e1 : min m (max c y0) = m := by grind
        have e2 : min d (max m y0) = y0 := by grind
        have e3 : min d (max c y0) = y0 := by grind
        rw [e1, e2, e3, intRect_split_y]
      · have e1 : min m (max c y0) = m := by grind
        have e2 : min d (max m y0) = d := by grind
        have e3 : min d (max c y0) = d := by grind
        rw [e1, e2, e3, intRect_split_y]

theorem intRect_mul2_le_belowConst (H M B : Poly2) (y0 a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hHM : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ y0 → eval2 H s t ≤ eval2 M s t)
    (hM0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ y0 → 0 ≤ eval2 M s t)
    (hHhi : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → y0 ≤ t → eval2 H s t ≤ 0)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intRect (mul2 H B) a b c d ≤ intBelowConst M y0 a b c d := by
  unfold intBelowConst
  let ym := clamp c d y0
  have hcym : c ≤ ym := clamp_ge c d y0 hcd
  have hymd : ym ≤ d := clamp_le c d y0
  rw [← intRect_split_y (mul2 H B) a b c ym d]
  have h1 : intRect (mul2 H B) a b c ym ≤ intRect M a b c ym := by
    by_cases hyc : y0 ≤ c
    · have e : ym = c := by unfold ym clamp; grind
      rw [e, intRect_self_y, intRect_self_y]; grind
    · have hym_le : ym ≤ y0 := by unfold ym clamp; grind
      exact intRect_mul2_le_majorant H M B a b c ym hab hcym
        (fun s t h1 h2 h3 h4 => hHM s t h1 h2 h3 (by grind) (by grind))
        (fun s t h1 h2 h3 h4 => hM0 s t h1 h2 h3 (by grind) (by grind))
        (fun s t h1 h2 h3 h4 => hB s t h1 h2 h3 (by grind))
  have h2 : intRect (mul2 H B) a b ym d ≤ 0 := by
    by_cases hyd : d ≤ y0
    · have e : ym = d := by unfold ym clamp; grind
      rw [e, intRect_self_y]; grind
    · have hym_ge : y0 ≤ ym := by unfold ym clamp; grind
      exact intRect_mul2_nonpos H B a b ym d hab hymd
        (fun s t h1 h2 h3 h4 => hHhi s t h1 h2 (by grind) h4 (by grind))
        (fun s t h1 h2 h3 h4 => (hB s t h1 h2 (by grind) h4).1)
  grind

/-- Exact integral of `Q` over `{(s, t) ∈ [a, b] × [c, d] : t ≤ s}`. -/
def intBelowDiag (Q : Poly2) (a b c d : Rat) : Rat :=
  intTrap Q (clamp a b c) (clamp a b d) c 0 0 1 + intRect Q (clamp a b d) b c d

theorem intBelowDiag_add2 (P Q : Poly2) (a b c d : Rat) :
    intBelowDiag (add2 P Q) a b c d = intBelowDiag P a b c d + intBelowDiag Q a b c d := by
  unfold intBelowDiag; rw [intTrap_add2, intRect_add2]; grind

theorem intBelowDiag_sub2 (P Q : Poly2) (a b c d : Rat) :
    intBelowDiag (sub2 P Q) a b c d = intBelowDiag P a b c d - intBelowDiag Q a b c d := by
  unfold intBelowDiag; rw [intTrap_sub2, intRect_sub2]; grind

theorem intBelowDiag_split_x (Q : Poly2) (a m b c d : Rat)
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d) :
    intBelowDiag Q a m c d + intBelowDiag Q m b c d = intBelowDiag Q a b c d := by
  unfold intBelowDiag clamp
  by_cases hm1 : m ≤ c
  · have e1 : min m (max a c) = m := by grind
    have e2 : min m (max a d) = m := by grind
    have e3 : min b (max m c) = min b (max a c) := by grind
    have e4 : min b (max m d) = min b (max a d) := by grind
    rw [e1, e2, e3, e4, intTrap_self_x, intRect_self_x]; grind
  · by_cases hm2 : m ≤ d
    · have e1 : min m (max a c) = min b (max a c) := by grind
      have e2 : min m (max a d) = m := by grind
      have e3 : min b (max m c) = m := by grind
      have e4 : min b (max m d) = min b (max a d) := by grind
      rw [e1, e2, e3, e4, intRect_self_x]
      have hsp := intTrap_split_x Q (min b (max a c)) m (min b (max a d)) c 0 0 1
      grind
    · have e1 : min m (max a c) = min b (max a c) := by grind
      have e2 : min m (max a d) = min b (max a d) := by grind
      have e3 : min b (max m c) = m := by grind
      have e4 : min b (max m d) = m := by grind
      rw [e1, e2, e3, e4, intTrap_self_x]
      have hsp := intRect_split_x Q (min b (max a d)) m b c d
      grind

theorem intBelowDiag_split_y (Q : Poly2) (a b c m d : Rat) :
    intBelowDiag Q a b c m + intBelowDiag Q a b m d = intBelowDiag Q a b c d := by
  unfold intBelowDiag
  let sC := clamp a b c
  let sM := clamp a b m
  let sD := clamp a b d
  change (intTrap Q sC sM c 0 0 1 + intRect Q sM b c m) +
         (intTrap Q sM sD m 0 0 1 + intRect Q sD b m d) =
         intTrap Q sC sD c 0 0 1 + intRect Q sD b c d
  have h1 : intRect Q sM b c m = intRect Q sM sD c m + intRect Q sD b c m :=
    (intRect_split_x Q sM sD b c m).symm
  have h2 : intRect Q sM sD c m + intTrap Q sM sD m 0 0 1 = intTrap Q sM sD c 0 0 1 := by
    rw [intRect_eq_intTrap, intTrap_split_y]
  have h3 : intTrap Q sC sM c 0 0 1 + intTrap Q sM sD c 0 0 1 = intTrap Q sC sD c 0 0 1 :=
    intTrap_split_x Q sC sM sD c 0 0 1
  have h4 : intRect Q sD b c m + intRect Q sD b m d = intRect Q sD b c d :=
    intRect_split_y Q sD b c m d
  grind

theorem intRect_mul2_le_belowDiag (H M B : Poly2) (a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hHM : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ s → eval2 H s t ≤ eval2 M s t)
    (hM0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ s → 0 ≤ eval2 M s t)
    (hHup : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → s ≤ t → eval2 H s t ≤ 0)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intRect (mul2 H B) a b c d ≤ intBelowDiag M a b c d := by
  unfold intBelowDiag
  let sLo := clamp a b c
  let sHi := clamp a b d
  have haLo : a ≤ sLo := clamp_ge a b c hab
  have hLoHi : sLo ≤ sHi := clamp_mono a b c d hcd
  have hHib : sHi ≤ b := clamp_le a b d
  have hsp : intRect (mul2 H B) a b c d =
      intRect (mul2 H B) a sLo c d + intRect (mul2 H B) sLo sHi c d +
      intRect (mul2 H B) sHi b c d := by
    rw [← intRect_split_x (mul2 H B) a sLo b c d, ← intRect_split_x (mul2 H B) sLo sHi b c d]; grind
  rw [hsp]
  have hleft : intRect (mul2 H B) a sLo c d ≤ 0 := by
    by_cases hac : c ≤ a
    · have e : sLo = a := by dsimp only [sLo, clamp]; grind
      rw [e, intRect_self_x]; grind
    · have hLo_le : sLo ≤ c := by dsimp only [sLo, clamp]; grind
      exact intRect_mul2_nonpos H B a sLo c d haLo hcd
        (fun s t h1 h2 h3 h4 => hHup s t h1 (by grind) h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => (hB s t h1 (by grind) h3 h4).1)
  have hmid : intRect (mul2 H B) sLo sHi c d ≤ intTrap M sLo sHi c 0 0 1 := by
    by_cases htriv : sLo = sHi
    · rw [htriv, intRect_self_x, intTrap_self_x]; grind
    · have hcLo : c ≤ sLo := by dsimp only [sLo, sHi, clamp] at htriv ⊢; grind
      have hHid : sHi ≤ d := by dsimp only [sLo, sHi, clamp] at htriv ⊢; grind
      rw [intRect_eq_intTrap, ← intTrap_split_y (mul2 H B) sLo sHi c 0 0 1 d 0]
      have hlow : intTrap (mul2 H B) sLo sHi c 0 0 1 ≤ intTrap M sLo sHi c 0 0 1 :=
        intTrap_mul2_le_majorant H M B sLo sHi c 0 0 1 hLoHi
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hHM s t (by grind) (by grind) (by grind) (by grind) (by grind))
          (fun s t hs1 hs2 ht1 ht2 => hM0 s t (by grind) (by grind) (by grind) (by grind) (by grind))
          (fun s t hs1 hs2 ht1 ht2 => hB s t (by grind) (by grind) (by grind) (by grind))
      have hup : intTrap (mul2 H B) sLo sHi 0 1 d 0 ≤ 0 :=
        intTrap_mul2_nonpos H B sLo sHi 0 1 d 0 hLoHi
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hHup s t (by grind) (by grind) (by grind) (by grind) (by grind))
          (fun s t hs1 hs2 ht1 ht2 => (hB s t (by grind) (by grind) (by grind) (by grind)).1)
      grind
  have hright : intRect (mul2 H B) sHi b c d ≤ intRect M sHi b c d := by
    by_cases hdb : b ≤ d
    · have e : sHi = b := by dsimp only [sHi, clamp]; grind
      rw [e, intRect_self_x, intRect_self_x]; grind
    · have hdHi : d ≤ sHi := by dsimp only [sHi, clamp]; grind
      exact intRect_mul2_le_majorant H M B sHi b c d hHib hcd
        (fun s t h1 h2 h3 h4 => hHM s t (by grind) h2 h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => hM0 s t (by grind) h2 h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => hB s t (by grind) h2 h3 h4)
  change _ ≤ intTrap M sLo sHi c 0 0 1 + intRect M sHi b c d
  grind

/-- Exact integral of `Q` over `{(s, t) ∈ [a, b] × [c, d] : t ≤ α - s}`. -/
def intBelowAntiDiag (Q : Poly2) (α a b c d : Rat) : Rat :=
  intRect Q a (clamp a b (α - d)) c d + intTrap Q (clamp a b (α - d)) (clamp a b (α - c)) c 0 α (-1)

/-- Exact integral of `Q` over `{(s, t) ∈ [a, b] × [c, d] : α - s ≤ t}`. -/
def intAboveAntiDiag (Q : Poly2) (α a b c d : Rat) : Rat :=
  intTrap Q (clamp a b (α - d)) (clamp a b (α - c)) α (-1) d 0 + intRect Q (clamp a b (α - c)) b c d

theorem intBelowAntiDiag_add2 (P Q : Poly2) (α a b c d : Rat) :
    intBelowAntiDiag (add2 P Q) α a b c d =
      intBelowAntiDiag P α a b c d + intBelowAntiDiag Q α a b c d := by
  unfold intBelowAntiDiag; rw [intRect_add2, intTrap_add2]; grind

theorem intBelowAntiDiag_sub2 (P Q : Poly2) (α a b c d : Rat) :
    intBelowAntiDiag (sub2 P Q) α a b c d =
      intBelowAntiDiag P α a b c d - intBelowAntiDiag Q α a b c d := by
  unfold intBelowAntiDiag; rw [intRect_sub2, intTrap_sub2]; grind

theorem intBelowAntiDiag_plus_above (Q : Poly2) (α a b c d : Rat) :
    intBelowAntiDiag Q α a b c d + intAboveAntiDiag Q α a b c d = intRect Q a b c d := by
  unfold intBelowAntiDiag intAboveAntiDiag
  let sLo := clamp a b (α - d)
  let sHi := clamp a b (α - c)
  change (intRect Q a sLo c d + intTrap Q sLo sHi c 0 α (-1)) +
         (intTrap Q sLo sHi α (-1) d 0 + intRect Q sHi b c d) = intRect Q a b c d
  have h1 : intTrap Q sLo sHi c 0 α (-1) + intTrap Q sLo sHi α (-1) d 0 =
      intRect Q sLo sHi c d := by
    rw [intTrap_split_y, ← intRect_eq_intTrap]
  have h2 : intRect Q a sLo c d + intRect Q sLo sHi c d + intRect Q sHi b c d =
      intRect Q a b c d := by
    rw [intRect_split_x, intRect_split_x]
  grind

theorem intBelowAntiDiag_split_x (Q : Poly2) (α a m b c d : Rat)
    (ham : a ≤ m) (hmb : m ≤ b) (hcd : c ≤ d) :
    intBelowAntiDiag Q α a m c d + intBelowAntiDiag Q α m b c d =
      intBelowAntiDiag Q α a b c d := by
  unfold intBelowAntiDiag clamp
  by_cases hm1 : m ≤ α - d
  · have e1 : min m (max a (α - d)) = m := by grind
    have e2 : min m (max a (α - c)) = m := by grind
    have e3 : min b (max m (α - d)) = min b (max a (α - d)) := by grind
    have e4 : min b (max m (α - c)) = min b (max a (α - c)) := by grind
    rw [e1, e2, e3, e4, intTrap_self_x]
    have hsp := intRect_split_x Q a m (min b (max a (α - d))) c d
    grind
  · by_cases hm2 : m ≤ α - c
    · have e1 : min m (max a (α - d)) = min b (max a (α - d)) := by grind
      have e2 : min m (max a (α - c)) = m := by grind
      have e3 : min b (max m (α - d)) = m := by grind
      have e4 : min b (max m (α - c)) = min b (max a (α - c)) := by grind
      rw [e1, e2, e3, e4, intRect_self_x]
      have hsp := intTrap_split_x Q (min b (max a (α - d))) m (min b (max a (α - c))) c 0 α (-1)
      grind
    · have e1 : min m (max a (α - d)) = min b (max a (α - d)) := by grind
      have e2 : min m (max a (α - c)) = min b (max a (α - c)) := by grind
      have e3 : min b (max m (α - d)) = m := by grind
      have e4 : min b (max m (α - c)) = m := by grind
      rw [e1, e2, e3, e4, intRect_self_x, intTrap_self_x]; grind

theorem intBelowAntiDiag_split_y (Q : Poly2) (α a b c m d : Rat) :
    intBelowAntiDiag Q α a b c m + intBelowAntiDiag Q α a b m d =
      intBelowAntiDiag Q α a b c d := by
  unfold intBelowAntiDiag
  let sD := clamp a b (α - d)
  let sM := clamp a b (α - m)
  let sC := clamp a b (α - c)
  change (intRect Q a sM c m + intTrap Q sM sC c 0 α (-1)) +
         (intRect Q a sD m d + intTrap Q sD sM m 0 α (-1)) =
         intRect Q a sD c d + intTrap Q sD sC c 0 α (-1)
  have h1 : intRect Q a sM c m = intRect Q a sD c m + intRect Q sD sM c m :=
    (intRect_split_x Q a sD sM c m).symm
  have h2 : intRect Q a sD c m + intRect Q a sD m d = intRect Q a sD c d :=
    intRect_split_y Q a sD c m d
  have h3 : intRect Q sD sM c m + intTrap Q sD sM m 0 α (-1) = intTrap Q sD sM c 0 α (-1) := by
    rw [intRect_eq_intTrap, intTrap_split_y]
  have h4 : intTrap Q sD sM c 0 α (-1) + intTrap Q sM sC c 0 α (-1) = intTrap Q sD sC c 0 α (-1) :=
    intTrap_split_x Q sD sM sC c 0 α (-1)
  grind

theorem intBelowAntiDiag_mul2_le (H M B : Poly2) (α a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hHM : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ α - s → eval2 H s t ≤ eval2 M s t)
    (hM0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ α - s → 0 ≤ eval2 M s t)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intBelowAntiDiag (mul2 H B) α a b c d ≤ intBelowAntiDiag M α a b c d := by
  unfold intBelowAntiDiag
  let sLo := clamp a b (α - d)
  let sHi := clamp a b (α - c)
  change intRect (mul2 H B) a sLo c d + intTrap (mul2 H B) sLo sHi c 0 α (-1) ≤
         intRect M a sLo c d + intTrap M sLo sHi c 0 α (-1)
  have haLo : a ≤ sLo := clamp_ge a b (α - d) hab
  have hLoHi : sLo ≤ sHi := clamp_mono a b (α - d) (α - c) (by grind)
  have hHib : sHi ≤ b := clamp_le a b (α - c)
  have h1 : intRect (mul2 H B) a sLo c d ≤ intRect M a sLo c d := by
    by_cases htriv : sLo = a
    · rw [htriv, intRect_self_x, intRect_self_x]; grind
    · have hLo_le : sLo ≤ α - d := clamp_le_arg_of_ne_lo a b (α - d) hab htriv
      exact intRect_mul2_le_majorant H M B a sLo c d haLo hcd
        (fun s t h1 h2 h3 h4 => hHM s t h1 (by grind) h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => hM0 s t h1 (by grind) h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => hB s t h1 (by grind) h3 h4)
  have h2 : intTrap (mul2 H B) sLo sHi c 0 α (-1) ≤ intTrap M sLo sHi c 0 α (-1) := by
    by_cases htriv : sLo = sHi
    · rw [htriv, intTrap_self_x, intTrap_self_x]; grind
    · have hLo_ge : α - d ≤ sLo := clamp_ge_arg_of_ne a b (α - d) (α - c) (by grind) htriv
      have hHi_le : sHi ≤ α - c := clamp_le_arg_of_ne a b (α - d) (α - c) (by grind) htriv
      exact intTrap_mul2_le_majorant H M B sLo sHi c 0 α (-1) hLoHi
        (fun s hs1 hs2 => by grind)
        (fun s t hs1 hs2 ht1 ht2 => hHM s t (by grind) (by grind) (by grind) (by grind) (by grind))
        (fun s t hs1 hs2 ht1 ht2 => hM0 s t (by grind) (by grind) (by grind) (by grind) (by grind))
        (fun s t hs1 hs2 ht1 ht2 => hB s t (by grind) (by grind) (by grind) (by grind))
  grind

theorem intAboveAntiDiag_mul2_nonpos (H B : Poly2) (α a b c d : Rat)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → α - s ≤ t → eval2 H s t ≤ 0)
    (hB0 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t) :
    intAboveAntiDiag (mul2 H B) α a b c d ≤ 0 := by
  unfold intAboveAntiDiag
  let sLo := clamp a b (α - d)
  let sHi := clamp a b (α - c)
  change intTrap (mul2 H B) sLo sHi α (-1) d 0 + intRect (mul2 H B) sHi b c d ≤ 0
  have haLo : a ≤ sLo := clamp_ge a b (α - d) hab
  have hLoHi : sLo ≤ sHi := clamp_mono a b (α - d) (α - c) (by grind)
  have hHib : sHi ≤ b := clamp_le a b (α - c)
  have h1 : intTrap (mul2 H B) sLo sHi α (-1) d 0 ≤ 0 := by
    by_cases htriv : sLo = sHi
    · rw [htriv, intTrap_self_x]; grind
    · have hLo_ge : α - d ≤ sLo := clamp_ge_arg_of_ne a b (α - d) (α - c) (by grind) htriv
      have hHi_le : sHi ≤ α - c := clamp_le_arg_of_ne a b (α - d) (α - c) (by grind) htriv
      exact intTrap_mul2_nonpos H B sLo sHi α (-1) d 0 hLoHi
        (fun s hs1 hs2 => by grind)
        (fun s t hs1 hs2 ht1 ht2 => hH s t (by grind) (by grind) (by grind) (by grind) (by grind))
        (fun s t hs1 hs2 ht1 ht2 => hB0 s t (by grind) (by grind) (by grind) (by grind))
  have h2 : intRect (mul2 H B) sHi b c d ≤ 0 := by
    by_cases htriv : sHi = b
    · rw [htriv, intRect_self_x]; grind
    · have hHi_ge : α - c ≤ sHi := clamp_ge_arg_of_ne_hi a b (α - c) hab htriv
      exact intRect_mul2_nonpos H B sHi b c d hHib hcd
        (fun s t h1 h2 h3 h4 => hH s t (by grind) h2 h3 h4 (by grind))
        (fun s t h1 h2 h3 h4 => hB0 s t (by grind) h2 h3 h4)
  grind

/-- Nonnegativity of the anti-diagonal band integral
`intBelowAntiDiag Q α2 - intBelowAntiDiag Q α1` whenever `Q ≥ 0` on `α1 - s ≤ t ≤ α2 - s`. -/
theorem intAntiDiagBand_nonneg (Q : Poly2) (α1 α2 a b c d : Rat)
    (hα : α1 ≤ α2) (hab : a ≤ b) (hcd : c ≤ d)
    (hQ : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d →
      α1 - s ≤ t → t ≤ α2 - s → 0 ≤ eval2 Q s t) :
    0 ≤ intBelowAntiDiag Q α2 a b c d - intBelowAntiDiag Q α1 a b c d := by
  let p1 := clamp a b (α1 - d)
  let p2 := clamp a b (α1 - c)
  let q1 := clamp a b (α2 - d)
  let q2 := clamp a b (α2 - c)
  have hap1 : a ≤ p1 := clamp_ge a b (α1 - d) hab
  have hp1p2 : p1 ≤ p2 := clamp_mono a b (α1 - d) (α1 - c) (by grind)
  have hq1q2 : q1 ≤ q2 := clamp_mono a b (α2 - d) (α2 - c) (by grind)
  have hp1q1 : p1 ≤ q1 := clamp_mono a b (α1 - d) (α2 - d) (by grind)
  have hp2q2 : p2 ≤ q2 := clamp_mono a b (α1 - c) (α2 - c) (by grind)
  have hq2b : q2 ≤ b := clamp_le a b (α2 - c)
  unfold intBelowAntiDiag
  change 0 ≤ (intRect Q a q1 c d + intTrap Q q1 q2 c 0 α2 (-1)) -
             (intRect Q a p1 c d + intTrap Q p1 p2 c 0 α1 (-1))
  by_cases hmid : p2 ≤ q1
  · have hr : intRect Q a q1 c d =
        intRect Q a p1 c d + intRect Q p1 p2 c d + intRect Q p2 q1 c d := by
      rw [← intRect_split_x Q a p1 q1 c d, ← intRect_split_x Q p1 p2 q1 c d]; grind
    have hsp1 : intRect Q p1 p2 c d - intTrap Q p1 p2 c 0 α1 (-1) =
        intTrap Q p1 p2 α1 (-1) d 0 := by
      rw [intRect_eq_intTrap, ← intTrap_split_y Q p1 p2 c 0 α1 (-1) d 0]; grind
    have hd1 : 0 ≤ intTrap Q p1 p2 α1 (-1) d 0 := by
      by_cases ht : p1 = p2
      · rw [ht, intTrap_self_x]; exact Rat.le_refl
      · have h1 : α1 - d ≤ p1 := clamp_ge_arg_of_ne a b (α1 - d) (α1 - c) (by grind) ht
        have h2 : p2 ≤ α1 - c := clamp_le_arg_of_ne a b (α1 - d) (α1 - c) (by grind) ht
        have h3 : p2 ≤ α2 - d := by
          have hp2_ne_a : p2 ≠ a := fun he => ht (Rat.le_antisymm hp1p2 (he ▸ hap1))
          have hq1_ne_a : q1 ≠ a := fun he => hp2_ne_a (Rat.le_antisymm (he ▸ hmid) (Rat.le_trans hap1 hp1p2))
          exact Rat.le_trans hmid (clamp_le_arg_of_ne_lo a b (α2 - d) hab hq1_ne_a)
        exact intTrap_nonneg_of_pointwise Q p1 p2 α1 (-1) d 0 hp1p2
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    have hd2 : 0 ≤ intRect Q p2 q1 c d := by
      by_cases ht : p2 = q1
      · rw [ht, intRect_self_x]; exact Rat.le_refl
      · have hlt : p2 < q1 := by grind
        have hp2_ne_b : p2 ≠ b := fun he => by
          have : q1 ≤ b := Rat.le_trans hq1q2 hq2b
          grind
        have hq1_ne_a : q1 ≠ a := fun he => by
          have : a ≤ p2 := Rat.le_trans hap1 hp1p2
          grind
        have h1 : α1 - c ≤ p2 := clamp_ge_arg_of_ne_hi a b (α1 - c) hab hp2_ne_b
        have h2 : q1 ≤ α2 - d := clamp_le_arg_of_ne_lo a b (α2 - d) hab hq1_ne_a
        rw [intRect_eq_intTrap]
        exact intTrap_nonneg_of_pointwise Q p2 q1 c 0 d 0 hmid (fun s _ _ => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    have hd3 : 0 ≤ intTrap Q q1 q2 c 0 α2 (-1) := by
      by_cases ht : q1 = q2
      · rw [ht, intTrap_self_x]; exact Rat.le_refl
      · have h1 : α2 - d ≤ q1 := clamp_ge_arg_of_ne a b (α2 - d) (α2 - c) (by grind) ht
        have h2 : q2 ≤ α2 - c := clamp_le_arg_of_ne a b (α2 - d) (α2 - c) (by grind) ht
        have h3 : α1 - c ≤ q1 := by
          have hq1_ne_b : q1 ≠ b := fun he => ht (Rat.le_antisymm hq1q2 (he ▸ hq2b))
          have hp2_ne_b : p2 ≠ b := fun he => hq1_ne_b (Rat.le_antisymm (Rat.le_trans hq1q2 hq2b) (he ▸ hmid))
          exact Rat.le_trans (clamp_ge_arg_of_ne_hi a b (α1 - c) hab hp2_ne_b) hmid
        exact intTrap_nonneg_of_pointwise Q q1 q2 c 0 α2 (-1) hq1q2
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    rw [hr]; grind
  · have hq1p2 : q1 ≤ p2 := by grind
    have hr : intRect Q a q1 c d = intRect Q a p1 c d + intRect Q p1 q1 c d :=
      (intRect_split_x Q a p1 q1 c d).symm
    have ht1 : intTrap Q p1 p2 c 0 α1 (-1) =
        intTrap Q p1 q1 c 0 α1 (-1) + intTrap Q q1 p2 c 0 α1 (-1) :=
      (intTrap_split_x Q p1 q1 p2 c 0 α1 (-1)).symm
    have ht2 : intTrap Q q1 q2 c 0 α2 (-1) =
        intTrap Q q1 p2 c 0 α2 (-1) + intTrap Q p2 q2 c 0 α2 (-1) :=
      (intTrap_split_x Q q1 p2 q2 c 0 α2 (-1)).symm
    have hsp1 : intRect Q p1 q1 c d - intTrap Q p1 q1 c 0 α1 (-1) =
        intTrap Q p1 q1 α1 (-1) d 0 := by
      rw [intRect_eq_intTrap, ← intTrap_split_y Q p1 q1 c 0 α1 (-1) d 0]; grind
    have hsp2 : intTrap Q q1 p2 c 0 α2 (-1) - intTrap Q q1 p2 c 0 α1 (-1) =
        intTrap Q q1 p2 α1 (-1) α2 (-1) := by
      rw [← intTrap_split_y Q q1 p2 c 0 α1 (-1) α2 (-1)]; grind
    have hd1 : 0 ≤ intTrap Q p1 q1 α1 (-1) d 0 := by
      by_cases ht : p1 = q1
      · rw [ht, intTrap_self_x]; exact Rat.le_refl
      · have h1 : α1 - d ≤ p1 := clamp_ge_arg_of_ne a b (α1 - d) (α2 - d) (by grind) ht
        have h2 : q1 ≤ α2 - d := clamp_le_arg_of_ne a b (α1 - d) (α2 - d) (by grind) ht
        have h3 : q1 ≤ α1 - c := by
          have hp2_ne_a : p2 ≠ a := fun he => ht (Rat.le_antisymm hp1q1 (Rat.le_trans hq1p2 (he ▸ hap1)))
          exact Rat.le_trans hq1p2 (clamp_le_arg_of_ne_lo a b (α1 - c) hab hp2_ne_a)
        exact intTrap_nonneg_of_pointwise Q p1 q1 α1 (-1) d 0 hp1q1
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    have hd2 : 0 ≤ intTrap Q q1 p2 α1 (-1) α2 (-1) := by
      by_cases ht : q1 = p2
      · rw [ht, intTrap_self_x]; exact Rat.le_refl
      · have hq1_ne_b : q1 ≠ b := fun he => ht (Rat.le_antisymm hq1p2 (Rat.le_trans (Rat.le_trans hp2q2 hq2b) (he ▸ Rat.le_refl)))
        have hp2_ne_a : p2 ≠ a := fun he => ht (Rat.le_antisymm hq1p2 (he ▸ Rat.le_trans hap1 hp1q1))
        have h1 : α2 - d ≤ q1 := clamp_ge_arg_of_ne_hi a b (α2 - d) hab hq1_ne_b
        have h2 : p2 ≤ α1 - c := clamp_le_arg_of_ne_lo a b (α1 - c) hab hp2_ne_a
        exact intTrap_nonneg_of_pointwise Q q1 p2 α1 (-1) α2 (-1) hq1p2
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    have hd3 : 0 ≤ intTrap Q p2 q2 c 0 α2 (-1) := by
      by_cases ht : p2 = q2
      · rw [ht, intTrap_self_x]; exact Rat.le_refl
      · have h1 : α1 - c ≤ p2 := clamp_ge_arg_of_ne a b (α1 - c) (α2 - c) (by grind) ht
        have h2 : q2 ≤ α2 - c := clamp_le_arg_of_ne a b (α1 - c) (α2 - c) (by grind) ht
        have h3 : α2 - d ≤ p2 := by
          have hq1_ne_b : q1 ≠ b := fun he => ht (Rat.le_antisymm hp2q2 (Rat.le_trans hq2b (he ▸ hq1p2)))
          exact Rat.le_trans (clamp_ge_arg_of_ne_hi a b (α2 - d) hab hq1_ne_b) hq1p2
        exact intTrap_nonneg_of_pointwise Q p2 q2 c 0 α2 (-1) hp2q2
          (fun s hs1 hs2 => by grind)
          (fun s t hs1 hs2 ht1 ht2 => hQ s t (by grind) (by grind) (by grind) (by grind) (by grind) (by grind))
    rw [hr, ht1, ht2]; grind

/-- Master two-line anti-diagonal majorant bound on any rectangle `[a, b] × [c, d]`:
- `H ≤ M1` (`0 ≤ M1`) on `t ≤ α1 - s`,
- `H ≤ M2` (`0 ≤ M2`) on `α1 - s ≤ t ≤ α2 - s`,
- `H ≤ 0` on `α2 - s ≤ t`,
- `0 ≤ B ≤ 1` on `[a, b] × [c, d]`. -/
theorem intRect_mul2_le_antiDiag_band (H M1 M2 B : Poly2) (α1 α2 a b c d : Rat)
    (hα : α1 ≤ α2) (hab : a ≤ b) (hcd : c ≤ d)
    (hHM1 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ α1 - s → eval2 H s t ≤ eval2 M1 s t)
    (hM1 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → t ≤ α1 - s → 0 ≤ eval2 M1 s t)
    (hHM2 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → α1 - s ≤ t → t ≤ α2 - s →
      eval2 H s t ≤ eval2 M2 s t)
    (hM2 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → α1 - s ≤ t → t ≤ α2 - s →
      0 ≤ eval2 M2 s t)
    (hH3 : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → α2 - s ≤ t → eval2 H s t ≤ 0)
    (hB : ∀ s t : Rat, a ≤ s → s ≤ b → c ≤ t → t ≤ d → 0 ≤ eval2 B s t ∧ eval2 B s t ≤ 1) :
    intRect (mul2 H B) a b c d ≤
      intBelowAntiDiag M1 α1 a b c d +
      (intBelowAntiDiag M2 α2 a b c d - intBelowAntiDiag M2 α1 a b c d) := by
  have h1 := intBelowAntiDiag_mul2_le H M1 B α1 a b c d hab hcd hHM1 hM1 hB
  have h3 := intAboveAntiDiag_mul2_nonpos H B α2 a b c d hab hcd hH3
    (fun s t h1 h2 h3 h4 => (hB s t h1 h2 h3 h4).1)
  have h2 : intBelowAntiDiag (mul2 H B) α2 a b c d - intBelowAntiDiag (mul2 H B) α1 a b c d ≤
      intBelowAntiDiag M2 α2 a b c d - intBelowAntiDiag M2 α1 a b c d := by
    have hnn := intAntiDiagBand_nonneg (sub2 M2 (mul2 H B)) α1 α2 a b c d hα hab hcd
      (fun s t hs1 hs2 ht1 ht2 ha1 ha2 => by
        rw [eval2_sub2, eval2_mul2]
        have hm := hHM2 s t hs1 hs2 ht1 ht2 ha1 ha2
        have hm0 := hM2 s t hs1 hs2 ht1 ht2 ha1 ha2
        rcases hB s t hs1 hs2 ht1 ht2 with ⟨hb0, hb1⟩
        by_cases hH : eval2 H s t ≤ 0
        · have hneg : 0 ≤ (-eval2 H s t) * eval2 B s t := Rat.mul_nonneg (by grind) hb0
          grind
        · have hmul : 0 ≤ eval2 H s t * (1 - eval2 B s t) :=
            Rat.mul_nonneg (by grind) (by grind)
          grind)
    rw [intBelowAntiDiag_sub2, intBelowAntiDiag_sub2] at hnn
    grind
  have htot := intBelowAntiDiag_plus_above (mul2 H B) α2 a b c d
  grind

end Poly2

/-! ### Pure-`Int` Polynomial Reflection for Instant Kernel `decide` -/

/-- Exact integer polynomial `List Int` (no `Rat.normalize` / `Nat.gcd` in kernel reduction). -/
abbrev IPoly := List Int

namespace IPoly

/-- Embed `IPoly` into `Poly = List Rat`. -/
def toPoly (p : IPoly) : Poly := p.map (fun c : Int => (c : Rat))

theorem intCast_natCast (n : Nat) : (((n : Int) : Rat)) = (n : Rat) :=
  Poly.intCast_ofNat_eq_natCast n

theorem rat_intCast_nonneg {z : Int} (hz : 0 ≤ z) : (0 : Rat) ≤ (z : Rat) := by
  cases z with
  | ofNat n =>
    rw [Poly.intCast_ofNat_eq_natCast]
    exact Poly.rat_natCast_nonneg n
  | negSucc _ => omega

theorem rat_intCast_pos {z : Int} (hz : 0 < z) : (0 : Rat) < (z : Rat) := by
  cases z with
  | ofNat n =>
    rw [Poly.intCast_ofNat_eq_natCast]
    cases n with
    | zero => contradiction
    | succ m => exact Poly.rat_natCast_pos (Nat.succ_pos m)
  | negSucc _ => omega

/-- Scaled embedding `(1 / D) * p(x)` into `Poly`. -/
def toScaledPoly (p : IPoly) (D : Nat) : Poly :=
  Poly.scale (1 / (D : Rat)) (toPoly p)

def add : IPoly → IPoly → IPoly
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: add as bs

def scale (c : Int) : IPoly → IPoly
  | [] => []
  | a :: as => (c * a) :: scale c as

def neg (p : IPoly) : IPoly := scale (-1) p

def sub (p q : IPoly) : IPoly := add p (neg q)

def mul : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: as, q => add (scale a q) (0 :: mul as q)

def deriv : IPoly → IPoly
  | [] => []
  | _ :: cs => add cs (0 :: deriv cs)

def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * ipow x n

def allZero : IPoly → Bool
  | [] => true
  | c :: cs => decide (c = 0) && allZero cs

theorem ipow_cast (x : Int) (n : Nat) : ((ipow x n : Int) : Rat) = Poly.rpow (x : Rat) n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [ipow, Poly.rpow_succ]; rw [← ih]; grind

theorem eval_toPoly_nil (x : Rat) : Poly.eval (toPoly []) x = 0 := rfl

theorem eval_toPoly_cons (c : Int) (cs : IPoly) (x : Rat) :
    Poly.eval (toPoly (c :: cs)) x = (c : Rat) + x * Poly.eval (toPoly cs) x := rfl

theorem eval_add (p q : IPoly) (x : Rat) :
    Poly.eval (toPoly (add p q)) x = Poly.eval (toPoly p) x + Poly.eval (toPoly q) x := by
  induction p generalizing q with
  | nil => simp [add, toPoly]; grind
  | cons a as ih =>
    cases q with
    | nil => simp [add, toPoly]; grind
    | cons b bs =>
      simp only [add, eval_toPoly_cons, ih bs]
      have hc : ((a + b : Int) : Rat) = (a : Rat) + (b : Rat) := by grind
      rw [hc]; grind

theorem eval_scale (c : Int) (p : IPoly) (x : Rat) :
    Poly.eval (toPoly (scale c p)) x = (c : Rat) * Poly.eval (toPoly p) x := by
  induction p with
  | nil => simp [scale, toPoly]
  | cons a as ih =>
    simp only [scale, eval_toPoly_cons, ih]
    have hc : ((c * a : Int) : Rat) = (c : Rat) * (a : Rat) := by grind
    rw [hc]; grind

theorem eval_neg (p : IPoly) (x : Rat) :
    Poly.eval (toPoly (neg p)) x = -Poly.eval (toPoly p) x := by
  unfold neg; rw [eval_scale]; grind

theorem eval_sub (p q : IPoly) (x : Rat) :
    Poly.eval (toPoly (sub p q)) x = Poly.eval (toPoly p) x - Poly.eval (toPoly q) x := by
  unfold sub; rw [eval_add, eval_neg]; grind

theorem eval_mul (p q : IPoly) (x : Rat) :
    Poly.eval (toPoly (mul p q)) x = Poly.eval (toPoly p) x * Poly.eval (toPoly q) x := by
  induction p with
  | nil => simp [mul, toPoly]
  | cons a as ih =>
    simp only [mul, eval_add, eval_scale, eval_toPoly_cons, ih]
    grind

theorem toPoly_deriv (p : IPoly) : toPoly (deriv p) = Poly.deriv (toPoly p) := by
  have hadd : ∀ a b : IPoly, toPoly (add a b) = Poly.add (toPoly a) (toPoly b) := by
    intro a
    induction a with
    | nil => intro b; rfl
    | cons x xs iha =>
      intro b
      cases b with
      | nil => rfl
      | cons y ys =>
        simp only [add, toPoly, List.map_cons, Poly.add]
        congr 1
        · grind
        · exact iha ys
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    change toPoly (add cs (0 :: deriv cs)) = Poly.add (toPoly cs) (0 :: Poly.deriv (toPoly cs))
    rw [hadd]
    congr 1
    exact congrArg (0 :: ·) ih

theorem eval_deriv (p : IPoly) (x : Rat) :
    Poly.eval (toPoly (deriv p)) x = Poly.eval (Poly.deriv (toPoly p)) x := by
  rw [toPoly_deriv]

theorem eval_eq_zero_of_allZero (p : IPoly) (h : allZero p = true) (x : Rat) :
    Poly.eval (toPoly p) x = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval_toPoly_cons, h.1, ih h.2]
    grind

theorem eval_eq_of_sub_allZero (p q : IPoly) (h : allZero (sub p q) = true) (x : Rat) :
    Poly.eval (toPoly p) x = Poly.eval (toPoly q) x := by
  have hz := eval_eq_zero_of_allZero (sub p q) h x
  rw [eval_sub] at hz; grind

/-- Exact integer polynomial `q(u) = D^d * p((a0 + a1 * u) / D)` where `d = p.length`.
Avoids ALL rational division and `Nat.gcd`! -/
def shiftScale (p : IPoly) (d : Nat) (a0 a1 : Int) (D : Nat) : IPoly :=
  let rec go : IPoly → Nat → IPoly → IPoly → IPoly
    | [], _, _, acc => acc
    | c :: rest, rem, pw, acc =>
      let factor := c * ipow (D : Int) rem
      let acc' := add acc (scale factor pw)
      let pw' := mul pw [a0, a1]
      go rest (rem - 1) pw' acc'
  go p d [1] []

theorem eval_shiftScale (p : IPoly) (d : Nat) (hlen : p.length ≤ d)
    (a0 a1 : Int) (D : Nat) (hD : 0 < D) (u : Rat) :
    Poly.eval (toPoly (shiftScale p d a0 a1 D)) u =
      Poly.rpow (D : Rat) d *
        Poly.eval (toPoly p) (((a0 : Rat) + (a1 : Rat) * u) / (D : Rat)) := by
  have hDpos : (0 : Rat) < (D : Rat) := Poly.rat_natCast_pos hD
  have hD0 : (D : Rat) ≠ 0 := by grind
  let x : Rat := ((a0 : Rat) + (a1 : Rat) * u) / (D : Rat)
  let lin : Rat := (a0 : Rat) + (a1 : Rat) * u
  have hlin_eq : lin = (D : Rat) * x := by grind
  -- General invariant for `go`
  have hgo : ∀ (qs : IPoly) (rem k : Nat) (pw acc : IPoly),
      qs.length ≤ rem →
      Poly.eval (toPoly pw) u = Poly.rpow lin k →
      Poly.eval (toPoly (shiftScale.go a0 a1 D qs rem pw acc)) u =
        Poly.eval (toPoly acc) u +
          Poly.rpow (D : Rat) rem * Poly.rpow lin k * Poly.eval (toPoly qs) x := by
    intro qs
    induction qs with
    | nil =>
      intro rem k pw acc _ _
      simp only [shiftScale.go, eval_toPoly_nil]; grind
    | cons c rest ih =>
      intro rem k pw acc hlen' hpw
      simp only [shiftScale.go]
      have hrem_pos : 1 ≤ rem := by simp at hlen'; omega
      have hpw' : Poly.eval (toPoly (mul pw [a0, a1])) u = Poly.rpow lin (k + 1) := by
        rw [eval_mul, hpw, Poly.rpow_succ]
        have hlin_eval : Poly.eval (toPoly [a0, a1]) u = lin := by
          simp only [eval_toPoly_cons, eval_toPoly_nil, lin]; grind
        rw [hlin_eval]; grind
      rw [ih (rem - 1) (k + 1) (mul pw [a0, a1]) _ (by simp at hlen'; omega) hpw']
      rw [eval_add, eval_scale, hpw, eval_toPoly_cons]
      have hfac : ((c * ipow (D : Int) rem : Int) : Rat) = (c : Rat) * Poly.rpow (D : Rat) rem := by
        have hmul_c : ((c * ipow (D : Int) rem : Int) : Rat) = (c : Rat) * ((ipow (D : Int) rem : Int) : Rat) := by grind
        rw [hmul_c, ipow_cast, intCast_natCast]
      rw [hfac]
      have hrem_eq : rem = (rem - 1) + 1 := by omega
      have hpow_step : Poly.rpow (D : Rat) rem = (D : Rat) * Poly.rpow (D : Rat) (rem - 1) := by
        conv => lhs; rw [hrem_eq]
        rw [Poly.rpow_succ]
      have hlin_step : Poly.rpow lin (k + 1) = (D : Rat) * x * Poly.rpow lin k := by
        rw [Poly.rpow_succ, hlin_eq]
      rw [hpow_step, hlin_step]
      grind
  unfold shiftScale
  have h1 := hgo p d 0 [1] [] hlen (by simp [toPoly, Poly.eval, Poly.rpow]; grind)
  rw [h1]
  simp only [eval_toPoly_nil, Poly.rpow_zero]
  grind

/-- Exact integer numerator of the `j`-th degree-`d` Bernstein coefficient:
`iBernsteinNum q d j = ∑_{k=0}^j q_k * C(d - k, j - k) = C(d, j) * bernsteinCoeff (toPoly q) d j`. -/
def iBernsteinNum (q : IPoly) (d j : Nat) : Int :=
  (List.range (j + 1)).foldl
    (fun acc k => acc + q.getD k 0 * (Poly.choose (d - k) (j - k) : Int)) 0

theorem list_foldl_add_eq_fsum (m : Nat) (f : Nat → Int) :
    ((List.range m).foldl (fun acc k => acc + f k) 0 : Int) =
      (List.range m).foldl (fun acc k => acc + f k) 0 := rfl

theorem foldl_add_to_fsum (m : Nat) (f : Nat → Int) :
    (((List.range m).foldl (fun acc k => acc + f k) 0 : Int) : Rat) =
      fsum m (fun k => (f k.val : Rat)) := by
  have hgen : ∀ (m : Nat) (init : Int),
      (((List.range m).foldl (fun acc k => acc + f k) init : Int) : Rat) =
        (init : Rat) + fsum m (fun k => (f k.val : Rat)) := by
    intro m
    induction m with
    | zero => intro init; simp [fsum]; grind
    | succ n ih =>
      intro init
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hcast : (((List.range n).foldl (fun acc k => acc + f k) init + f n : Int) : Rat) =
          (((List.range n).foldl (fun acc k => acc + f k) init : Int) : Rat) + (f n : Rat) := by grind
      rw [hcast, ih init]
      have hfsum : fsum (n + 1) (fun k : Fin (n + 1) => (f k.val : Rat)) =
          fsum n (fun k : Fin n => (f k.val : Rat)) + (f n : Rat) := rfl
      rw [hfsum]; grind
  rw [hgen m 0]; grind

theorem iBernsteinNum_eq (q : IPoly) (d j : Nat) (hjd : j ≤ d) :
    ((iBernsteinNum q d j : Int) : Rat) =
      (Poly.choose d j : Rat) * Poly.bernsteinCoeff (toPoly q) d j := by
  unfold iBernsteinNum Poly.bernsteinCoeff
  rw [foldl_add_to_fsum, ← fsum_mul_left]
  -- Split `fsum (d + 1)` at `j + 1`
  have hsplit : ∀ (a b : Nat) (g : Nat → Rat),
      fsum (a + b) (fun k => if k.val < a then g k.val else 0) =
        fsum a (fun k => g k.val) := by
    intro a b g
    induction b with
    | zero =>
      simp only [Nat.add_zero]
      apply fsum_congr; intro k; simp [k.isLt]
    | succ b ihb =>
      have h1 : fsum (a + (b + 1)) (fun k => if k.val < a then g k.val else 0) =
          fsum (a + b) (fun k => if k.val < a then g k.val else 0) +
            (if a + b < a then g (a + b) else 0) := rfl
      rw [h1, ihb]
      have hnot : ¬ a + b < a := by omega
      simp [hnot]; grind
  have hdk : d + 1 = (j + 1) + (d - j) := by omega
  let g : Nat → Rat := fun k =>
    (Poly.choose d j : Rat) *
      ((toPoly q).getD k 0 * ((Poly.choose j k : Rat) / (Poly.choose d k : Rat)))
  have hR : fsum (d + 1) (fun k =>
      (Poly.choose d j : Rat) *
        (if k.val ≤ j then (toPoly q).getD k.val 0 * ((Poly.choose j k.val : Rat) / (Poly.choose d k.val : Rat)) else 0)) =
      fsum ((j + 1) + (d - j)) (fun k => if k.val < j + 1 then g k.val else 0) := by
    apply fsum_eq_of_eq hdk
    intro i hi
    by_cases hij : i ≤ j
    · have hlt : i < j + 1 := by omega
      simp only [hij, hlt, ↓reduceIte, g]
    · have hnot : ¬ i < j + 1 := by omega
      simp [hij, hnot]
  rw [hR, hsplit (j + 1) (d - j) g]
  apply fsum_congr; intro k
  have hkj : k.val ≤ j := by omega
  have hkd : k.val ≤ d := by omega
  have hget : (toPoly q).getD k.val 0 = (q.getD k.val 0 : Rat) := by
    unfold toPoly List.getD
    rw [List.getElem?_map]
    cases h : q[k.val]? with
    | none => rfl
    | some v => rfl
  simp only [g, hget]
  have hcd_pos : (0 : Rat) < (Poly.choose d k.val : Rat) := Poly.rat_natCast_pos (Poly.choose_pos hkd)
  have hcd_nz : (Poly.choose d k.val : Rat) ≠ 0 := by grind
  have hcomb : (Poly.choose d k.val : Rat) * (Poly.choose (d - k.val) (j - k.val) : Rat) =
      (Poly.choose d j : Rat) * (Poly.choose j k.val : Rat) := by
    exact_mod_cast Poly.choose_mul_choose hkj hjd
  have hcast_mul : ((q.getD k.val 0 * (Poly.choose (d - k.val) (j - k.val) : Int) : Int) : Rat) =
      (q.getD k.val 0 : Rat) * (Poly.choose (d - k.val) (j - k.val) : Rat) := by
    have h1 : ((q.getD k.val 0 * (Poly.choose (d - k.val) (j - k.val) : Int) : Int) : Rat) =
        (q.getD k.val 0 : Rat) * (((Poly.choose (d - k.val) (j - k.val) : Int) : Rat)) := by grind
    rw [h1, intCast_natCast]
  rw [hcast_mul]
  grind

/-- Pure-`Int` subinterval Bernstein nonnegativity check (`≥ 0` on `[0, 1]`).
Zero `Rat`, zero division, zero `Nat.gcd` — instant kernel `decide`! -/
def iSubBernsteinCheck (p : IPoly) (K : Nat) : Bool :=
  let d := p.length
  (List.range K).all fun idx =>
    let q := shiftScale p d (idx : Int) 1 K
    (List.range (d + 1)).all fun j => decide (0 ≤ iBernsteinNum q d j)

/-- Pure-`Int` subinterval strict Bernstein positivity check (`> 0` on `[0, 1]`). -/
def iSubBernsteinCheckStrict (p : IPoly) (K : Nat) : Bool :=
  let d := p.length
  (List.range K).all fun idx =>
    let q := shiftScale p d (idx : Int) 1 K
    (List.range (d + 1)).all fun j => decide (0 < iBernsteinNum q d j)

theorem shiftScale_length_le (p : IPoly) (d : Nat) (hlen : p.length ≤ d) (a0 a1 : Int) (D : Nat) :
    (shiftScale p d a0 a1 D).length ≤ d + 1 := by
  have hadd_len : ∀ a b : IPoly, (add a b).length ≤ max a.length b.length := by
    intro a; induction a with
    | nil => intro b; simp [add]
    | cons x xs ih =>
      intro b; cases b with
      | nil => simp [add]
      | cons y ys => simp only [add, List.length_cons]; have := ih ys; omega
  have hscale_len : ∀ (c : Int) (a : IPoly), (scale c a).length = a.length := by
    intro c a; induction a with | nil => rfl | cons _ _ ih => simp [scale, ih]
  have hmul_lin_len : ∀ (a : IPoly), (mul a [a0, a1]).length ≤ a.length + 1 := by
    intro a; induction a with
    | nil => simp [mul]
    | cons x xs ih =>
      simp only [mul]
      have h1 := hadd_len (scale x [a0, a1]) (0 :: mul xs [a0, a1])
      rw [hscale_len] at h1
      simp only [List.length_cons, List.length_nil] at h1 ⊢
      omega
  have hgo_len : ∀ (qs : IPoly) (rem : Nat) (pw acc : IPoly),
      qs.length + pw.length ≤ d + 1 → acc.length ≤ d + 1 →
      (shiftScale.go a0 a1 D qs rem pw acc).length ≤ d + 1 := by
    intro qs; induction qs with
    | nil => intro _ _ acc _ hacc; exact hacc
    | cons c rest ih =>
      intro rem pw acc hqp hacc
      simp only [shiftScale.go]
      apply ih
      · have hm := hmul_lin_len pw
        simp only [List.length_cons] at hqp
        omega
      · have h1 := hadd_len acc (scale (c * ipow (D : Int) rem) pw)
        rw [hscale_len] at h1
        simp only [List.length_cons] at hqp
        omega
  unfold shiftScale
  exact hgo_len p d [1] [] (by simp; omega) (by simp)

/-- Soundness of pure-`Int` `iSubBernsteinCheck`. -/
theorem iSubBernsteinCheck_sound (p : IPoly) (K : Nat) (hK : 0 < K)
    (hcheck : iSubBernsteinCheck p K = true) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → 0 ≤ Poly.eval (toPoly p) u := by
  have hKpos : (0 : Rat) < (K : Rat) := Poly.rat_natCast_pos hK
  have hK0 : (K : Rat) ≠ 0 := by grind
  have hpow_pos : 0 < Poly.rpow (K : Rat) p.length := by
    have hrec : ∀ m : Nat, 0 < Poly.rpow (K : Rat) m := fun m => by
      induction m with | zero => simp [Poly.rpow]; grind | succ t iht => rw [Poly.rpow_succ]; exact Rat.mul_pos hKpos iht
    exact hrec p.length
  have hsub_ge : ∀ (idx : Nat), idx < K → ∀ z : Rat, 0 ≤ z → z ≤ 1 →
      0 ≤ Poly.eval (toPoly p) (((idx : Rat) + z) / (K : Rat)) := by
    intro idx hidx z hz0 hz1
    have hrow := Poly.list_range_all_true hcheck hidx
    let q := shiftScale p p.length (idx : Int) 1 K
    have hqlen : (toPoly q).length ≤ p.length + 1 := by
      unfold toPoly; rw [List.length_map]; exact shiftScale_length_le p p.length (Nat.le_refl _) _ _ _
    have hcoeffs : ∀ j : Fin (p.length + 1), 0 ≤ Poly.bernsteinCoeff (toPoly q) p.length j.val := by
      intro j
      have hj : 0 ≤ iBernsteinNum q p.length j.val := of_decide_eq_true (Poly.list_range_all_true hrow j.isLt)
      have hjr : (0 : Rat) ≤ ((iBernsteinNum q p.length j.val : Int) : Rat) := rat_intCast_nonneg hj
      rw [iBernsteinNum_eq q p.length j.val (by omega)] at hjr
      have hcpos : (0 : Rat) < (Poly.choose p.length j.val : Rat) :=
        Poly.rat_natCast_pos (Poly.choose_pos (by omega))
      apply Classical.byContradiction; intro hneg
      have hbad := Rat.mul_pos hcpos (show 0 < -Poly.bernsteinCoeff (toPoly q) p.length j.val by grind)
      grind
    have hqnn := Poly.bernstein_ge_of_coeffs (toPoly q) p.length hqlen 0 hcoeffs z hz0 hz1
    have hev := eval_shiftScale p p.length (Nat.le_refl _) (idx : Int) 1 K hK z
    have hcast_idx : (((idx : Int) : Rat) + ((1 : Int) : Rat) * z) / (K : Rat) = ((idx : Rat) + z) / (K : Rat) := by
      rw [intCast_natCast]; grind
    rw [hcast_idx] at hev
    rw [hev] at hqnn
    apply Classical.byContradiction; intro hneg
    have hbad := Rat.mul_pos hpow_pos (show 0 < -Poly.eval (toPoly p) (((idx : Rat) + z) / (K : Rat)) by grind)
    grind
  -- Cover `[0, 1]` by `K` uniform subintervals
  have hstep : ∀ n : Nat, n ≤ K → ∀ u : Rat, 0 ≤ u → u ≤ (n : Rat) / (K : Rat) → 0 ≤ Poly.eval (toPoly p) u := by
    intro n hn
    induction n with
    | zero =>
      intro u hu0 hu1
      have hu_eq : u = 0 := by
        have h0 : ((0 : Nat) : Rat) / (K : Rat) = 0 := by grind
        grind
      rw [hu_eq]
      have h := hsub_ge 0 hK 0 (by grind) (by grind)
      have harg : (((0 : Nat) : Rat) + 0) / (K : Rat) = 0 := by grind
      rw [harg] at h; exact h
    | succ n ih =>
      intro u hu0 hu1
      by_cases hle : u ≤ (n : Rat) / (K : Rat)
      · exact ih (by omega) u hu0 hle
      · let z := (K : Rat) * u - (n : Rat)
        have hz0 : 0 ≤ z := by
          have hmul : (n : Rat) / (K : Rat) * (K : Rat) ≤ u * (K : Rat) :=
            Poly.rat_mul_le_mul_right (by grind) (by grind)
          have hcan : (n : Rat) / (K : Rat) * (K : Rat) = (n : Rat) := by grind
          grind
        have hz1 : z ≤ 1 := by
          have hmul : u * (K : Rat) ≤ ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) :=
            Poly.rat_mul_le_mul_right (by grind) hu1
          have hcan : ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) = (n : Rat) + 1 := by
            have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
            rw [hcast]; grind
          grind
        have h := hsub_ge n (by omega) z hz0 hz1
        have harg : ((n : Rat) + z) / (K : Rat) = u := by
          change ((n : Rat) + ((K : Rat) * u - (n : Rat))) / (K : Rat) = u
          grind
        rw [harg] at h; exact h
  intro u hu0 hu1
  apply hstep K (Nat.le_refl K) u hu0
  have hKK : (K : Rat) / (K : Rat) = 1 := by grind
  grind

/-- Soundness of pure-`Int` strict `iSubBernsteinCheckStrict`. -/
theorem iSubBernsteinCheckStrict_sound (p : IPoly) (K : Nat) (hK : 0 < K)
    (hcheck : iSubBernsteinCheckStrict p K = true) :
    ∀ u : Rat, 0 ≤ u → u ≤ 1 → 0 < Poly.eval (toPoly p) u := by
  have hKpos : (0 : Rat) < (K : Rat) := Poly.rat_natCast_pos hK
  have hK0 : (K : Rat) ≠ 0 := by grind
  have hpow_pos : 0 < Poly.rpow (K : Rat) p.length := by
    have hrec : ∀ m : Nat, 0 < Poly.rpow (K : Rat) m := fun m => by
      induction m with | zero => simp [Poly.rpow]; grind | succ t iht => rw [Poly.rpow_succ]; exact Rat.mul_pos hKpos iht
    exact hrec p.length
  have hsub_gt : ∀ (idx : Nat), idx < K → ∀ z : Rat, 0 ≤ z → z ≤ 1 →
      0 < Poly.eval (toPoly p) (((idx : Rat) + z) / (K : Rat)) := by
    intro idx hidx z hz0 hz1
    have hrow := Poly.list_range_all_true hcheck hidx
    let q := shiftScale p p.length (idx : Int) 1 K
    have hqlen : (toPoly q).length ≤ p.length + 1 := by
      unfold toPoly; rw [List.length_map]; exact shiftScale_length_le p p.length (Nat.le_refl _) _ _ _
    have hcoeffs : ∀ j : Fin (p.length + 1), 0 < Poly.bernsteinCoeff (toPoly q) p.length j.val := by
      intro j
      have hj : 0 < iBernsteinNum q p.length j.val := of_decide_eq_true (Poly.list_range_all_true hrow j.isLt)
      have hjr : (0 : Rat) < ((iBernsteinNum q p.length j.val : Int) : Rat) := rat_intCast_pos hj
      rw [iBernsteinNum_eq q p.length j.val (by omega)] at hjr
      have hcpos : (0 : Rat) < (Poly.choose p.length j.val : Rat) :=
        Poly.rat_natCast_pos (Poly.choose_pos (by omega))
      apply Classical.byContradiction; intro hneg
      have hbad := Rat.mul_nonneg (show 0 ≤ (Poly.choose p.length j.val : Rat) by grind)
        (show 0 ≤ -Poly.bernsteinCoeff (toPoly q) p.length j.val by grind)
      grind
    have hqgt := Poly.bernstein_gt_of_coeffs (toPoly q) p.length hqlen 0 hcoeffs z hz0 hz1
    have hev := eval_shiftScale p p.length (Nat.le_refl _) (idx : Int) 1 K hK z
    have hcast_idx : (((idx : Int) : Rat) + ((1 : Int) : Rat) * z) / (K : Rat) = ((idx : Rat) + z) / (K : Rat) := by
      rw [intCast_natCast]; grind
    rw [hcast_idx] at hev
    rw [hev] at hqgt
    apply Classical.byContradiction; intro hneg
    have hbad := Rat.mul_nonneg (show 0 ≤ Poly.rpow (K : Rat) p.length by grind)
      (show 0 ≤ -Poly.eval (toPoly p) (((idx : Rat) + z) / (K : Rat)) by grind)
    grind
  have hstep : ∀ n : Nat, n ≤ K → ∀ u : Rat, 0 ≤ u → u ≤ (n : Rat) / (K : Rat) → 0 < Poly.eval (toPoly p) u := by
    intro n hn
    induction n with
    | zero =>
      intro u hu0 hu1
      have hu_eq : u = 0 := by
        have h0 : ((0 : Nat) : Rat) / (K : Rat) = 0 := by grind
        grind
      rw [hu_eq]
      have h := hsub_gt 0 hK 0 (by grind) (by grind)
      have harg : (((0 : Nat) : Rat) + 0) / (K : Rat) = 0 := by grind
      rw [harg] at h; exact h
    | succ n ih =>
      intro u hu0 hu1
      by_cases hle : u ≤ (n : Rat) / (K : Rat)
      · exact ih (by omega) u hu0 hle
      · let z := (K : Rat) * u - (n : Rat)
        have hz0 : 0 ≤ z := by
          have hmul : (n : Rat) / (K : Rat) * (K : Rat) ≤ u * (K : Rat) :=
            Poly.rat_mul_le_mul_right (by grind) (by grind)
          have hcan : (n : Rat) / (K : Rat) * (K : Rat) = (n : Rat) := by grind
          grind
        have hz1 : z ≤ 1 := by
          have hmul : u * (K : Rat) ≤ ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) :=
            Poly.rat_mul_le_mul_right (by grind) hu1
          have hcan : ((n + 1 : Nat) : Rat) / (K : Rat) * (K : Rat) = (n : Rat) + 1 := by
            have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
            rw [hcast]; grind
          grind
        have h := hsub_gt n (by omega) z hz0 hz1
        have harg : ((n : Rat) + z) / (K : Rat) = u := by
          change ((n : Rat) + ((K : Rat) * u - (n : Rat))) / (K : Rat) = u
          grind
        rw [harg] at h; exact h
  intro u hu0 hu1
  apply hstep K (Nat.le_refl K) u hu0
  have hKK : (K : Rat) / (K : Rat) = 1 := by grind
  grind

/-- Exact integer scaled antiderivative `L * antideriv(toPoly p)` when every `k + 1` divides `L`. -/
def scaledAntideriv (p : IPoly) (L : Nat) : IPoly :=
  let rec go : IPoly → Nat → IPoly
    | [], _ => []
    | c :: cs, k => (c * (((L / (k + 1) : Nat) : Int))) :: go cs (k + 1)
  0 :: go p 0

/-- Check that `k + 1 ∣ L` for all `k < m`. -/
def dividesRange (L m : Nat) : Bool :=
  (List.range m).all fun k => decide (L % (k + 1) = 0)

theorem eval_scaledAntideriv (p : IPoly) (L : Nat) (hL : 0 < L)
    (hdiv : dividesRange L p.length = true) (x : Rat) :
    Poly.eval (toPoly (scaledAntideriv p L)) x =
      (L : Rat) * Poly.eval (Poly.antideriv (toPoly p)) x := by
  have hLpos : (0 : Rat) < (L : Rat) := Poly.rat_natCast_pos hL
  have hgo : ∀ (cs : IPoly) (k : Nat),
      (∀ j, j < cs.length → L % (k + j + 1) = 0) →
      Poly.eval (toPoly (scaledAntideriv.go L cs k)) x =
        (L : Rat) * Poly.eval (Poly.antiderivAux k (toPoly cs)) x := by
    intro cs
    induction cs with
    | nil => intro k _; simp [scaledAntideriv.go, toPoly, Poly.antiderivAux]
    | cons c rest ih =>
      intro k hmod
      simp only [scaledAntideriv.go, toPoly, List.map_cons, Poly.antiderivAux, Poly.eval_cons]
      have hkmod : L % (k + 1) = 0 := by simpa using hmod 0 (by simp)
      have hmul_eq : (k + 1) * (L / (k + 1)) = L := by
        have := Nat.div_add_mod L (k + 1); omega
      have hrat_eq : ((c * (((L / (k + 1) : Nat) : Int)) : Int) : Rat) =
          (L : Rat) * ((c : Rat) / ((k + 1 : Nat) : Rat)) := by
        have h1 : (((k + 1 : Nat) : Rat) * ((L / (k + 1) : Nat) : Rat)) = (L : Rat) := by
          exact_mod_cast hmul_eq
        have hkpos : (0 : Rat) < ((k + 1 : Nat) : Rat) := Poly.rat_natCast_pos (Nat.succ_pos k)
        have hknz : ((k + 1 : Nat) : Rat) ≠ 0 := by grind
        have h2a : ((c * (((L / (k + 1) : Nat) : Int)) : Int) : Rat) = (c : Rat) * ((((L / (k + 1) : Nat) : Int) : Rat)) := by grind
        rw [h2a, intCast_natCast]; grind
      have hih := ih (k + 1) (fun j hj => by
        have h := hmod (j + 1) (by simp; omega)
        have heq : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
        rw [heq]; exact h)
      unfold toPoly at hih
      rw [hrat_eq, hih]
      grind
  unfold scaledAntideriv Poly.antideriv
  simp only [eval_toPoly_cons, Poly.eval_cons]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0, hgo p 0 (fun j hj => by
    have h := Poly.list_range_all_true hdiv hj
    simpa using of_decide_eq_true h)]
  grind

/-- Exact integer evaluation of `p(0)` and `p(1)` and `L * ∫_0^1 p(u) du`. -/
def evalAtInt (p : IPoly) (x : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + x * evalAtInt cs x

theorem evalAtInt_eq (p : IPoly) (x : Int) :
    ((evalAtInt p x : Int) : Rat) = Poly.eval (toPoly p) (x : Rat) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalAtInt, eval_toPoly_cons]
    have hcast : ((c + x * evalAtInt cs x : Int) : Rat) =
        (c : Rat) + (x : Rat) * ((evalAtInt cs x : Int) : Rat) := by grind
    rw [hcast, ih]

/-- Exact integer numerator of `L * ∫_0^1 p(u) du` (when `dividesRange L p.length = true`). -/
def scaledInt01 (p : IPoly) (L : Nat) : Int :=
  evalAtInt (scaledAntideriv p L) 1

theorem scaledInt01_eq (p : IPoly) (L : Nat) (hL : 0 < L)
    (hdiv : dividesRange L p.length = true) :
    ((scaledInt01 p L : Int) : Rat) = (L : Rat) * Poly.int (toPoly p) 0 1 := by
  unfold scaledInt01 Poly.int
  rw [evalAtInt_eq]
  have h1 : ((1 : Int) : Rat) = 1 := rfl
  rw [h1, eval_scaledAntideriv p L hL hdiv 1]
  have h0 : Poly.eval (Poly.antideriv (toPoly p)) 0 = 0 := by
    simp [Poly.antideriv]; grind
  rw [h0]; grind

end IPoly

end Poly
end SymmetricNash
