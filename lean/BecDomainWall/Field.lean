/-
  Ordered field interface and kernel-checked multivariate polynomial & fraction
  normalizer for zero-axiom algebraic proofs in pure Lean 4.36.0 (no Mathlib).
-/

namespace BecDomainWall

/-- Minimal ordered field interface over a carrier type `R`. -/
structure FieldOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  div : R → R → R
  neg : R → R
  lt : R → R → Prop
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_zero : ∀ a : R, add a zero = a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a : R, mul a one = a
  one_mul : ∀ a : R, mul one a = a
  mul_zero : ∀ a : R, mul a zero = zero
  zero_mul : ∀ a : R, mul zero a = zero
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  sub_eq : ∀ a b : R, sub a b = add a (neg b)
  div_mul_cancel : ∀ {a b : R}, b ≠ zero → mul (div a b) b = a
  mul_div_cancel : ∀ {a b : R}, b ≠ zero → mul b (div a b) = a
  neg_mul : ∀ a b : R, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : R, mul a (neg b) = neg (mul a b)
  neg_neg : ∀ a : R, neg (neg a) = a
  lt_irrefl : ∀ a : R, ¬ lt a a
  lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c
  add_lt_add_left : ∀ {a b : R} (c : R), lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  div_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (div a b)
  lt_neg_of_pos : ∀ {a : R}, lt zero a → lt (neg a) zero
  zero_lt_one : lt zero one
  mul_eq_zero_iff : ∀ {a b : R}, mul a b = zero → a = zero ∨ b = zero

/-- Embed natural numbers into `R`. -/
def ofNat {R : Type} (F : FieldOps R) : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNat F n) F.one

theorem ofNat_pos {R : Type} (F : FieldOps R) :
    ∀ n : Nat, F.lt F.zero (ofNat F (n + 1))
  | 0 => by
    change F.lt F.zero (F.add F.zero F.one)
    rw [F.zero_add]
    exact F.zero_lt_one
  | n + 1 => by
    have ih := ofNat_pos F n
    change F.lt F.zero (F.add (ofNat F (n + 1)) F.one)
    have h1 : F.lt (ofNat F (n + 1)) (F.add (ofNat F (n + 1)) F.one) := by
      have h := F.add_lt_add_left (ofNat F (n + 1)) F.zero_lt_one
      rw [F.add_zero] at h
      exact h
    exact F.lt_trans ih h1

theorem pos_ne_zero {R : Type} (F : FieldOps R) {a : R} (ha : F.lt F.zero a) :
    a ≠ F.zero := by
  intro h0
  rw [h0] at ha
  exact F.lt_irrefl F.zero ha

theorem one_ne_zero {R : Type} (F : FieldOps R) : F.one ≠ F.zero :=
  pos_ne_zero F F.zero_lt_one

theorem ofNat_succ_ne_zero {R : Type} (F : FieldOps R) (n : Nat) :
    ofNat F (n + 1) ≠ F.zero :=
  pos_ne_zero F (ofNat_pos F n)

theorem neg_zero {R : Type} (F : FieldOps R) : F.neg F.zero = F.zero := by
  have h := F.add_neg F.zero
  rw [F.zero_add] at h
  exact h

theorem neg_add {R : Type} (F : FieldOps R) (a b : R) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    calc F.add (F.add a b) (F.add (F.neg a) (F.neg b))
        = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
            rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b),
                F.add_comm b (F.neg a), F.add_assoc (F.neg a) b (F.neg b), ← F.add_assoc]
      _ = F.add F.zero F.zero := by rw [F.add_neg, F.add_neg]
      _ = F.zero := F.add_zero F.zero
  have h2 : F.add (F.neg (F.add a b)) (F.add (F.add a b) (F.add (F.neg a) (F.neg b))) =
      F.add (F.neg (F.add a b)) F.zero := by rw [h]
  rw [← F.add_assoc, F.add_comm (F.neg (F.add a b)) (F.add a b), F.add_neg, F.zero_add, F.add_zero] at h2
  exact h2.symm

theorem eq_of_sub_eq_zero {R : Type} (F : FieldOps R) {a b : R}
    (h : F.sub a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  rw [F.sub_eq, F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, F.add_zero, F.zero_add] at h1
  exact h1

theorem sub_self {R : Type} (F : FieldOps R) (a : R) : F.sub a a = F.zero := by
  rw [F.sub_eq, F.add_neg]

theorem eq_of_mul_nonzero {R : Type} (F : FieldOps R) {a b c : R}
    (hc : c ≠ F.zero) (h : F.mul a c = F.mul b c) : a = b := by
  apply eq_of_sub_eq_zero F
  have hm : F.mul (F.sub a b) c = F.zero := by
    rw [F.sub_eq, F.right_distrib, F.neg_mul, h, F.add_neg]
  rcases F.mul_eq_zero_iff hm with h0 | hc0
  · exact h0
  · exact False.elim (hc hc0)

theorem mul_ne_zero {R : Type} (F : FieldOps R) {a b : R}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h0
  rcases F.mul_eq_zero_iff h0 with h1 | h2
  · exact ha h1
  · exact hb h2

theorem div_eq_iff_mul_eq {R : Type} (F : FieldOps R) {a b c : R}
    (hb : b ≠ F.zero) : F.div a b = c ↔ a = F.mul c b := by
  constructor
  · intro h
    rw [← h, F.div_mul_cancel hb]
  · intro h
    apply eq_of_mul_nonzero F hb
    rw [F.div_mul_cancel hb, h]

theorem div_add_div {R : Type} (F : FieldOps R) {a b c d : R}
    (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    F.add (F.div a b) (F.div c d) = F.div (F.add (F.mul a d) (F.mul c b)) (F.mul b d) := by
  have hbd := mul_ne_zero F hb hd
  apply Eq.symm
  apply (div_eq_iff_mul_eq F hbd).mpr
  rw [F.right_distrib]
  have t1 : F.mul (F.div a b) (F.mul b d) = F.mul a d := by
    rw [← F.mul_assoc, F.div_mul_cancel hb]
  have t2 : F.mul (F.div c d) (F.mul b d) = F.mul c b := by
    rw [F.mul_comm b d, ← F.mul_assoc, F.div_mul_cancel hd]
  rw [t1, t2]

theorem neg_div {R : Type} (F : FieldOps R) {a b : R} (hb : b ≠ F.zero) :
    F.neg (F.div a b) = F.div (F.neg a) b := by
  apply Eq.symm
  apply (div_eq_iff_mul_eq F hb).mpr
  rw [F.neg_mul, F.div_mul_cancel hb]

theorem div_eq_zero_iff_num {R : Type} (F : FieldOps R) {a b : R}
    (hb : b ≠ F.zero) (ha : a = F.zero) : F.div a b = F.zero := by
  apply (div_eq_iff_mul_eq F hb).mpr
  rw [ha, F.zero_mul]

theorem div_one_eq {R : Type} (F : FieldOps R) (a : R) :
    F.div a F.one = a := by
  apply (div_eq_iff_mul_eq F (one_ne_zero F)).mpr
  rw [F.mul_one]

theorem div_sub_div {R : Type} (F : FieldOps R) {a b c d : R}
    (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    F.sub (F.div a b) (F.div c d) = F.div (F.sub (F.mul a d) (F.mul c b)) (F.mul b d) := by
  rw [F.sub_eq, neg_div F hd, div_add_div F hb hd, F.neg_mul, ← F.sub_eq]

theorem div_mul_div {R : Type} (F : FieldOps R) {a b c d : R}
    (hb : b ≠ F.zero) (hd : d ≠ F.zero) :
    F.mul (F.div a b) (F.div c d) = F.div (F.mul a c) (F.mul b d) := by
  have hbd := mul_ne_zero F hb hd
  apply Eq.symm
  apply (div_eq_iff_mul_eq F hbd).mpr
  calc F.mul a c
      = F.mul (F.mul (F.div a b) b) (F.mul (F.div c d) d) := by rw [F.div_mul_cancel hb, F.div_mul_cancel hd]
    _ = F.mul (F.mul (F.div a b) (F.div c d)) (F.mul b d) := by
          rw [F.mul_assoc, ← F.mul_assoc b (F.div c d) d, F.mul_comm b (F.div c d),
              F.mul_assoc (F.div c d) b d, ← F.mul_assoc (F.div a b)]

theorem div_div_div {R : Type} (F : FieldOps R) {a b c d : R}
    (hb : b ≠ F.zero) (hc : c ≠ F.zero) (hd : d ≠ F.zero) :
    F.div (F.div a b) (F.div c d) = F.div (F.mul a d) (F.mul b c) := by
  have hcd : F.div c d ≠ F.zero := by
    intro h0
    have hm : F.mul (F.div c d) d = F.mul F.zero d := by rw [h0]
    rw [F.div_mul_cancel hd, F.zero_mul] at hm
    exact hc hm
  have hbc := mul_ne_zero F hb hc
  apply Eq.symm
  apply (div_eq_iff_mul_eq F hbc).mpr
  have hstep : F.mul (F.div (F.div a b) (F.div c d)) (F.div c d) = F.div a b := F.div_mul_cancel hcd
  have hm := congrArg (fun x => F.mul x (F.mul b d)) hstep
  have lhs_clean : F.mul (F.mul (F.div (F.div a b) (F.div c d)) (F.div c d)) (F.mul b d) =
      F.mul (F.div (F.div a b) (F.div c d)) (F.mul b c) := by
    rw [F.mul_assoc, ← F.mul_assoc (F.div c d) b d, F.mul_comm (F.div c d) b,
        F.mul_assoc b (F.div c d) d, F.div_mul_cancel hd]
  have rhs_clean : F.mul (F.div a b) (F.mul b d) = F.mul a d := by
    rw [← F.mul_assoc, F.div_mul_cancel hb]
  rw [lhs_clean, rhs_clean] at hm
  exact hm.symm

/-! ### Verified sparse multivariate polynomial & fraction normalizer over `FieldOps R` -/

def ofInt {R : Type} (F : FieldOps R) : Int → R
  | Int.ofNat n => ofNat F n
  | Int.negSucc n => F.neg (ofNat F (n + 1))

theorem ofInt_zero {R : Type} (F : FieldOps R) : ofInt F 0 = F.zero := rfl

theorem ofNat_add {R : Type} (F : FieldOps R) (m n : Nat) :
    ofNat F (m + n) = F.add (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ k ih =>
    change F.add (ofNat F (m + k)) F.one = F.add (ofNat F m) (F.add (ofNat F k) F.one)
    rw [ih, F.add_assoc]

theorem ofNat_mul {R : Type} (F : FieldOps R) (m n : Nat) :
    ofNat F (m * n) = F.mul (ofNat F m) (ofNat F n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change F.add (F.mul (ofNat F m) (ofNat F k)) (ofNat F m) =
      F.mul (ofNat F m) (F.add (ofNat F k) F.one)
    rw [F.left_distrib, F.mul_one]

theorem ofInt_neg {R : Type} (F : FieldOps R) (z : Int) :
    ofInt F (-z) = F.neg (ofInt F z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact (neg_zero F).symm
    | succ k => rfl
  | negSucc k =>
    change ofNat F (k + 1) = F.neg (F.neg (ofNat F (k + 1)))
    exact (F.neg_neg _).symm

theorem ofInt_sub_nat {R : Type} (F : FieldOps R) (a b : Nat) :
    ofInt F ((a : Int) - (b : Int)) = F.sub (ofNat F a) (ofNat F b) := by
  rw [F.sub_eq]
  by_cases h : b ≤ a
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    subst hk
    have hi : ((b + k : Nat) : Int) - (b : Int) = (k : Int) := by omega
    rw [hi]
    change ofNat F k = F.add (ofNat F (b + k)) (F.neg (ofNat F b))
    rw [ofNat_add, F.add_comm (ofNat F b) (ofNat F k), F.add_assoc, F.add_neg, F.add_zero]
  · have hlt : a < b := Nat.lt_of_not_le h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
    have hba : b = a + (k + 1) := by omega
    subst hba
    have hi : ((a : Int) - ((a + (k + 1) : Nat) : Int)) = Int.negSucc k := by omega
    rw [hi]
    change F.neg (ofNat F (k + 1)) = F.add (ofNat F a) (F.neg (ofNat F (a + (k + 1))))
    have h1 : ofNat F (a + (k + 1)) = F.add (ofNat F a) (ofNat F (k + 1)) := ofNat_add F a (k + 1)
    rw [h1, neg_add, F.add_comm (F.neg (ofNat F a)) (F.neg (ofNat F (k + 1))),
        ← F.add_assoc, F.add_comm (ofNat F a) (F.neg (ofNat F (k + 1))),
        F.add_assoc, F.add_neg, F.add_zero]

theorem ofInt_add {R : Type} (F : FieldOps R) (x y : Int) :
    ofInt F (x + y) = F.add (ofInt F x) (ofInt F y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change ofNat F (a + b) = F.add (ofNat F a) (ofNat F b)
      exact ofNat_add F a b
    | negSucc b =>
      change ofInt F ((a : Int) + (-(b + 1 : Int))) = F.add (ofNat F a) (F.neg (ofNat F (b + 1)))
      have h : (a : Int) + (-(b + 1 : Int)) = (a : Int) - ((b + 1 : Nat) : Int) := by omega
      rw [h, ofInt_sub_nat, F.sub_eq]
  | negSucc a =>
    cases y with
    | ofNat b =>
      change ofInt F ((-(a + 1 : Int)) + (b : Int)) = F.add (F.neg (ofNat F (a + 1))) (ofNat F b)
      have h : (-(a + 1 : Int)) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int) := by omega
      rw [h, ofInt_sub_nat, F.sub_eq, F.add_comm]
    | negSucc b =>
      have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h]
      change F.neg (ofNat F (a + b + 2)) = F.add (F.neg (ofNat F (a + 1))) (F.neg (ofNat F (b + 1)))
      have hn : a + b + 2 = (a + 1) + (b + 1) := by omega
      rw [hn, ofNat_add, neg_add]

theorem ofInt_mul {R : Type} (F : FieldOps R) (x y : Int) :
    ofInt F (x * y) = F.mul (ofInt F x) (ofInt F y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      change ofNat F (a * b) = F.mul (ofNat F a) (ofNat F b)
      exact ofNat_mul F a b
    | negSucc b =>
      have h : Int.ofNat a * Int.negSucc b = -((a * (b + 1) : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, ← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul]
      rw [h, ofInt_neg]
      change F.neg (ofNat F (a * (b + 1))) = F.mul (ofNat F a) (F.neg (ofNat F (b + 1)))
      rw [ofNat_mul, F.mul_neg]
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h : Int.negSucc a * Int.ofNat b = -(((a + 1) * b : Nat) : Int) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, ← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mul]
      rw [h, ofInt_neg]
      change F.neg (ofNat F ((a + 1) * b)) = F.mul (F.neg (ofNat F (a + 1))) (ofNat F b)
      rw [ofNat_mul, F.neg_mul]
    | negSucc b =>
      have h : Int.negSucc a * Int.negSucc b = (((a + 1) * (b + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_add, Int.natCast_one]
      rw [h]
      change ofNat F ((a + 1) * (b + 1)) = F.mul (F.neg (ofNat F (a + 1))) (F.neg (ofNat F (b + 1)))
      rw [ofNat_mul, F.neg_mul, F.mul_neg, F.neg_neg]

inductive RExpr where
  | const : Int → RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr

def RExpr.eval {R : Type} (F : FieldOps R) (env : Nat → R) : RExpr → R
  | .const c => ofInt F c
  | .var i => env i
  | .add a b => F.add (eval F env a) (eval F env b)
  | .sub a b => F.sub (eval F env a) (eval F env b)
  | .mul a b => F.mul (eval F env a) (eval F env b)
  | .neg a => F.neg (eval F env a)

abbrev Mon := List Nat
abbrev MPoly := List (Mon × Int)

def insMon (x : Nat) (xs : Mon) (mergeTail : Mon → Mon) : Mon → Mon
  | [] => x :: xs
  | y :: ys' => if x ≤ y then x :: mergeTail (y :: ys') else y :: insMon x xs mergeTail ys'

def mergeMon : Mon → Mon → Mon
  | [], ys => ys
  | x :: xs, ys => insMon x xs (mergeMon xs) ys

def cmpMon : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpMon xs ys
    | o => o

theorem cmpMon_eq {m1 m2 : Mon} (h : cmpMon m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 <;> simp [cmpMon] at h ⊢
  | cons a as iha =>
    cases m2 with
    | nil => simp [cmpMon] at h
    | cons b bs =>
      simp only [cmpMon] at h
      cases hca : compare a b <;> rw [hca] at h <;> simp at h
      have hab : a = b := Nat.compare_eq_eq.mp hca
      subst hab
      rw [iha h]

def evalMon {R : Type} (F : FieldOps R) (env : Nat → R) : Mon → R
  | [] => F.one
  | i :: is => F.mul (env i) (evalMon F env is)

theorem evalMon_insMon {R : Type} (F : FieldOps R) (env : Nat → R) (x : Nat) (xs : Mon)
    (mergeTail : Mon → Mon)
    (ihx : ∀ ys, evalMon F env (mergeTail ys) = F.mul (evalMon F env xs) (evalMon F env ys)) :
    ∀ ys : Mon, evalMon F env (insMon x xs mergeTail ys) = F.mul (F.mul (env x) (evalMon F env xs)) (evalMon F env ys)
  | [] => by simp [insMon, evalMon, F.mul_one]
  | y :: ys' => by
    simp only [insMon]
    split
    · simp only [evalMon]
      rw [ihx (y :: ys')]
      simp only [evalMon, F.mul_assoc]
    · simp only [evalMon]
      rw [evalMon_insMon F env x xs mergeTail ihx ys']
      calc F.mul (env y) (F.mul (F.mul (env x) (evalMon F env xs)) (evalMon F env ys'))
          = F.mul (F.mul (env y) (F.mul (env x) (evalMon F env xs))) (evalMon F env ys') := (F.mul_assoc _ _ _).symm
        _ = F.mul (F.mul (F.mul (env x) (evalMon F env xs)) (env y)) (evalMon F env ys') := by rw [F.mul_comm (env y)]
        _ = F.mul (F.mul (env x) (evalMon F env xs)) (F.mul (env y) (evalMon F env ys')) := F.mul_assoc _ _ _

theorem evalMon_merge {R : Type} (F : FieldOps R) (env : Nat → R) (xs ys : Mon) :
    evalMon F env (mergeMon xs ys) = F.mul (evalMon F env xs) (evalMon F env ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeMon, evalMon, F.one_mul]
  | cons x xs ihx =>
    exact evalMon_insMon F env x xs (mergeMon xs) ihx ys

def evalPoly {R : Type} (F : FieldOps R) (env : Nat → R) : MPoly → R
  | [] => F.zero
  | (m, c) :: ts => F.add (F.mul (ofInt F c) (evalMon F env m)) (evalPoly F env ts)

def insertTerm (m1 : Mon) (c1 : Int) : MPoly → MPoly
  | [] => if c1 == 0 then [] else [(m1, c1)]
  | (m2, c2) :: q2 =>
    match cmpMon m1 m2 with
    | .lt => if c1 == 0 then (m2, c2) :: q2 else (m1, c1) :: (m2, c2) :: q2
    | .gt => (m2, c2) :: insertTerm m1 c1 q2
    | .eq =>
      let c := c1 + c2
      if c == 0 then q2 else (m1, c) :: q2

theorem evalPoly_insertTerm {R : Type} (F : FieldOps R) (env : Nat → R) (m1 : Mon) (c1 : Int) (q : MPoly) :
    evalPoly F env (insertTerm m1 c1 q) = F.add (F.mul (ofInt F c1) (evalMon F env m1)) (evalPoly F env q) := by
  induction q with
  | nil =>
    simp only [insertTerm]
    by_cases hc : (c1 == 0)
    · simp only [hc, ↓reduceIte, evalPoly, F.add_zero]
      rw [beq_iff_eq.mp hc, ofInt_zero, F.zero_mul]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly]
  | cons t2 q2 ihq =>
    cases t2 with | mk m2 c2 =>
    simp only [insertTerm]
    cases hcmp : cmpMon m1 m2 with
    | lt =>
      by_cases hc : (c1 == 0)
      · simp only [hc, ↓reduceIte, evalPoly]
        rw [beq_iff_eq.mp hc, ofInt_zero, F.zero_mul, F.zero_add]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly]
    | gt =>
      simp only [evalPoly]
      rw [ihq]
      have hswap : ∀ x y z : R, F.add x (F.add y z) = F.add y (F.add x z) := by
        intro x y z; rw [← F.add_assoc, F.add_comm x y, F.add_assoc]
      exact (hswap _ _ _).symm
    | eq =>
      have hm : m1 = m2 := cmpMon_eq hcmp
      subst hm
      by_cases hcz : (c1 + c2 == 0)
      · simp only [hcz, ↓reduceIte, evalPoly]
        have hc : c1 + c2 = 0 := beq_iff_eq.mp hcz
        have hsum : F.add (F.mul (ofInt F c1) (evalMon F env m1)) (F.mul (ofInt F c2) (evalMon F env m1)) = F.zero := by
          rw [← F.right_distrib, ← ofInt_add, hc, ofInt_zero, F.zero_mul]
        rw [← F.add_assoc, hsum, F.zero_add]
      · simp only [hcz, Bool.false_eq_true, ↓reduceIte, evalPoly]
        rw [ofInt_add, F.right_distrib, ← F.add_assoc]

def addPoly : MPoly → MPoly → MPoly
  | [], q => q
  | (m, c) :: p, q => insertTerm m c (addPoly p q)

theorem evalPoly_addPoly {R : Type} (F : FieldOps R) (env : Nat → R) (p q : MPoly) :
    evalPoly F env (addPoly p q) = F.add (evalPoly F env p) (evalPoly F env q) := by
  induction p with
  | nil => simp [addPoly, evalPoly, F.zero_add]
  | cons t1 p1 ihp =>
    cases t1 with | mk m1 c1 =>
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertTerm, ihp, F.add_assoc]

def negPoly : MPoly → MPoly
  | [] => []
  | (m, c) :: p => (m, -c) :: negPoly p

theorem evalPoly_negPoly {R : Type} (F : FieldOps R) (env : Nat → R) (p : MPoly) :
    evalPoly F env (negPoly p) = F.neg (evalPoly F env p) := by
  induction p with
  | nil =>
    change evalPoly F env [] = F.neg (evalPoly F env [])
    simp only [evalPoly]
    exact (neg_zero F).symm
  | cons t p ih =>
    cases t with | mk m c =>
    simp only [negPoly, evalPoly]
    rw [ih, ofInt_neg, F.neg_mul, neg_add]

def scaleTerm (m0 : Mon) (c0 : Int) : MPoly → MPoly
  | [] => []
  | (m, c) :: p =>
    let k := c0 * c
    if k == 0 then scaleTerm m0 c0 p
    else addPoly [(mergeMon m0 m, k)] (scaleTerm m0 c0 p)

theorem evalPoly_scaleTerm {R : Type} (F : FieldOps R) (env : Nat → R) (m0 : Mon) (c0 : Int) (p : MPoly) :
    evalPoly F env (scaleTerm m0 c0 p) = F.mul (F.mul (ofInt F c0) (evalMon F env m0)) (evalPoly F env p) := by
  induction p with
  | nil => simp [scaleTerm, evalPoly, F.mul_zero]
  | cons t p ih =>
    cases t with | mk m c =>
    simp only [scaleTerm]
    by_cases hkz : (c0 * c == 0)
    · simp only [hkz, ↓reduceIte]
      have hk : c0 * c = 0 := beq_iff_eq.mp hkz
      rw [ih, evalPoly, F.left_distrib]
      have h0 : F.mul (F.mul (ofInt F c0) (evalMon F env m0)) (F.mul (ofInt F c) (evalMon F env m)) = F.zero := by
        calc F.mul (F.mul (ofInt F c0) (evalMon F env m0)) (F.mul (ofInt F c) (evalMon F env m))
            = F.mul (F.mul (ofInt F c0) (ofInt F c)) (F.mul (evalMon F env m0) (evalMon F env m)) := by
                rw [F.mul_assoc, ← F.mul_assoc (evalMon F env m0), F.mul_comm (evalMon F env m0) (ofInt F c),
                    F.mul_assoc (ofInt F c), ← F.mul_assoc]
          _ = F.mul (ofInt F (c0 * c)) (F.mul (evalMon F env m0) (evalMon F env m)) := by rw [ofInt_mul]
          _ = F.zero := by rw [hk, ofInt_zero, F.zero_mul]
      rw [h0, F.zero_add]
    · simp only [hkz, Bool.false_eq_true, ↓reduceIte]
      rw [evalPoly_addPoly, ih]
      simp only [evalPoly, F.add_zero, evalMon_merge, ofInt_mul, F.left_distrib]
      have hm : F.mul (F.mul (ofInt F c0) (ofInt F c)) (F.mul (evalMon F env m0) (evalMon F env m)) =
          F.mul (F.mul (ofInt F c0) (evalMon F env m0)) (F.mul (ofInt F c) (evalMon F env m)) := by
        rw [F.mul_assoc (ofInt F c0) (ofInt F c), ← F.mul_assoc (ofInt F c) (evalMon F env m0),
            F.mul_comm (ofInt F c) (evalMon F env m0), F.mul_assoc (evalMon F env m0) (ofInt F c),
            ← F.mul_assoc (ofInt F c0)]
      rw [hm]

def mulPoly : MPoly → MPoly → MPoly
  | [], _ => []
  | (m, c) :: p, q => addPoly (scaleTerm m c q) (mulPoly p q)

theorem evalPoly_mulPoly {R : Type} (F : FieldOps R) (env : Nat → R) (p q : MPoly) :
    evalPoly F env (mulPoly p q) = F.mul (evalPoly F env p) (evalPoly F env q) := by
  induction p with
  | nil => simp [mulPoly, evalPoly, F.zero_mul]
  | cons t p ih =>
    cases t with | mk m c =>
    simp only [mulPoly]
    rw [evalPoly_addPoly, evalPoly_scaleTerm, ih, evalPoly, F.right_distrib]

def RExpr.norm : RExpr → MPoly
  | .const c => if c == 0 then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (norm a) (norm b)
  | .sub a b => addPoly (norm a) (negPoly (norm b))
  | .mul a b => mulPoly (norm a) (norm b)
  | .neg a => negPoly (norm a)

theorem RExpr.eval_norm {R : Type} (F : FieldOps R) (env : Nat → R) (e : RExpr) :
    evalPoly F env (norm e) = e.eval F env := by
  induction e with
  | const c =>
    simp only [norm, eval]
    by_cases hc : (c == 0)
    · simp only [hc, ↓reduceIte, evalPoly]
      rw [beq_iff_eq.mp hc, ofInt_zero]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, evalPoly, evalMon, F.mul_one, F.add_zero]
  | var i =>
    simp only [norm, eval, evalPoly, evalMon, ofInt, ofNat, F.zero_add, F.one_mul, F.mul_one, F.add_zero]
  | add a b iha ihb =>
    simp only [norm, eval]
    rw [evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
    simp only [norm, eval, F.sub_eq]
    rw [evalPoly_addPoly, evalPoly_negPoly, iha, ihb]
  | mul a b iha ihb =>
    simp only [norm, eval]
    rw [evalPoly_mulPoly, iha, ihb]
  | neg a iha =>
    simp only [norm, eval]
    rw [evalPoly_negPoly, iha]

theorem rexpr_eq {R : Type} (F : FieldOps R) (env : Nat → R) (a b : RExpr)
    (h : a.norm = b.norm) : a.eval F env = b.eval F env := by
  rw [← RExpr.eval_norm F env a, ← RExpr.eval_norm F env b, h]

theorem mul_div_cancel_left' {R : Type} (F : FieldOps R) {a b : R} (hb : b ≠ F.zero) :
    F.mul (F.div a b) b = a := F.div_mul_cancel hb

theorem div_add_mul_right {R : Type} (F : FieldOps R) {a b c : R} (hb : b ≠ F.zero) :
    F.mul (F.add a (F.div c b)) b = F.add (F.mul a b) c := by
  rw [F.right_distrib, F.div_mul_cancel hb]

inductive FExpr where
  | const : Int → FExpr
  | var : Nat → FExpr
  | add : FExpr → FExpr → FExpr
  | sub : FExpr → FExpr → FExpr
  | mul : FExpr → FExpr → FExpr
  | div : FExpr → FExpr → FExpr
  | neg : FExpr → FExpr

def FExpr.eval {R : Type} (F : FieldOps R) (env : Nat → R) : FExpr → R
  | .const c => ofInt F c
  | .var i => env i
  | .add a b => F.add (eval F env a) (eval F env b)
  | .sub a b => F.sub (eval F env a) (eval F env b)
  | .mul a b => F.mul (eval F env a) (eval F env b)
  | .div a b => F.div (eval F env a) (eval F env b)
  | .neg a => F.neg (eval F env a)

def FExpr.denOk {R : Type} (F : FieldOps R) (env : Nat → R) : FExpr → Prop
  | .const _ => True
  | .var _ => True
  | .add a b => denOk F env a ∧ denOk F env b
  | .sub a b => denOk F env a ∧ denOk F env b
  | .mul a b => denOk F env a ∧ denOk F env b
  | .div a b => denOk F env a ∧ denOk F env b ∧ b.eval F env ≠ F.zero
  | .neg a => denOk F env a

def FExpr.toFrac : FExpr → RExpr × RExpr
  | .const c => (.const c, .const 1)
  | .var i => (.var i, .const 1)
  | .add a b =>
    let p := a.toFrac; let q := b.toFrac
    (.add (.mul p.1 q.2) (.mul q.1 p.2), .mul p.2 q.2)
  | .sub a b =>
    let p := a.toFrac; let q := b.toFrac
    (.sub (.mul p.1 q.2) (.mul q.1 p.2), .mul p.2 q.2)
  | .mul a b =>
    let p := a.toFrac; let q := b.toFrac
    (.mul p.1 q.1, .mul p.2 q.2)
  | .div a b =>
    let p := a.toFrac; let q := b.toFrac
    (.mul p.1 q.2, .mul p.2 q.1)
  | .neg a =>
    let p := a.toFrac
    (.neg p.1, p.2)

theorem FExpr.toFrac_spec {R : Type} (F : FieldOps R) (env : Nat → R) (e : FExpr)
    (hok : e.denOk F env) :
    e.eval F env = F.div (e.toFrac.1.eval F env) (e.toFrac.2.eval F env) ∧
    e.toFrac.2.eval F env ≠ F.zero := by
  induction e with
  | const c =>
    refine ⟨?_, ?_⟩
    · simp only [eval, toFrac, RExpr.eval, ofInt, ofNat, F.zero_add]
      exact (div_one_eq F _).symm
    · simp only [toFrac, RExpr.eval, ofInt, ofNat, F.zero_add]
      exact one_ne_zero F
  | var i =>
    refine ⟨?_, ?_⟩
    · simp only [eval, toFrac, RExpr.eval, ofInt, ofNat, F.zero_add]
      exact (div_one_eq F _).symm
    · simp only [toFrac, RExpr.eval, ofInt, ofNat, F.zero_add]
      exact one_ne_zero F
  | neg a iha =>
    obtain ⟨ha_eq, ha_nz⟩ := iha hok
    refine ⟨?_, ha_nz⟩
    simp only [eval, toFrac, RExpr.eval]
    rw [ha_eq, neg_div F ha_nz]
  | add a b iha ihb =>
    obtain ⟨ha_eq, ha_nz⟩ := iha hok.1
    obtain ⟨hb_eq, hb_nz⟩ := ihb hok.2
    refine ⟨?_, mul_ne_zero F ha_nz hb_nz⟩
    simp only [eval, toFrac, RExpr.eval]
    rw [ha_eq, hb_eq, div_add_div F ha_nz hb_nz]
  | sub a b iha ihb =>
    obtain ⟨ha_eq, ha_nz⟩ := iha hok.1
    obtain ⟨hb_eq, hb_nz⟩ := ihb hok.2
    refine ⟨?_, mul_ne_zero F ha_nz hb_nz⟩
    simp only [eval, toFrac, RExpr.eval]
    rw [ha_eq, hb_eq, div_sub_div F ha_nz hb_nz]
  | mul a b iha ihb =>
    obtain ⟨ha_eq, ha_nz⟩ := iha hok.1
    obtain ⟨hb_eq, hb_nz⟩ := ihb hok.2
    refine ⟨?_, mul_ne_zero F ha_nz hb_nz⟩
    simp only [eval, toFrac, RExpr.eval]
    rw [ha_eq, hb_eq, div_mul_div F ha_nz hb_nz]
  | div a b iha ihb =>
    obtain ⟨ha_eq, ha_nz⟩ := iha hok.1
    obtain ⟨hb_eq, hb_nz⟩ := ihb hok.2.1
    have hb_val_nz : b.eval F env ≠ F.zero := hok.2.2
    have hq1_nz : b.toFrac.1.eval F env ≠ F.zero := by
      intro h0
      rw [hb_eq, div_eq_zero_iff_num F hb_nz h0] at hb_val_nz
      exact hb_val_nz rfl
    refine ⟨?_, mul_ne_zero F ha_nz hq1_nz⟩
    simp only [eval, toFrac, RExpr.eval]
    rw [ha_eq, hb_eq, div_div_div F ha_nz hq1_nz hb_nz]

theorem fexpr_eq {R : Type} (F : FieldOps R) (env : Nat → R) (a b : FExpr)
    (ha : a.denOk F env) (hb : b.denOk F env)
    (hnorm : (FExpr.sub a b).toFrac.1.norm = []) :
    a.eval F env = b.eval F env := by
  have hsub := (FExpr.sub a b).toFrac_spec F env ⟨ha, hb⟩
  have hnum0 : (FExpr.sub a b).toFrac.1.eval F env = F.zero := by
    rw [← RExpr.eval_norm F env, hnorm, evalPoly]
  have hzero : (FExpr.sub a b).eval F env = F.zero := by
    rw [hsub.1, div_eq_zero_iff_num F hsub.2 hnum0]
  exact eq_of_sub_eq_zero F hzero

end BecDomainWall
