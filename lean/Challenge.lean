/-
  Statement-only Challenge boundary for the 1D Two-Component BEC Domain Wall
  (beta = 3 exact spectrum and beta -> 1+ weak-coupling shape-mode existence).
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

theorem beta3_profile_exact {R : Type} (F : FieldOps R) (t s : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    (let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let f1'' := F.mul s t
    let f2'' := F.neg (F.mul s t)
    let res1 := F.add (F.neg (F.div f1'' two))
      (F.mul (F.sub (F.add (F.mul f1 f1) (F.mul three (F.mul f2 f2))) F.one) f1)
    let res2 := F.add (F.neg (F.div f2'' two))
      (F.mul (F.sub (F.add (F.mul f2 f2) (F.mul three (F.mul f1 f1))) F.one) f2)
    res1 = F.zero ∧ res2 = F.zero) := by sorry

theorem beta3_decoupling_factorization {R : Type} (F : FieldOps R)
    (t s xi eta xi'' eta'' psi psi' psi'' : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    (let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let vdiag := F.sub (F.add (F.mul three (F.mul f1 f1)) (F.mul three (F.mul f2 f2))) F.one
    let voff := F.mul (F.mul two three) (F.mul f1 f2)
    let l1 := F.add (F.neg (F.div xi'' two)) (F.add (F.mul vdiag xi) (F.mul voff eta))
    let l2 := F.add (F.neg (F.div eta'' two)) (F.add (F.mul voff xi) (F.mul vdiag eta))
    let a2psi := F.add psi' (F.mul (F.mul two t) psi)
    let a2psi' := F.add psi'' (F.mul two (F.add (F.mul s psi) (F.mul t psi')))
    let a2star_a2 := F.div (F.add (F.neg a2psi') (F.mul (F.mul two t) a2psi)) two
    let a2star_psi := F.add (F.neg psi') (F.mul (F.mul two t) psi)
    let a2star_psi' := F.add (F.neg psi'') (F.mul two (F.add (F.mul s psi) (F.mul t psi')))
    let a2_a2star := F.div (F.add a2star_psi' (F.mul (F.mul two t) a2star_psi)) two
    let a1psi := F.add psi' (F.mul t psi)
    let a1psi' := F.add psi'' (F.add (F.mul s psi) (F.mul t psi'))
    let a1star_a1 := F.div (F.add (F.neg a1psi') (F.mul t a1psi)) two
    let a1star_psi := F.add (F.neg psi') (F.mul t psi)
    let a1star_psi' := F.add (F.neg psi'') (F.add (F.mul s psi) (F.mul t psi'))
    let a1_a1star := F.div (F.add a1star_psi' (F.mul t a1star_psi)) two
    let lsum := F.add (F.neg (F.div (F.add xi'' eta'') two)) (F.mul two (F.add xi eta))
    let ldiff := F.add (F.neg (F.div (F.sub xi'' eta'') two))
      (F.mul (F.sub two (F.mul three s)) (F.sub xi eta))
    let ldiff_psi := F.add (F.neg (F.div psi'' two)) (F.mul (F.sub two (F.mul three s)) psi)
    let lfree_psi := F.add (F.neg (F.div psi'' two)) (F.mul two psi)
    (F.add l1 l2 = lsum ∧ F.sub l1 l2 = ldiff) ∧
    (a2star_a2 = ldiff_psi ∧
     a2_a2star = F.add a1star_a1 (F.mul (F.div three two) psi) ∧
     F.add a1_a1star (F.mul (F.div three two) psi) = lfree_psi)) := by sorry

theorem beta3_shape_mode_exact {R : Type} (F : FieldOps R) (t s sig : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    (let two := ofNat F 2
    let three := ofNat F 3
    let pot := F.sub two (F.mul three s)
    let phi0 := s
    let phi0' := F.neg (F.mul (F.mul two s) t)
    let phi0'' := F.mul (F.mul two s) (F.sub (F.mul two (F.mul t t)) s)
    let a2phi0 := F.add phi0' (F.mul (F.mul two t) phi0)
    let ldiff_phi0 := F.add (F.neg (F.div phi0'' two)) (F.mul pot phi0)
    let phi1 := F.mul t sig
    let phi1' := F.mul (F.sub s (F.mul t t)) sig
    let phi1'' := F.mul (F.sub (F.mul t (F.mul t t)) (F.mul (F.mul (ofNat F 5) s) t)) sig
    let a2phi1 := F.add phi1' (F.mul (F.mul two t) phi1)
    let ldiff_phi1 := F.add (F.neg (F.div phi1'' two)) (F.mul pot phi1)
    let phir := F.sub two (F.mul three s)
    let phir'' := F.mul (F.mul (ofNat F 6) s) (F.sub s (F.mul two (F.mul t t)))
    let ldiff_phir := F.add (F.neg (F.div phir'' two)) (F.mul pot phir)
    a2phi0 = F.zero ∧
    ldiff_phi0 = F.zero ∧
    a2phi1 = sig ∧
    ldiff_phi1 = F.mul (F.div three two) phi1 ∧
    ldiff_phir = F.mul two phir) := by sorry

theorem weak_coupling_quadratic_form_identity {R : Type} (F : FieldOps R)
    (d u v u' v' H H' theta' : R)
    (hd : d ≠ F.zero)
    (hS : F.add (F.mul u u) (F.mul v v) ≠ F.zero)
    (h_fi : F.add (F.mul u' u') (F.mul v' v') =
      F.add (F.div (F.mul (F.sub F.one (F.add (F.mul u u) (F.mul v v)))
        (F.sub F.one (F.add (F.mul u u) (F.mul v v)))) (F.mul (ofNat F 2) d))
        (F.mul (F.mul u u) (F.mul v v)))
    (h_th : F.mul (F.mul (F.add (F.mul u u) (F.mul v v)) (F.add (F.mul u u) (F.mul v v)))
        (F.mul theta' theta') =
      F.sub (F.mul (F.add (F.mul u u) (F.mul v v)) (F.add (F.mul u' u') (F.mul v' v')))
        (F.mul (F.add (F.mul u u') (F.mul v v')) (F.add (F.mul u u') (F.mul v v')))) :
    (let two := ofNat F 2
    let three := ofNat F 3
    let four := ofNat F 4
    let S := F.add (F.mul u u) (F.mul v v)
    let m := F.sub F.one S
    let p := F.div (F.mul (F.mul two u) v) S
    let h := F.div (F.sub (F.mul u u) (F.mul v v)) S
    let u'' := F.mul u (F.sub (F.mul v v) (F.div m d))
    let v'' := F.mul v (F.sub (F.mul u u) (F.div m d))
    let S' := F.mul two (F.add (F.mul u u') (F.mul v v'))
    let S'' := F.mul two (F.add (F.add (F.mul u' u') (F.mul v' v'))
      (F.add (F.mul u u'') (F.mul v v'')))
    let kin := F.add (F.mul (F.add (F.mul H' v) (F.mul H v')) (F.add (F.mul H' v) (F.mul H v')))
      (F.mul (F.add (F.mul H' u) (F.mul H u')) (F.add (F.mul H' u) (F.mul H u')))
    let ibp := F.add (F.mul (F.mul H H') S') (F.div (F.mul (F.mul H H) S'') two)
    let pot := F.mul (F.mul H H)
      (F.sub (F.add
        (F.mul (F.mul v v) (F.add (F.div (F.sub (F.mul two (F.mul u u)) m) d) (F.sub (F.mul v v) F.one)))
        (F.mul (F.mul u u) (F.add (F.div (F.sub (F.mul two (F.mul v v)) m) d) (F.sub (F.mul u u) F.one))))
        (F.mul (F.mul four (F.mul (F.mul u u) (F.mul v v))) (F.add (F.div F.one d) F.one)))
    let target := F.add (F.mul S (F.mul H' H'))
      (F.mul (F.sub (F.mul (F.mul S S) (F.sub F.one (F.mul two (F.mul p p)))) S) (F.mul H H))
    let q_core := F.sub (F.add (F.mul (F.mul four S) (F.mul theta' theta'))
      (F.mul (F.mul S S) (F.sub F.one (F.mul p p)))) S
    let q_target := F.sub (F.sub (F.div (F.mul two (F.mul m m)) d) (F.mul S m))
      (F.div (F.mul S' S') S)
    S'' = F.sub (F.div (F.mul three (F.mul (F.mul S S) (F.mul p p))) two)
      (F.div (F.mul m (F.sub (F.mul three S) F.one)) d) ∧
    F.add (F.sub kin ibp) pot = target ∧
    F.add (F.mul p p) (F.mul h h) = F.one ∧
    q_core = q_target) := by sorry

theorem weak_coupling_limit_integral_neg {R : Type} (F : FieldOps R) (y : R) :
    (let four := ofNat F 4
    let eight := ofNat F 8
    let nine := ofNat F 9
    let forty := ofNat F 40
    let integrand := F.mul
      (F.sub (F.mul (F.div nine eight) (F.sub F.one (F.mul y y)))
        (F.div (ofNat F 3) four))
      (F.mul y y)
    let antiderivDeriv := F.sub
      (F.mul (F.div (ofNat F 3) eight) (F.mul y y))
      (F.mul (F.div nine eight) (F.mul (F.mul y y) (F.mul y y)))
    let antiderivAt (z : R) := F.sub
      (F.mul (F.div F.one eight) (F.mul z (F.mul z z)))
      (F.mul (F.div nine forty) (F.mul z (F.mul (F.mul z z) (F.mul z z))))
    let defIntegral := F.sub (antiderivAt F.one) (antiderivAt (F.neg F.one))
    antiderivDeriv = integrand ∧
    defIntegral = F.neg (F.div F.one (ofNat F 5)) ∧
    F.lt defIntegral F.zero) := by sorry

end BecDomainWall
