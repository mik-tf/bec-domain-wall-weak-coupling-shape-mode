/-
  Exact beta = 3 Domain-Wall Profile, Sum/Difference Decoupling,
  Two-Step SUSY/Darboux Factorization, and Complete Discrete/Threshold Eigenstates.
-/
import BecDomainWall.Field

namespace BecDomainWall

private theorem c1_eq {R : Type} (F : FieldOps R) : ofInt F 1 = F.one := by
  change F.add F.zero F.one = F.one; exact F.zero_add F.one
private theorem c2_eq {R : Type} (F : FieldOps R) : ofInt F 2 = ofNat F 2 := rfl
private theorem c3_eq {R : Type} (F : FieldOps R) : ofInt F 3 = ofNat F 3 := rfl
private theorem c5_eq {R : Type} (F : FieldOps R) : ofInt F 5 = ofNat F 5 := rfl
private theorem c6_eq {R : Type} (F : FieldOps R) : ofInt F 6 = ofNat F 6 := rfl

private theorem two_ne_zero {R : Type} (F : FieldOps R) : ofNat F 2 ≠ F.zero :=
  ofNat_succ_ne_zero F 1

private theorem mul_div2 {R : Type} (F : FieldOps R) (a : R) :
    F.mul (F.div a (ofNat F 2)) (ofNat F 2) = a :=
  F.div_mul_cancel (two_ne_zero F)

private theorem mul_sq_eq {R : Type} (F : FieldOps R) (a b : R) :
    F.mul (F.mul a a) (F.mul b b) = F.mul (F.mul a b) (F.mul a b) := by
  let env : Nat → R | 0 => a | _ => b
  have h := rexpr_eq F env (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl
  simpa [RExpr.eval, env] using h

theorem beta3_profile_exact {R : Type} (F : FieldOps R) (t s : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let f1'' := F.mul s t
    let f2'' := F.neg (F.mul s t)
    let res1 := F.add (F.neg (F.div f1'' two))
      (F.mul (F.sub (F.add (F.mul f1 f1) (F.mul three (F.mul f2 f2))) F.one) f1)
    let res2 := F.add (F.neg (F.div f2'' two))
      (F.mul (F.sub (F.add (F.mul f2 f2) (F.mul three (F.mul f1 f1))) F.one) f2)
    res1 = F.zero ∧ res2 = F.zero := by
  subst hs
  intro two three f1 f2 f1'' f2'' res1 res2
  have h2 : two ≠ F.zero := two_ne_zero F
  have h4 : F.mul two two ≠ F.zero := mul_ne_zero F h2 h2
  have h8nz : F.mul (F.mul two two) two ≠ F.zero := mul_ne_zero F h4 h2
  let env : Nat → R := fun _ => t
  let es : RExpr := .sub (.const 1) (.mul (.var 0) (.var 0))
  let em1 : RExpr := .sub (.const 1) (.var 0)
  let ep1 : RExpr := .add (.const 1) (.var 0)
  have hf1 : F.mul f1 two = F.sub F.one t := mul_div2 F _
  have hf2 : F.mul f2 two = F.add F.one t := mul_div2 F _
  have hmul_f1_4 : F.mul (F.add (F.mul f1 f1) (F.mul three (F.mul f2 f2))) (F.mul two two) =
      F.add (F.mul (F.sub F.one t) (F.sub F.one t)) (F.mul three (F.mul (F.add F.one t) (F.add F.one t))) := by
    rw [F.right_distrib, mul_sq_eq, hf1, F.mul_assoc, mul_sq_eq, hf2]
  have hmul_f2_4 : F.mul (F.add (F.mul f2 f2) (F.mul three (F.mul f1 f1))) (F.mul two two) =
      F.add (F.mul (F.add F.one t) (F.add F.one t)) (F.mul three (F.mul (F.sub F.one t) (F.sub F.one t))) := by
    rw [F.right_distrib, mul_sq_eq, hf2, F.mul_assoc, mul_sq_eq, hf1]
  have hshift : ∀ a b : R, F.mul (F.mul a b) (F.mul (F.mul two two) two) =
      F.mul (F.mul a (F.mul two two)) (F.mul b two) := by
    intro a b
    let ev : Nat → R | 0 => a | 1 => b | _ => two
    have h := rexpr_eq F ev (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.var 2))) rfl
    simpa [RExpr.eval, ev] using h
  refine ⟨?_, ?_⟩
  · apply eq_of_mul_nonzero F h8nz
    rw [F.zero_mul]
    calc F.mul res1 (F.mul (F.mul two two) two)
        = F.add (F.mul (F.neg (F.div f1'' two)) (F.mul (F.mul two two) two))
            (F.mul (F.mul (F.sub (F.add (F.mul f1 f1) (F.mul three (F.mul f2 f2))) F.one) f1)
              (F.mul (F.mul two two) two)) := F.right_distrib _ _ _
      _ = F.add (F.neg (F.mul f1'' (F.mul two two)))
            (F.mul (F.sub (F.mul (F.add (F.mul f1 f1) (F.mul three (F.mul f2 f2))) (F.mul two two))
              (F.mul two two)) (F.mul f1 two)) := by
            congr 1
            · rw [F.neg_mul, F.mul_comm (F.mul two two) two, ← F.mul_assoc, mul_div2]
            · rw [hshift, F.sub_eq, F.right_distrib, F.neg_mul, F.one_mul, ← F.sub_eq]
      _ = F.add (F.neg (F.mul (F.mul (F.sub F.one (F.mul t t)) t) (F.mul two two)))
            (F.mul (F.sub (F.add (F.mul (F.sub F.one t) (F.sub F.one t))
              (F.mul three (F.mul (F.add F.one t) (F.add F.one t)))) (F.mul two two)) (F.sub F.one t)) := by
            rw [hmul_f1_4, hf1]
      _ = F.zero := by
            let e : RExpr := .add (.neg (.mul (.mul es (.var 0)) (.mul (.const 2) (.const 2))))
              (.mul (.sub (.add (.mul em1 em1) (.mul (.const 3) (.mul ep1 ep1))) (.mul (.const 2) (.const 2))) em1)
            have h := rexpr_eq F env e (.const 0) rfl
            simp only [e, es, em1, ep1, RExpr.eval, c1_eq, c2_eq, c3_eq, ofInt_zero] at h
            exact h
  · apply eq_of_mul_nonzero F h8nz
    rw [F.zero_mul]
    calc F.mul res2 (F.mul (F.mul two two) two)
        = F.add (F.mul (F.neg (F.div f2'' two)) (F.mul (F.mul two two) two))
            (F.mul (F.mul (F.sub (F.add (F.mul f2 f2) (F.mul three (F.mul f1 f1))) F.one) f2)
              (F.mul (F.mul two two) two)) := F.right_distrib _ _ _
      _ = F.add (F.neg (F.mul f2'' (F.mul two two)))
            (F.mul (F.sub (F.mul (F.add (F.mul f2 f2) (F.mul three (F.mul f1 f1))) (F.mul two two))
              (F.mul two two)) (F.mul f2 two)) := by
            congr 1
            · rw [F.neg_mul, F.mul_comm (F.mul two two) two, ← F.mul_assoc, mul_div2]
            · rw [hshift, F.sub_eq, F.right_distrib, F.neg_mul, F.one_mul, ← F.sub_eq]
      _ = F.add (F.neg (F.mul (F.neg (F.mul (F.sub F.one (F.mul t t)) t)) (F.mul two two)))
            (F.mul (F.sub (F.add (F.mul (F.add F.one t) (F.add F.one t))
              (F.mul three (F.mul (F.sub F.one t) (F.sub F.one t)))) (F.mul two two)) (F.add F.one t)) := by
            rw [hmul_f2_4, hf2]
      _ = F.zero := by
            let e : RExpr := .add (.neg (.mul (.neg (.mul es (.var 0))) (.mul (.const 2) (.const 2))))
              (.mul (.sub (.add (.mul ep1 ep1) (.mul (.const 3) (.mul em1 em1))) (.mul (.const 2) (.const 2))) ep1)
            have h := rexpr_eq F env e (.const 0) rfl
            simp only [e, es, em1, ep1, RExpr.eval, c1_eq, c2_eq, c3_eq, ofInt_zero] at h
            exact h

private theorem norm_b3_lsum :
    RExpr.norm (.add (.add (.neg (.mul (.var 0) (.const 2))) (.add (.mul (.sub (.const 8) (.mul (.const 6) (.var 4))) (.var 2)) (.mul (.mul (.const 6) (.var 4)) (.var 3))))
      (.add (.neg (.mul (.var 1) (.const 2))) (.add (.mul (.mul (.const 6) (.var 4)) (.var 2)) (.mul (.sub (.const 8) (.mul (.const 6) (.var 4))) (.var 3))))) =
    RExpr.norm (.add (.neg (.mul (.add (.var 0) (.var 1)) (.const 2)))
      (.mul (.mul (.const 2) (.add (.var 2) (.var 3))) (.mul (.const 2) (.const 2)))) := rfl

private theorem norm_b3_ldiff :
    RExpr.norm (.add (.add (.neg (.mul (.var 0) (.const 2))) (.add (.mul (.sub (.const 8) (.mul (.const 6) (.var 4))) (.var 2)) (.mul (.mul (.const 6) (.var 4)) (.var 3))))
      (.neg (.add (.neg (.mul (.var 1) (.const 2))) (.add (.mul (.mul (.const 6) (.var 4)) (.var 2)) (.mul (.sub (.const 8) (.mul (.const 6) (.var 4))) (.var 3)))))) =
    RExpr.norm (.add (.neg (.mul (.sub (.var 0) (.var 1)) (.const 2)))
      (.mul (.mul (.sub (.const 2) (.mul (.const 3) (.var 4))) (.sub (.var 2) (.var 3))) (.mul (.const 2) (.const 2)))) := rfl

private theorem norm_b3_fac1 :
    RExpr.norm (.add (.neg (.add (.var 3) (.mul (.const 2) (.add (.mul (.sub (.const 1) (.mul (.var 0) (.var 0))) (.var 1)) (.mul (.var 0) (.var 2))))))
      (.mul (.mul (.const 2) (.var 0)) (.add (.var 2) (.mul (.mul (.const 2) (.var 0)) (.var 1))))) =
    RExpr.norm (.add (.neg (.var 3)) (.mul (.mul (.sub (.const 2) (.mul (.const 3) (.sub (.const 1) (.mul (.var 0) (.var 0))))) (.var 1)) (.const 2))) := rfl

private theorem norm_b3_fac2 :
    RExpr.norm (.add (.add (.neg (.var 3)) (.mul (.const 2) (.add (.mul (.sub (.const 1) (.mul (.var 0) (.var 0))) (.var 1)) (.mul (.var 0) (.var 2)))))
      (.mul (.mul (.const 2) (.var 0)) (.add (.neg (.var 2)) (.mul (.mul (.const 2) (.var 0)) (.var 1))))) =
    RExpr.norm (.add (.add (.neg (.add (.var 3) (.add (.mul (.sub (.const 1) (.mul (.var 0) (.var 0))) (.var 1)) (.mul (.var 0) (.var 2)))))
      (.mul (.var 0) (.add (.var 2) (.mul (.var 0) (.var 1))))) (.mul (.const 3) (.var 1))) := rfl

private theorem norm_b3_fac3 :
    RExpr.norm (.add (.add (.add (.neg (.var 3)) (.add (.mul (.sub (.const 1) (.mul (.var 0) (.var 0))) (.var 1)) (.mul (.var 0) (.var 2))))
      (.mul (.var 0) (.add (.neg (.var 2)) (.mul (.var 0) (.var 1))))) (.mul (.const 3) (.var 1))) =
    RExpr.norm (.add (.neg (.var 3)) (.mul (.mul (.const 2) (.var 1)) (.const 2))) := rfl

private theorem beta3_vdiag4 {R : Type} (F : FieldOps R) (t : R) :
    let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let vdiag := F.sub (F.add (F.mul three (F.mul f1 f1)) (F.mul three (F.mul f2 f2))) F.one
    F.mul vdiag (F.mul two two) =
      F.sub (F.mul two (F.mul two two)) (F.mul (ofNat F 6) (F.sub F.one (F.mul t t))) := by
  intro two three f1 f2 vdiag
  have hf1 : F.mul f1 two = F.sub F.one t := mul_div2 F _
  have hf2 : F.mul f2 two = F.add F.one t := mul_div2 F _
  dsimp [vdiag]
  rw [F.sub_eq, F.right_distrib, F.neg_mul, F.one_mul, ← F.sub_eq, F.right_distrib,
      F.mul_assoc, mul_sq_eq, hf1, F.mul_assoc, mul_sq_eq, hf2]
  let env : Nat → R := fun _ => t
  let es : RExpr := .sub (.const 1) (.mul (.var 0) (.var 0))
  let em1 : RExpr := .sub (.const 1) (.var 0)
  let ep1 : RExpr := .add (.const 1) (.var 0)
  let el : RExpr := .sub (.add (.mul (.const 3) (.mul em1 em1)) (.mul (.const 3) (.mul ep1 ep1))) (.mul (.const 2) (.const 2))
  let er : RExpr := .sub (.mul (.const 2) (.mul (.const 2) (.const 2))) (.mul (.const 6) es)
  have h := rexpr_eq F env el er rfl
  simp only [el, er, em1, ep1, es, RExpr.eval, c1_eq, c2_eq, c3_eq, c6_eq] at h
  exact h

private theorem beta3_voff4 {R : Type} (F : FieldOps R) (t : R) :
    let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let voff := F.mul (F.mul two three) (F.mul f1 f2)
    F.mul voff (F.mul two two) = F.mul (ofNat F 6) (F.sub F.one (F.mul t t)) := by
  intro two three f1 f2 voff
  have hf1 : F.mul f1 two = F.sub F.one t := mul_div2 F _
  have hf2 : F.mul f2 two = F.add F.one t := mul_div2 F _
  dsimp [voff]
  rw [F.mul_assoc]
  have hm : F.mul (F.mul f1 f2) (F.mul two two) = F.mul (F.sub F.one t) (F.add F.one t) := by
    let ev : Nat → R | 0 => f1 | 1 => f2 | _ => two
    have h := rexpr_eq F ev (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) rfl
    simp only [RExpr.eval, ev] at h
    rw [h, hf1, hf2]
  rw [hm]
  let env : Nat → R := fun _ => t
  let es : RExpr := .sub (.const 1) (.mul (.var 0) (.var 0))
  let em1 : RExpr := .sub (.const 1) (.var 0)
  let ep1 : RExpr := .add (.const 1) (.var 0)
  let el : RExpr := .mul (.mul (.const 2) (.const 3)) (.mul em1 ep1)
  let er : RExpr := .mul (.const 6) es
  have h := rexpr_eq F env el er rfl
  simp only [el, er, em1, ep1, es, RExpr.eval, c1_eq, c2_eq, c3_eq, c6_eq] at h
  exact h

private theorem beta3_l1_4 {R : Type} (F : FieldOps R) (t xi eta xi'' : R) :
    let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let vdiag := F.sub (F.add (F.mul three (F.mul f1 f1)) (F.mul three (F.mul f2 f2))) F.one
    let voff := F.mul (F.mul two three) (F.mul f1 f2)
    let l1 := F.add (F.neg (F.div xi'' two)) (F.add (F.mul vdiag xi) (F.mul voff eta))
    F.mul l1 (F.mul two two) =
      F.add (F.neg (F.mul xi'' two))
        (F.add (F.mul (F.mul vdiag (F.mul two two)) xi) (F.mul (F.mul voff (F.mul two two)) eta)) := by
  intro two three f1 f2 vdiag voff l1
  dsimp [l1]
  rw [F.right_distrib, F.neg_mul, F.right_distrib]
  congr 1
  · rw [← F.mul_assoc, mul_div2]
  · congr 1 <;> rw [F.mul_assoc, F.mul_comm _ (F.mul two two), ← F.mul_assoc]

private theorem beta3_l2_4 {R : Type} (F : FieldOps R) (t xi eta eta'' : R) :
    let two := ofNat F 2
    let three := ofNat F 3
    let f1 := F.div (F.sub F.one t) two
    let f2 := F.div (F.add F.one t) two
    let vdiag := F.sub (F.add (F.mul three (F.mul f1 f1)) (F.mul three (F.mul f2 f2))) F.one
    let voff := F.mul (F.mul two three) (F.mul f1 f2)
    let l2 := F.add (F.neg (F.div eta'' two)) (F.add (F.mul voff xi) (F.mul vdiag eta))
    F.mul l2 (F.mul two two) =
      F.add (F.neg (F.mul eta'' two))
        (F.add (F.mul (F.mul voff (F.mul two two)) xi) (F.mul (F.mul vdiag (F.mul two two)) eta)) := by
  intro two three f1 f2 vdiag voff l2
  dsimp [l2]
  rw [F.right_distrib, F.neg_mul, F.right_distrib]
  congr 1
  · rw [← F.mul_assoc, mul_div2]
  · congr 1 <;> rw [F.mul_assoc, F.mul_comm _ (F.mul two two), ← F.mul_assoc]

theorem beta3_decoupling_factorization {R : Type} (F : FieldOps R)
    (t s xi eta xi'' eta'' psi psi' psi'' : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    let two := ofNat F 2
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
     F.add a1_a1star (F.mul (F.div three two) psi) = lfree_psi) := by
  subst hs
  intro two three f1 f2 vdiag voff l1 l2 a2psi a2psi' a2star_a2 a2star_psi a2star_psi'
    a2_a2star a1psi a1psi' a1star_a1 a1star_psi a1star_psi' a1_a1star lsum ldiff ldiff_psi lfree_psi
  have h2 : two ≠ F.zero := two_ne_zero F
  have h4 : F.mul two two ≠ F.zero := mul_ne_zero F h2 h2
  have c8_eq : ofInt F 8 = F.mul two (F.mul two two) := by
    have h := rexpr_eq F (fun _ => t) (.const 8) (.mul (.const 2) (.mul (.const 2) (.const 2))) rfl
    simpa [RExpr.eval, c2_eq] using h
  let env1 : Nat → R
    | 0 => xi'' | 1 => eta'' | 2 => xi | 3 => eta | _ => F.sub F.one (F.mul t t)
  let env3 : Nat → R
    | 0 => t | 1 => psi | 2 => psi' | 3 => psi'' | _ => F.sub F.one (F.mul t t)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · apply eq_of_mul_nonzero F h4
    rw [F.right_distrib, beta3_l1_4, beta3_l2_4, beta3_vdiag4, beta3_voff4]
    have hlsum4 : F.mul lsum (F.mul two two) =
        F.add (F.neg (F.mul (F.add xi'' eta'') two)) (F.mul (F.mul two (F.add xi eta)) (F.mul two two)) := by
      dsimp [lsum]
      rw [F.right_distrib, F.neg_mul, ← F.mul_assoc, mul_div2]
    rw [hlsum4]
    have h := rexpr_eq F env1 _ _ norm_b3_lsum
    simp only [RExpr.eval, env1, c2_eq, c6_eq, c8_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h4
    rw [F.sub_eq, F.right_distrib, F.neg_mul, beta3_l1_4, beta3_l2_4, beta3_vdiag4, beta3_voff4]
    have hldiff4 : F.mul ldiff (F.mul two two) =
        F.add (F.neg (F.mul (F.sub xi'' eta'') two))
          (F.mul (F.mul (F.sub two (F.mul three (F.sub F.one (F.mul t t)))) (F.sub xi eta)) (F.mul two two)) := by
      dsimp [ldiff]
      rw [F.right_distrib, F.neg_mul, ← F.mul_assoc, mul_div2]
    rw [hldiff4]
    have h := rexpr_eq F env1 _ _ norm_b3_ldiff
    simp only [RExpr.eval, env1, c2_eq, c3_eq, c6_eq, c8_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    dsimp [a2star_a2, ldiff_psi]
    rw [mul_div2, F.right_distrib, F.neg_mul, mul_div2]
    have h := rexpr_eq F env3 _ _ norm_b3_fac1
    simp only [RExpr.eval, env3, c1_eq, c2_eq, c3_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    dsimp [a2_a2star, a1star_a1]
    have hrhs : F.mul (F.mul (F.div three two) psi) two = F.mul three psi := by
      rw [F.mul_assoc, F.mul_comm psi two, ← F.mul_assoc, mul_div2]
    rw [mul_div2, F.right_distrib, mul_div2, hrhs]
    have h := rexpr_eq F env3 _ _ norm_b3_fac2
    simp only [RExpr.eval, env3, c1_eq, c2_eq, c3_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    dsimp [a1_a1star, lfree_psi]
    have hlhs : F.mul (F.mul (F.div three two) psi) two = F.mul three psi := by
      rw [F.mul_assoc, F.mul_comm psi two, ← F.mul_assoc, mul_div2]
    rw [F.right_distrib, mul_div2, hlhs, F.right_distrib, F.neg_mul, mul_div2]
    have h := rexpr_eq F env3 _ _ norm_b3_fac3
    simp only [RExpr.eval, env3, c1_eq, c2_eq, c3_eq] at h
    exact h

theorem beta3_shape_mode_exact {R : Type} (F : FieldOps R) (t s sig : R)
    (hs : s = F.sub F.one (F.mul t t)) :
    let two := ofNat F 2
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
    ldiff_phir = F.mul two phir := by
  intro two three pot phi0 phi0' phi0'' a2phi0 ldiff_phi0 phi1 phi1' phi1'' a2phi1 ldiff_phi1
    phir phir'' ldiff_phir
  have h2 : two ≠ F.zero := two_ne_zero F
  have ht2 : F.mul t t = F.sub F.one s := by
    rw [hs]
    let ev : Nat → R := fun _ => t
    have h := rexpr_eq F ev (.mul (.var 0) (.var 0)) (.sub (.const 1) (.sub (.const 1) (.mul (.var 0) (.var 0)))) rfl
    simpa [RExpr.eval, ev, c1_eq] using h
  let env_s : Nat → R
    | 0 => t | 1 => sig | _ => s
  let evs : RExpr := .var 2
  let epot : RExpr := .sub (.const 2) (.mul (.const 3) evs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a2phi0, phi0', phi0]
    let el : RExpr := .add (.neg (.mul (.mul (.const 2) evs) (.var 0))) (.mul (.mul (.const 2) (.var 0)) evs)
    have h := rexpr_eq F env_s el (.const 0) rfl
    simp only [el, evs, RExpr.eval, c2_eq, ofInt_zero] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    rw [F.zero_mul]
    dsimp [ldiff_phi0, pot, phi0'', phi0]
    rw [F.right_distrib, F.neg_mul, mul_div2, ht2]
    let el : RExpr := .add (.neg (.mul (.mul (.const 2) evs) (.sub (.mul (.const 2) (.sub (.const 1) evs)) evs)))
      (.mul (.mul epot evs) (.const 2))
    have h := rexpr_eq F env_s el (.const 0) rfl
    simp only [el, epot, evs, RExpr.eval, c1_eq, c2_eq, c3_eq, ofInt_zero] at h
    exact h
  · dsimp [a2phi1, phi1', phi1]
    have h2t2 : F.mul (F.mul two t) (F.mul t sig) = F.mul (F.mul two (F.sub F.one s)) sig := by
      rw [← ht2]
      let ev : Nat → R | 0 => two | 1 => t | _ => sig
      have h := rexpr_eq F ev (.mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))
        (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) rfl
      simpa [RExpr.eval, ev] using h
    rw [h2t2, ht2]
    let el : RExpr := .add (.mul (.sub evs (.sub (.const 1) evs)) (.var 1)) (.mul (.mul (.const 2) (.sub (.const 1) evs)) (.var 1))
    have h := rexpr_eq F env_s el (.var 1) rfl
    simp only [el, evs, RExpr.eval, env_s, c1_eq, c2_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    have hrhs : F.mul (F.mul (F.div three two) phi1) two = F.mul three phi1 := by
      rw [F.mul_assoc, F.mul_comm phi1 two, ← F.mul_assoc, mul_div2]
    rw [hrhs]
    dsimp [ldiff_phi1, pot, phi1'', phi1]
    rw [F.right_distrib, F.neg_mul, mul_div2, ht2]
    let ephi1 : RExpr := .mul (.var 0) (.var 1)
    let ephi1'' : RExpr := .mul (.sub (.mul (.var 0) (.sub (.const 1) evs)) (.mul (.mul (.const 5) evs) (.var 0))) (.var 1)
    let el : RExpr := .add (.neg ephi1'') (.mul (.mul epot ephi1) (.const 2))
    let er : RExpr := .mul (.const 3) ephi1
    have h := rexpr_eq F env_s el er rfl
    simp only [el, er, ephi1'', ephi1, epot, evs, RExpr.eval, c1_eq, c2_eq, c3_eq, c5_eq] at h
    exact h
  · apply eq_of_mul_nonzero F h2
    dsimp [ldiff_phir, pot, phir'', phir]
    rw [F.right_distrib, F.neg_mul, mul_div2, ht2]
    let ephir : RExpr := .sub (.const 2) (.mul (.const 3) evs)
    let ephir'' : RExpr := .mul (.mul (.const 6) evs) (.sub evs (.mul (.const 2) (.sub (.const 1) evs)))
    let el : RExpr := .add (.neg ephir'') (.mul (.mul epot ephir) (.const 2))
    let er : RExpr := .mul (.mul (.const 2) ephir) (.const 2)
    have h := rexpr_eq F env_s el er rfl
    simp only [el, er, ephir'', ephir, epot, evs, RExpr.eval, c1_eq, c2_eq, c3_eq, c6_eq] at h
    exact h

end BecDomainWall
