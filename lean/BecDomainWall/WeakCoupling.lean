/-
  Weak-Coupling (beta -> 1+) Quadratic Form Cancellation Identity
  and Exact Limiting Integral Evaluation (-1/5 < 0).
-/
import BecDomainWall.Field

namespace BecDomainWall

private theorem c1_eq {R : Type} (F : FieldOps R) : ofInt F 1 = F.one := by
  change F.add F.zero F.one = F.one; exact F.zero_add F.one
private theorem c2_eq {R : Type} (F : FieldOps R) : ofInt F 2 = ofNat F 2 := rfl
private theorem c3_eq {R : Type} (F : FieldOps R) : ofInt F 3 = ofNat F 3 := rfl
private theorem c4_eq {R : Type} (F : FieldOps R) : ofInt F 4 = ofNat F 4 := rfl
private theorem c5_eq {R : Type} (F : FieldOps R) : ofInt F 5 = ofNat F 5 := rfl
private theorem c8_eq {R : Type} (F : FieldOps R) : ofInt F 8 = ofNat F 8 := rfl
private theorem c9_eq {R : Type} (F : FieldOps R) : ofInt F 9 = ofNat F 9 := rfl
private theorem c40_eq {R : Type} (F : FieldOps R) : ofInt F 40 = ofNat F 40 := rfl

private theorem mul_sq_eq {R : Type} (F : FieldOps R) (a b : R) :
    F.mul (F.mul a a) (F.mul b b) = F.mul (F.mul a b) (F.mul a b) := by
  let env : Nat → R | 0 => a | _ => b
  have h := rexpr_eq F env (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl
  simpa [RExpr.eval, env] using h

private theorem norm_wc_hsum :
    RExpr.norm (.add (.mul (.var 1) (.sub (.mul (.var 2) (.var 0)) (.var 3)))
      (.mul (.var 2) (.sub (.mul (.var 1) (.var 0)) (.var 3)))) =
    RExpr.norm (.sub (.mul (.mul (.const 2) (.mul (.var 1) (.var 2))) (.var 0))
      (.mul (.add (.var 1) (.var 2)) (.var 3))) := rfl

private theorem norm_wc_s2p2 :
    RExpr.norm (.add (.add (.mul (.sub (.const 1) (.var 1)) (.sub (.const 1) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 0))))
      (.mul (.const 2) (.sub (.mul (.mul (.const 2) (.var 2)) (.var 0)) (.mul (.var 1) (.sub (.const 1) (.var 1)))))) =
    RExpr.norm (.sub (.mul (.mul (.const 3) (.var 2)) (.mul (.const 2) (.var 0)))
      (.mul (.sub (.const 1) (.var 1)) (.sub (.mul (.const 3) (.var 1)) (.const 1)))) := rfl

private theorem norm_wc_spp :
    RExpr.norm (.mul (.sub (.mul (.mul (.const 3) (.var 2)) (.mul (.const 2) (.var 0)))
      (.mul (.sub (.const 1) (.var 1)) (.sub (.mul (.const 3) (.var 1)) (.const 1)))) (.const 2)) =
    RExpr.norm (.sub (.mul (.mul (.const 3) (.mul (.const 4) (.var 2))) (.var 0))
      (.mul (.mul (.sub (.const 1) (.var 1)) (.sub (.mul (.const 3) (.var 1)) (.const 1))) (.const 2))) := rfl

private theorem norm_wc_pot_inner :
    RExpr.norm (.mul (.sub (.add
      (.mul (.var 2) (.add (.sub (.mul (.const 2) (.var 1)) (.sub (.const 1) (.add (.var 1) (.var 2)))) (.mul (.sub (.var 2) (.const 1)) (.var 0))))
      (.mul (.var 1) (.add (.sub (.mul (.const 2) (.var 2)) (.sub (.const 1) (.add (.var 1) (.var 2)))) (.mul (.sub (.var 1) (.const 1)) (.var 0)))))
      (.mul (.mul (.const 4) (.mul (.var 1) (.var 2))) (.add (.const 1) (.var 0)))) (.const 2)) =
    RExpr.norm (.sub (.add (.mul (.const 8) (.mul (.var 1) (.var 2)))
        (.mul (.mul (.const 2) (.var 0)) (.sub (.sub (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))) (.mul (.const 2) (.mul (.var 1) (.var 2)))) (.add (.var 1) (.var 2)))))
      (.add (.mul (.mul (.const 2) (.sub (.const 1) (.add (.var 1) (.var 2)))) (.add (.var 1) (.var 2)))
        (.mul (.const 8) (.mul (.mul (.var 1) (.var 2)) (.add (.const 1) (.var 0)))))) := rfl

private theorem norm_wc_core_inner :
    RExpr.norm (.add
      (.sub (.add (.mul (.sub (.const 1) (.var 1)) (.sub (.const 1) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 0))))
        (.sub (.mul (.mul (.const 3) (.var 2)) (.mul (.const 2) (.var 0))) (.mul (.sub (.const 1) (.var 1)) (.sub (.mul (.const 3) (.var 1)) (.const 1)))))
      (.sub (.add (.mul (.const 8) (.var 2)) (.mul (.mul (.const 2) (.var 0)) (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.const 2) (.var 2))) (.var 1))))
        (.add (.mul (.mul (.const 2) (.sub (.const 1) (.var 1))) (.var 1)) (.mul (.const 8) (.mul (.var 2) (.add (.const 1) (.var 0))))))) =
    RExpr.norm (.mul (.sub (.sub (.mul (.var 1) (.var 1)) (.mul (.const 2) (.mul (.const 4) (.var 2)))) (.var 1)) (.mul (.const 2) (.var 0))) := rfl

private theorem norm_wc_q :
    RExpr.norm (.add (.sub (.mul (.mul (.const 2) (.mul (.var 1) (.var 1))) (.add (.mul (.sub (.const 1) (.var 1)) (.sub (.const 1) (.var 1))) (.mul (.var 2) (.mul (.const 2) (.var 0)))))
      (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 1))))
      (.sub (.mul (.sub (.mul (.var 1) (.var 1)) (.mul (.const 4) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.mul (.var 0) (.mul (.var 1) (.var 1)))))) =
    RExpr.norm (.sub (.sub (.mul (.mul (.const 2) (.mul (.sub (.const 1) (.var 1)) (.sub (.const 1) (.var 1)))) (.mul (.var 1) (.var 1)))
      (.mul (.mul (.var 1) (.sub (.const 1) (.var 1))) (.mul (.var 0) (.mul (.var 1) (.var 1)))))
      (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 1)))) := rfl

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
    let two := ofNat F 2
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
    q_core = q_target := by
  intro two three four S m p h u'' v'' S' S'' kin ibp pot target q_core q_target
  have h2 : two ≠ F.zero := ofNat_succ_ne_zero F 1
  have h2d : F.mul two d ≠ F.zero := mul_ne_zero F h2 hd
  have hS2 : F.mul S S ≠ F.zero := mul_ne_zero F hS hS
  have hdS2 : F.mul d (F.mul S S) ≠ F.zero := mul_ne_zero F hd hS2
  let u2 := F.mul u u
  let v2 := F.mul v v
  let uv2 := F.mul u2 v2
  have huv2_eq : F.mul (F.mul (F.mul two u) v) (F.mul (F.mul two u) v) = F.mul four uv2 := by
    let ev : Nat → R | 0 => u | _ => v
    have h1 := rexpr_eq F ev (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.mul (.const 4) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) rfl
    simpa [RExpr.eval, ev, c2_eq, c4_eq] using h1
  have hpS : F.mul p S = F.mul (F.mul two u) v := F.div_mul_cancel hS
  have hhS : F.mul h S = F.sub u2 v2 := F.div_mul_cancel hS
  have hp2S2 : F.mul (F.mul p p) (F.mul S S) = F.mul four uv2 := by
    rw [mul_sq_eq, hpS, huv2_eq]
  have hh2S2 : F.mul (F.mul h h) (F.mul S S) = F.mul (F.sub u2 v2) (F.sub u2 v2) := by
    rw [mul_sq_eq, hhS]
  have hS2p2 : F.mul (F.mul S S) (F.mul p p) = F.mul four uv2 := by
    rw [F.mul_comm (F.mul S S) (F.mul p p), hp2S2]
  have hu''d : F.mul u (F.mul u'' d) = F.mul u2 (F.sub (F.mul v2 d) m) := by
    dsimp [u'']
    rw [F.mul_assoc, F.sub_eq, F.right_distrib, F.neg_mul, F.div_mul_cancel hd, ← F.sub_eq]
    rw [← F.mul_assoc, F.mul_assoc u u _]
  have hv''d : F.mul v (F.mul v'' d) = F.mul v2 (F.sub (F.mul u2 d) m) := by
    dsimp [v'']
    rw [F.mul_assoc, F.sub_eq, F.right_distrib, F.neg_mul, F.div_mul_cancel hd, ← F.sub_eq]
    rw [← F.mul_assoc, F.mul_assoc v v _]
  have hfi_2d : F.mul (F.add (F.mul u' u') (F.mul v' v')) (F.mul two d) =
      F.add (F.mul m m) (F.mul uv2 (F.mul two d)) := by
    rw [h_fi, F.right_distrib, F.div_mul_cancel h2d]
  have hS''_d : F.mul S'' d =
      F.sub (F.mul (F.mul three uv2) (F.mul two d))
        (F.mul m (F.sub (F.mul three S) F.one)) := by
    have hmul_S''_d : F.mul S'' d =
        F.add (F.mul (F.add (F.mul u' u') (F.mul v' v')) (F.mul two d))
          (F.mul two (F.add (F.mul u (F.mul u'' d)) (F.mul v (F.mul v'' d)))) := by
      let x := F.add (F.mul u' u') (F.mul v' v')
      let ev : Nat → R | 0 => two | 1 => x | 2 => u | 3 => u'' | 4 => v | 5 => v'' | _ => d
      have h1 := rexpr_eq F ev
        (.mul (.mul (.var 0) (.add (.var 1) (.add (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 5))))) (.var 6))
        (.add (.mul (.var 1) (.mul (.var 0) (.var 6))) (.mul (.var 0) (.add (.mul (.var 2) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.mul (.var 5) (.var 6)))))) rfl
      simpa [RExpr.eval, ev, S'', x] using h1
    rw [hmul_S''_d, hfi_2d, hu''d, hv''d]
    have h_sum : F.add (F.mul u2 (F.sub (F.mul v2 d) m)) (F.mul v2 (F.sub (F.mul u2 d) m)) =
        F.sub (F.mul (F.mul two uv2) d) (F.mul S m) := by
      let ev : Nat → R | 0 => d | 1 => u2 | 2 => v2 | _ => m
      have h1 := rexpr_eq F ev _ _ norm_wc_hsum
      simpa [RExpr.eval, ev, c2_eq] using h1
    rw [h_sum]
    let ev2 : Nat → R | 0 => d | 1 => S | _ => uv2
    have h1 := rexpr_eq F ev2 _ _ norm_wc_s2p2
    simpa [RExpr.eval, ev2, c1_eq, c2_eq, c3_eq] using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply eq_of_mul_nonzero F h2d
    have ht1 : F.mul (F.div (F.mul three (F.mul (F.mul S S) (F.mul p p))) two) (F.mul d two) =
        F.mul (F.mul three (F.mul four uv2)) d := by
      rw [F.mul_comm d two, ← F.mul_assoc, F.div_mul_cancel h2, hS2p2]
    have ht2 : F.mul (F.div (F.mul m (F.sub (F.mul three S) F.one)) d) (F.mul d two) =
        F.mul (F.mul m (F.sub (F.mul three S) F.one)) two := by
      rw [← F.mul_assoc, F.div_mul_cancel hd]
    have hlhs : F.mul S'' (F.mul two d) =
        F.mul (F.sub (F.mul (F.mul three uv2) (F.mul two d)) (F.mul m (F.sub (F.mul three S) F.one))) two := by
      calc F.mul S'' (F.mul two d)
          = F.mul (F.mul S'' d) two := by rw [F.mul_comm two d, ← F.mul_assoc]
        _ = F.mul (F.sub (F.mul (F.mul three uv2) (F.mul two d)) (F.mul m (F.sub (F.mul three S) F.one))) two := by
              rw [hS''_d]
    have hrhs : F.mul (F.sub (F.div (F.mul three (F.mul (F.mul S S) (F.mul p p))) two)
        (F.div (F.mul m (F.sub (F.mul three S) F.one)) d)) (F.mul two d) =
        F.sub (F.mul (F.mul three (F.mul four uv2)) d) (F.mul (F.mul m (F.sub (F.mul three S) F.one)) two) := by
      rw [F.mul_comm two d, F.sub_eq, F.right_distrib, F.neg_mul, ht1, ht2, ← F.sub_eq]
    rw [hlhs, hrhs]
    let ev : Nat → R | 0 => d | 1 => S | _ => uv2
    have h1 := rexpr_eq F ev _ _ norm_wc_spp
    simpa [RExpr.eval, ev, c1_eq, c2_eq, c3_eq, c4_eq] using h1
  · apply eq_of_mul_nonzero F h2d
    have hkin_2d : F.mul kin (F.mul two d) =
        F.add (F.mul (F.add (F.mul (F.mul H' H') S) (F.mul (F.mul H H') S')) (F.mul two d))
          (F.mul (F.mul H H) (F.add (F.mul m m) (F.mul uv2 (F.mul two d)))) := by
      have h_alg : kin = F.add (F.add (F.mul (F.mul H' H') S) (F.mul (F.mul H H') S'))
          (F.mul (F.mul H H) (F.add (F.mul u' u') (F.mul v' v'))) := by
        let env_k : Nat → R
          | 0 => u | 1 => v | 2 => u' | 3 => v' | 4 => H | _ => H'
        let eu := RExpr.var 0; let ev := RExpr.var 1; let eu' := RExpr.var 2
        let ev' := RExpr.var 3; let kH := RExpr.var 4; let kH' := RExpr.var 5
        let ekS := RExpr.add (.mul eu eu) (.mul ev ev)
        let ekS' := RExpr.mul (.const 2) (.add (.mul eu eu') (.mul ev ev'))
        let ek1 : RExpr := .add (.mul (.add (.mul kH' ev) (.mul kH ev')) (.add (.mul kH' ev) (.mul kH ev')))
          (.mul (.add (.mul kH' eu) (.mul kH eu')) (.add (.mul kH' eu) (.mul kH eu')))
        let ek2 : RExpr := .add (.add (.mul (.mul kH' kH') ekS) (.mul (.mul kH kH') ekS'))
          (.mul (.mul kH kH) (.add (.mul eu' eu') (.mul ev' ev')))
        have h1 := rexpr_eq F env_k ek1 ek2 rfl
        simp only [ek1, ek2, ekS, ekS', eu, ev, eu', ev', kH, kH', RExpr.eval, c2_eq] at h1
        exact h1
      rw [h_alg, F.right_distrib, F.mul_assoc (F.mul H H), hfi_2d]
    have hibp_2d : F.mul ibp (F.mul two d) =
        F.add (F.mul (F.mul (F.mul H H') S') (F.mul two d)) (F.mul (F.mul H H) (F.mul S'' d)) := by
      dsimp [ibp]
      rw [F.right_distrib]
      congr 1
      rw [← F.mul_assoc, F.div_mul_cancel h2, F.mul_assoc]
    have hpot_d : F.mul pot d =
        F.mul (F.mul H H)
          (F.sub (F.add
            (F.mul v2 (F.add (F.sub (F.mul two u2) m) (F.mul (F.sub v2 F.one) d)))
            (F.mul u2 (F.add (F.sub (F.mul two v2) m) (F.mul (F.sub u2 F.one) d))))
            (F.mul (F.mul four uv2) (F.add F.one d))) := by
      dsimp [pot]
      rw [F.mul_assoc]; congr 1
      rw [F.sub_eq, F.right_distrib, F.neg_mul, F.right_distrib, F.mul_assoc v2,
          F.right_distrib (F.div _ d), F.div_mul_cancel hd, F.mul_assoc u2,
          F.right_distrib (F.div _ d), F.div_mul_cancel hd, F.mul_assoc (F.mul four _),
          F.right_distrib (F.div F.one d), F.div_mul_cancel hd, F.one_mul, ← F.sub_eq]
    have hpot_2d : F.mul pot (F.mul two d) = F.mul (F.mul pot d) two := by
      rw [F.mul_comm two d, ← F.mul_assoc]
    have htarg_2d : F.mul target (F.mul two d) =
        F.add (F.mul (F.mul S (F.mul H' H')) (F.mul two d))
          (F.mul (F.mul H H) (F.mul (F.sub (F.sub (F.mul S S) (F.mul two (F.mul four uv2))) S) (F.mul two d))) := by
      have hp2 : F.mul (F.mul S S) (F.sub F.one (F.mul two (F.mul p p))) =
          F.sub (F.mul S S) (F.mul two (F.mul four uv2)) := by
        calc F.mul (F.mul S S) (F.sub F.one (F.mul two (F.mul p p)))
            = F.sub (F.mul S S) (F.mul two (F.mul (F.mul p p) (F.mul S S))) := by
                let ev : Nat → R | 0 => S | _ => p
                have h1 := rexpr_eq F ev
                  (.mul (.mul (.var 0) (.var 0)) (.sub (.const 1) (.mul (.const 2) (.mul (.var 1) (.var 1)))))
                  (.sub (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))))) rfl
                simpa [RExpr.eval, ev, c1_eq, c2_eq] using h1
          _ = F.sub (F.mul S S) (F.mul two (F.mul four uv2)) := by rw [hp2S2]
      dsimp [target]
      rw [hp2, F.right_distrib]
      congr 1
      let ev : Nat → R | 0 => F.sub (F.sub (F.mul S S) (F.mul two (F.mul four uv2))) S | 1 => F.mul H H | _ => F.mul two d
      have h1 := rexpr_eq F ev (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 1) (.mul (.var 0) (.var 2))) rfl
      simpa [RExpr.eval, ev] using h1
    have hpot_inner : F.mul (F.sub (F.add
        (F.mul v2 (F.add (F.sub (F.mul two u2) m) (F.mul (F.sub v2 F.one) d)))
        (F.mul u2 (F.add (F.sub (F.mul two v2) m) (F.mul (F.sub u2 F.one) d))))
        (F.mul (F.mul four uv2) (F.add F.one d))) two =
        F.sub (F.add (F.mul (ofNat F 8) uv2) (F.mul (F.mul two d) (F.sub (F.sub (F.mul S S) (F.mul two uv2)) S)))
          (F.add (F.mul (F.mul two m) S) (F.mul (ofNat F 8) (F.mul uv2 (F.add F.one d)))) := by
      let ev : Nat → R | 0 => d | 1 => u2 | _ => v2
      have h1 := rexpr_eq F ev _ _ norm_wc_pot_inner
      simp only [RExpr.eval, ev, c1_eq, c2_eq, c4_eq, c8_eq] at h1
      exact h1
    have hcore_inner : F.add
        (F.sub (F.add (F.mul m m) (F.mul uv2 (F.mul two d)))
          (F.sub (F.mul (F.mul three uv2) (F.mul two d)) (F.mul m (F.sub (F.mul three S) F.one))))
        (F.sub (F.add (F.mul (ofNat F 8) uv2) (F.mul (F.mul two d) (F.sub (F.sub (F.mul S S) (F.mul two uv2)) S)))
          (F.add (F.mul (F.mul two m) S) (F.mul (ofNat F 8) (F.mul uv2 (F.add F.one d))))) =
        F.mul (F.sub (F.sub (F.mul S S) (F.mul two (F.mul four uv2))) S) (F.mul two d) := by
      let ev : Nat → R | 0 => d | 1 => S | _ => uv2
      have h1 := rexpr_eq F ev _ _ norm_wc_core_inner
      simp only [RExpr.eval, ev, c1_eq, c2_eq, c3_eq, c4_eq, c8_eq] at h1
      exact h1
    rw [F.right_distrib, F.sub_eq, F.right_distrib, F.neg_mul, hkin_2d, hibp_2d, hS''_d, hpot_2d, hpot_d, htarg_2d, ← F.sub_eq]
    rw [F.mul_assoc (F.mul H H) _ two, hpot_inner, ← hcore_inner]
    let ev : Nat → R
      | 0 => F.mul (F.mul H' H') S
      | 1 => F.mul (F.mul H H') S'
      | 2 => F.mul two d
      | 3 => F.mul H H
      | 4 => F.add (F.mul m m) (F.mul uv2 (F.mul two d))
      | 5 => F.sub (F.mul (F.mul three uv2) (F.mul two d)) (F.mul m (F.sub (F.mul three S) F.one))
      | 6 => F.sub (F.add (F.mul (ofNat F 8) uv2) (F.mul (F.mul two d) (F.sub (F.sub (F.mul S S) (F.mul two uv2)) S)))
               (F.add (F.mul (F.mul two m) S) (F.mul (ofNat F 8) (F.mul uv2 (F.add F.one d))))
      | _ => F.mul (F.mul S (F.mul H' H')) (F.mul two d)
    have hS_comm : F.mul (F.mul S (F.mul H' H')) (F.mul two d) = F.mul (F.mul (F.mul H' H') S) (F.mul two d) := by
      rw [F.mul_comm S (F.mul H' H')]
    rw [hS_comm]
    let el : RExpr := .add (.sub (.add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 5)))) (.mul (.var 3) (.var 6))
    let er : RExpr := .add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.add (.sub (.var 4) (.var 5)) (.var 6)))
    have h1 := rexpr_eq F ev el er rfl
    simp only [el, er, RExpr.eval, ev] at h1
    exact h1
  · apply eq_of_mul_nonzero F hS2
    rw [F.right_distrib, hp2S2, hh2S2, F.one_mul]
    let ev : Nat → R | 0 => u2 | _ => v2
    let el : RExpr := .add (.mul (.const 4) (.mul (.var 0) (.var 1))) (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
    let eS := RExpr.add (.var 0) (.var 1)
    have h1 := rexpr_eq F ev el (.mul eS eS) rfl
    simp only [el, eS, RExpr.eval, ev, c4_eq] at h1
    exact h1
  · apply eq_of_mul_nonzero F hdS2
    have hth_d : F.mul (F.mul (F.mul four S) (F.mul theta' theta')) (F.mul d (F.mul S S)) =
        F.mul (F.mul four d) (F.mul S (F.sub (F.mul S (F.add (F.mul u' u') (F.mul v' v')))
          (F.mul (F.add (F.mul u u') (F.mul v v')) (F.add (F.mul u u') (F.mul v v'))))) := by
      have hm1 : F.mul (F.mul (F.mul four S) (F.mul theta' theta')) (F.mul d (F.mul S S)) =
          F.mul (F.mul four d) (F.mul S (F.mul (F.mul S S) (F.mul theta' theta'))) := by
        let ev : Nat → R | 0 => S | 1 => d | 2 => theta' | _ => four
        have h1 := rexpr_eq F ev (.mul (.mul (.mul (.var 3) (.var 0)) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.var 0) (.var 0))))
          (.mul (.mul (.var 3) (.var 1)) (.mul (.var 0) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))))) rfl
        simpa [RExpr.eval, ev] using h1
      rw [hm1, h_th]
    have hSfi : F.mul (F.mul two d) (F.add (F.mul u' u') (F.mul v' v')) =
        F.add (F.mul m m) (F.mul uv2 (F.mul two d)) := by
      rw [F.mul_comm (F.mul two d) _, hfi_2d]
    have h4d_eq : F.mul (F.mul four d) (F.mul S (F.sub (F.mul S (F.add (F.mul u' u') (F.mul v' v')))
        (F.mul (F.add (F.mul u u') (F.mul v v')) (F.add (F.mul u u') (F.mul v v'))))) =
        F.sub (F.mul (F.mul two (F.mul S S)) (F.mul (F.mul two d) (F.add (F.mul u' u') (F.mul v' v'))))
          (F.mul (F.mul S' S') (F.mul d S)) := by
      have h1 : F.mul (F.mul four d) (F.mul S (F.mul S (F.add (F.mul u' u') (F.mul v' v')))) =
          F.mul (F.mul two (F.mul S S)) (F.mul (F.mul two d) (F.add (F.mul u' u') (F.mul v' v'))) := by
        let ev : Nat → R | 0 => d | 1 => S | _ => F.add (F.mul u' u') (F.mul v' v')
        have h1 := rexpr_eq F ev (.mul (.mul (.const 4) (.var 0)) (.mul (.var 1) (.mul (.var 1) (.var 2))))
          (.mul (.mul (.const 2) (.mul (.var 1) (.var 1))) (.mul (.mul (.const 2) (.var 0)) (.var 2))) rfl
        simpa [RExpr.eval, ev, c2_eq, c4_eq] using h1
      have h2p : F.mul (F.mul four d) (F.mul S (F.mul (F.add (F.mul u u') (F.mul v v')) (F.add (F.mul u u') (F.mul v v')))) =
          F.mul (F.mul S' S') (F.mul d S) := by
        let ev : Nat → R | 0 => d | 1 => S | _ => F.add (F.mul u u') (F.mul v v')
        have h1 := rexpr_eq F ev (.mul (.mul (.const 4) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 2))))
          (.mul (.mul (.mul (.const 2) (.var 2)) (.mul (.const 2) (.var 2))) (.mul (.var 0) (.var 1))) rfl
        simpa [RExpr.eval, ev, c2_eq, c4_eq] using h1
      rw [F.sub_eq, F.left_distrib, F.mul_neg, F.left_distrib, F.mul_neg, h1, h2p, ← F.sub_eq]
    have hqcore_clear : F.mul q_core (F.mul d (F.mul S S)) =
        F.add (F.sub (F.mul (F.mul two (F.mul S S)) (F.add (F.mul m m) (F.mul uv2 (F.mul two d))))
          (F.mul (F.mul S' S') (F.mul d S)))
          (F.sub (F.mul (F.sub (F.mul S S) (F.mul four uv2)) (F.mul d (F.mul S S)))
            (F.mul S (F.mul d (F.mul S S)))) := by
      have hS2m : F.mul (F.mul S S) (F.sub F.one (F.mul p p)) = F.sub (F.mul S S) (F.mul four uv2) := by
        rw [F.sub_eq, F.left_distrib, F.mul_one, F.mul_neg, hS2p2, ← F.sub_eq]
      dsimp [q_core]
      rw [F.sub_eq, F.right_distrib, F.neg_mul, F.right_distrib, hth_d, h4d_eq, hSfi, hS2m, F.add_assoc, ← F.sub_eq]
    have hqtarg_clear : F.mul q_target (F.mul d (F.mul S S)) =
        F.sub (F.sub (F.mul (F.mul two (F.mul m m)) (F.mul S S)) (F.mul (F.mul S m) (F.mul d (F.mul S S))))
          (F.mul (F.mul S' S') (F.mul d S)) := by
      dsimp [q_target]
      rw [F.sub_eq, F.right_distrib, F.neg_mul, F.sub_eq, F.right_distrib, F.neg_mul]
      have ht1 : F.mul (F.div (F.mul two (F.mul m m)) d) (F.mul d (F.mul S S)) =
          F.mul (F.mul two (F.mul m m)) (F.mul S S) := by
        rw [← F.mul_assoc, F.div_mul_cancel hd]
      have ht3 : F.mul (F.div (F.mul S' S') S) (F.mul d (F.mul S S)) =
          F.mul (F.mul S' S') (F.mul d S) := by
        let ev : Nat → R | 0 => F.div (F.mul S' S') S | 1 => d | _ => S
        calc F.mul (F.div (F.mul S' S') S) (F.mul d (F.mul S S))
            = F.mul (F.mul (F.div (F.mul S' S') S) S) (F.mul d S) := by
                have h1 := rexpr_eq F ev (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2))))
                  (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) rfl
                simpa [RExpr.eval, ev] using h1
          _ = F.mul (F.mul S' S') (F.mul d S) := by rw [F.div_mul_cancel hS]
      rw [ht1, ht3, ← F.sub_eq, ← F.sub_eq]
    rw [hqcore_clear, hqtarg_clear]
    let env_q : Nat → R | 0 => d | 1 => S | 2 => uv2 | _ => S'
    have h1 := rexpr_eq F env_q _ _ norm_wc_q
    simp only [RExpr.eval, env_q, c1_eq, c2_eq, c4_eq] at h1
    exact h1

theorem weak_coupling_limit_integral_neg {R : Type} (F : FieldOps R) (y : R) :
    let four := ofNat F 4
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
    F.lt defIntegral F.zero := by
  intro four eight nine forty integrand antiderivDeriv antiderivAt defIntegral
  have h4 : four ≠ F.zero := ofNat_succ_ne_zero F 3
  have h5 : ofNat F 5 ≠ F.zero := ofNat_succ_ne_zero F 4
  have h8 : eight ≠ F.zero := ofNat_succ_ne_zero F 7
  have h40 : forty ≠ F.zero := ofNat_succ_ne_zero F 39
  have h8_eq_2_4 : eight = F.mul (ofNat F 2) four := by
    have h := rexpr_eq F (fun _ => y) (.const 8) (.mul (.const 2) (.const 4)) rfl
    simp only [RExpr.eval, c2_eq, c4_eq, c8_eq] at h
    exact h
  have h40_eq_5_8 : forty = F.mul (ofNat F 5) eight := by
    have h := rexpr_eq F (fun _ => y) (.const 40) (.mul (.const 5) (.const 8)) rfl
    simp only [RExpr.eval, c5_eq, c8_eq, c40_eq] at h
    exact h
  have h40_eq_8_5 : forty = F.mul eight (ofNat F 5) := by
    rw [h40_eq_5_8, F.mul_comm]
  have hshift_div : ∀ a b d : R, d ≠ F.zero → F.mul (F.mul (F.div a d) b) d = F.mul a b := by
    intro a b d hd0
    rw [F.mul_assoc, F.mul_comm b d, ← F.mul_assoc (F.div a d) d b, F.div_mul_cancel hd0]
  let env : Nat → R := fun _ => y
  let ey : RExpr := .var 0
  have h1 : antiderivDeriv = integrand := by
    apply eq_of_mul_nonzero F h8
    have hlhs : F.mul antiderivDeriv eight =
        F.sub (F.mul (ofNat F 3) (F.mul y y)) (F.mul nine (F.mul (F.mul y y) (F.mul y y))) := by
      dsimp [antiderivDeriv]
      rw [F.sub_eq, F.right_distrib, F.neg_mul, hshift_div _ _ eight h8, hshift_div _ _ eight h8, ← F.sub_eq]
    have hrhs : F.mul integrand eight =
        F.mul (F.sub (F.mul nine (F.sub F.one (F.mul y y))) (F.mul (ofNat F 3) (ofNat F 2))) (F.mul y y) := by
      dsimp [integrand]
      rw [F.mul_assoc, F.mul_comm (F.mul y y) eight, ← F.mul_assoc (F.sub _ _) eight (F.mul y y),
          F.sub_eq, F.right_distrib, F.neg_mul, hshift_div _ _ eight h8]
      congr 1
      rw [h8_eq_2_4, F.mul_comm (ofNat F 2) four, ← F.mul_assoc (F.div (ofNat F 3) four) four (ofNat F 2),
          F.div_mul_cancel h4, ← F.sub_eq]
    rw [hlhs, hrhs]
    let el : RExpr := .sub (.mul (.const 3) (.mul ey ey)) (.mul (.const 9) (.mul (.mul ey ey) (.mul ey ey)))
    let er : RExpr := .mul (.sub (.mul (.const 9) (.sub (.const 1) (.mul ey ey))) (.mul (.const 3) (.const 2))) (.mul ey ey)
    have h := rexpr_eq F env el er rfl
    simp only [el, er, ey, RExpr.eval, c1_eq, c2_eq, c3_eq, c9_eq] at h
    exact h
  have h2 : defIntegral = F.neg (F.div F.one (ofNat F 5)) := by
    apply eq_of_mul_nonzero F h40
    have ha40 : ∀ z : R, F.mul (antiderivAt z) forty =
        F.sub (F.mul (ofNat F 5) (F.mul z (F.mul z z)))
          (F.mul nine (F.mul z (F.mul (F.mul z z) (F.mul z z)))) := by
      intro z
      dsimp [antiderivAt]
      have ht1 : F.mul (F.mul (F.div F.one eight) (F.mul z (F.mul z z))) forty =
          F.mul (ofNat F 5) (F.mul z (F.mul z z)) := by
        rw [F.mul_assoc, F.mul_comm (F.mul z (F.mul z z)) forty, ← F.mul_assoc (F.div F.one eight) forty _,
            h40_eq_8_5, ← F.mul_assoc (F.div F.one eight) eight (ofNat F 5), F.div_mul_cancel h8, F.one_mul]
      rw [F.sub_eq, F.right_distrib, F.neg_mul, hshift_div _ _ forty h40, ht1, ← F.sub_eq]
    have hrhs2 : F.mul (F.neg (F.div F.one (ofNat F 5))) forty = F.neg eight := by
      rw [F.neg_mul, h40_eq_5_8, ← F.mul_assoc (F.div F.one (ofNat F 5)) (ofNat F 5) eight,
          F.div_mul_cancel h5, F.one_mul]
    dsimp [defIntegral]
    rw [F.sub_eq, F.right_distrib, F.neg_mul, ← F.sub_eq, ha40 F.one, ha40 (F.neg F.one), hrhs2]
    let el : RExpr := .sub
      (.sub (.mul (.const 5) (.mul (.const 1) (.mul (.const 1) (.const 1))))
        (.mul (.const 9) (.mul (.const 1) (.mul (.mul (.const 1) (.const 1)) (.mul (.const 1) (.const 1))))))
      (.sub (.mul (.const 5) (.mul (.neg (.const 1)) (.mul (.neg (.const 1)) (.neg (.const 1)))))
        (.mul (.const 9) (.mul (.neg (.const 1)) (.mul (.mul (.neg (.const 1)) (.neg (.const 1))) (.mul (.neg (.const 1)) (.neg (.const 1)))))))
    have h := rexpr_eq F env el (.neg (.const 8)) rfl
    simp only [el, RExpr.eval, c1_eq, c5_eq, c8_eq, c9_eq] at h
    exact h
  have h3 : F.lt defIntegral F.zero := by
    rw [h2]
    exact F.lt_neg_of_pos (F.div_pos F.zero_lt_one (ofNat_pos F 4))
  exact ⟨h1, h2, h3⟩

end BecDomainWall
