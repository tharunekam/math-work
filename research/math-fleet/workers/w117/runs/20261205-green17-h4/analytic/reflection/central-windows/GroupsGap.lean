import GroupsBridge

/-! An original counterexample contains an arithmetic 17-progression all of whose red hits are unpaired representatives of a specified reflection obstruction. -/
namespace Green17Mirror280.Groups
open Green17Mirror280 Green17Mirror280.Single Green17Dyadic

def intersect (pairs : Nat) (f : Nat → Bool) (n : Nat) : Bool :=
  if n<278 ∧ pairs.testBit (min n (277-n))=true then f n && f (277-n) else f n

theorem group_gap {pairs : Nat} {ends : Bool} (check : (original pairs ends).Unsat)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : ends=true → bit r 276=false ∧ bit r 277=false) (bad : ¬Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ (∃ j : Fin 17, bit r (a+j.val*d)=true) ∧
      ∀ j : Fin 17, bit r (a+j.val*d)=true →
        pairs.testBit (min (a+j.val*d) (277-(a+j.val*d)))=true ∧ bit r (277-(a+j.val*d))=false := by
  classical
  let f := extend (bit r) true
  let q := intersect pairs f
  have subset (n : Nat) (on : q n=true) : f n=true := by
    unfold q intersect at on
    split at on
    · exact (Bool.and_eq_true_iff.mp on).1
    · exact on
  have red : NoAP 279 2 f true := by
    apply extend_safe 2 (bit r) true true (fun a d hd lim => hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim)
    right; rintro ⟨d,hd,lim,mono⟩
    exact bad ⟨⟨d,by omega⟩,hd,fun i => mono i.val i.isLt⟩
  have stillRed : NoAP 279 2 q true := by
    intro a d dp fit all
    exact red a d dp fit (fun j => subset _ (all j))
  have same : q ∘ label pairs=q := by
    funext n
    change q (if 139≤n ∧ n<278 ∧ pairs.testBit (277-n)=true then 277-n else n)=q n
    split
    · rename_i h
      have back : 277-(277-n)=n := by omega
      have small : 277-n≤n := by omega
      simp [q,intersect,h.2.1,show 277-n<278 by omega,back,
        Nat.min_eq_left small,Nat.min_eq_right small,h.2.2,Bool.and_comm]
    · rfl
  have blueGap : ¬NoAP 279 16 q false := by
    intro blue
    have g := Central.good279 q stillRed blue
    have atEnd : q 278=true := by simp [q,intersect,f,extend]
    have base : ((all279.relabel (label pairs)).add [(278,true)]).eval q=true := by
      simp [Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,same,g,Std.Sat.CNF.Clause.eval,atEnd]
    have ok : (original pairs ends).eval q=true := by
      cases ends with
      | false => simpa [original] using base
      | true =>
        obtain ⟨p,s⟩ := last rfl
        have a0 : q 276=false := by simp [q,intersect,f,extend,p]
        have a1 : q 277=false := by simp [q,intersect,f,extend,s]
        simp [original,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,same,g,Std.Sat.CNF.Clause.eval,a0,a1,atEnd]
    exact Bool.noConfusion ((check _).symm.trans ok)
  unfold NoAP at blueGap
  push_neg at blueGap
  obtain ⟨a,d,dp,fit,mono⟩ := blueGap
  have fit' : a+16*d<278 := by
    by_contra h
    have eq : a+16*d=278 := by omega
    have badLast := mono (⟨16,by decide⟩ : Fin 17)
    change q (a+16*d)=false at badLast
    simpa [eq,q,intersect,f,extend] using badLast
  have hasRed : ∃ j : Fin 17, bit r (a+j.val*d)=true := by
    by_contra none
    apply hb ⟨a,by omega⟩ ⟨d,by omega⟩ dp fit'
    intro j
    apply Bool.eq_false_iff.mpr
    intro h
    exact none ⟨j,h⟩
  refine ⟨a,d,dp,fit',hasRed,?_⟩
  intro j hit
  let n:=a+j.val*d
  have bound : j.val*d≤16*d := Nat.mul_le_mul_right d (by have := j.isLt;omega)
  have hn : n<278 := by dsimp [n];omega
  have rq : q n=false := mono j
  have rn : f n=true := by simpa [f,extend,n,show a+j.val*d≠278 by omega] using hit
  by_cases core : n<278 ∧ pairs.testBit (min n (277-n))=true
  · have other : f (277-n)=false := by simpa [q,intersect,core,rn] using rq
    exact ⟨core.2,by simpa [f,extend,show 277-n≠278 by omega,n] using other⟩
  · simp [q,intersect,core,rn] at rq

#print axioms group_gap
end Green17Mirror280.Groups
