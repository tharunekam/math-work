import CentralSource
import CanonicalMirror280

/-! A certificate for the folded central interval localizes an actual mirror discrepancy of every original counterexample. -/
namespace Green17Mirror280.Central
open Green17Mirror280 Green17Mirror280.Single Green17Dyadic

private theorem good279 (f : Nat → Bool) (red : NoAP 279 2 f true) (blue : NoAP 279 16 f false) :
    all279.eval f=true := by
  have block (m : Nat) (p : Bool) (free : NoAP 279 m f (!p))
      {c : List (Nat × Bool)} (hc : c∈family279 m p) : c.any (fun l => f l.1==l.2)=true := by
    obtain ⟨k,_,row⟩ := List.mem_flatMap.mp hc
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp row
    have lim := List.mem_range.mp am
    obtain ⟨t,ht⟩ := Classical.not_forall.mp (free a (k+1) (by omega) (by omega))
    have hit : f (a+t.val*(k+1))=p := by cases p <;> cases e : f (a+t.val*(k+1)) <;> simp_all
    exact List.any_eq_true.mpr ⟨(_,p),List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩,by simp [hit]⟩
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hm
  change c ∈ (family279 2 false ++ family279 16 true).toArray at hm
  have h : c∈family279 2 false ++ family279 16 true := by simpa using hm
  rcases List.mem_append.mp h with l|r
  · exact block 2 false red l
  · exact block 16 true blue r


private def middleRow : List (Nat × Bool) := (List.range 17).map (fun j => (130+j,true))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem middlePresent : all279.clauses[19451]?=some middleRow := by decide +kernel

theorem nine_exhaust {t : Nat} (ht : t≤130) (ends : Bool)
    (nine : ∀ i : Fin 9, (centralCase t ends i).Unsat) : (original t ends).Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro model
  have physical : all279.eval (f ∘ label t)=true := by
    cases ends <;> simp [original,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,
      Bool.and_eq_true] at model <;> tauto
  have hrow := (Array.all_eq_true_iff_forall_mem.mp physical) middleRow (Array.mem_of_getElem? middlePresent)
  obtain ⟨l,mem,hit⟩ := List.any_eq_true.mp hrow
  obtain ⟨j,jr,rfl⟩ := List.mem_map.mp (show l∈(List.range 17).map (fun i=>(130+i,true)) from mem)
  have jl := List.mem_range.mp jr
  let n := label t (130+j)
  have low : 130≤n := by dsimp [n,label];split <;> omega
  have high : n≤138 := by dsimp [n,label];split <;> omega
  let i : Fin 9 := ⟨n-130,by omega⟩
  have ni : 130+i.val=n := by dsimp [i];omega
  have hit' : f n=true := by simpa [n,Function.comp_apply] using hit
  have holds : (centralCase t ends i).eval f=true := by
    simp [centralCase,Std.Sat.CNF.eval_add,model,Std.Sat.CNF.Clause.eval,ni,hit']
  exact Bool.noConfusion ((nine i f).symm.trans holds)

theorem localize {t : Nat} {ends : Bool} (check : (original t ends).Unsat)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : ends=true → bit r 276=false ∧ bit r 277=false) (bad : ¬Conclusion r) :
    ∃ i : Fin 139, t≤i.val ∧ bit r i.val≠bit r (277-i.val) := by
  classical
  by_contra noGap
  let f := extend (bit r) true
  have same : f ∘ label t = f := by
    funext n
    change f (if 139≤n ∧ n<278 ∧ t≤277-n then 277-n else n) = f n
    split
    · rename_i cond
      have lt : 277-n<139 := by omega
      have eq : bit r (277-n)=bit r (277-(277-n)) := by
        by_contra different
        exact noGap ⟨⟨277-n,lt⟩,cond.2.2,different⟩
      simpa [f,extend,show 277-(277-n)=n by omega,
        show 277-n≠278 by omega,show n≠278 by omega] using eq
    · rfl
  have red : NoAP 279 2 f true := by
    apply extend_safe 2 (bit r) true true (fun a d hd lim => hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim)
    right
    rintro ⟨d,hd,lim,mono⟩
    exact bad ⟨⟨d,by omega⟩,hd,fun i => mono i.val i.isLt⟩
  have blue : NoAP 279 16 f false :=
    extend_safe 16 (bit r) false true (fun a d hd lim => hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim) (Or.inl (by decide))
  have g := good279 f red blue
  have base : ((all279.relabel (label t)).add [(278,true)]).eval f=true := by
    simp [Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,same,g,Std.Sat.CNF.Clause.eval,f,extend]
  have ok : (original t ends).eval f=true := by
    cases ends with
    | false => simpa [original] using base
    | true =>
      obtain ⟨p,q⟩ := last rfl
      simp only [original,if_true,Std.Sat.CNF.eval_add]
      simp [Std.Sat.CNF.eval_relabel,Std.Sat.CNF.Clause.eval,same,g,f,extend,p,q]
  exact Bool.noConfusion ((check _).symm.trans ok)

/-- Replace the two colors of each central mirror pair by their Boolean conjunction. -/
def intersection (t : Nat) (f : Nat → Bool) (n : Nat) : Bool :=
  if t≤n ∧ n<278 ∧ t≤277-n then f n && f (277-n) else f n

theorem central_gap {t : Nat} {ends : Bool} (check : (original t ends).Unsat)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : ends=true → bit r 276=false ∧ bit r 277=false) (bad : ¬Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ (∃ j : Fin 17, bit r (a+j.val*d)=true) ∧
      ∀ j : Fin 17, bit r (a+j.val*d)=true →
        t≤a+j.val*d ∧ t≤277-(a+j.val*d) ∧ bit r (277-(a+j.val*d))=false := by
  classical
  let f := extend (bit r) true
  let q := intersection t f
  have subset (n : Nat) (on : q n=true) : f n=true := by
    unfold q intersection at on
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
  have same : q ∘ label t=q := by
    funext n
    change q (if 139≤n ∧ n<278 ∧ t≤277-n then 277-n else n)=q n
    split
    · rename_i cond
      have back : 277-(277-n)=n := by omega
      have tn : t≤n := by omega
      simp [q,intersection,cond.2.2,cond.2.1,tn,back,show 277-n<278 by omega,Bool.and_comm]
    · rfl
  have blueGap : ¬NoAP 279 16 q false := by
    intro blue
    have g := good279 q stillRed blue
    have atEnd : q 278=true := by simp [q,intersection,f,extend]
    have base : ((all279.relabel (label t)).add [(278,true)]).eval q=true := by
      simp [Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,same,g,Std.Sat.CNF.Clause.eval,atEnd]
    have ok : (original t ends).eval q=true := by
      cases ends with
      | false => simpa [original] using base
      | true =>
        obtain ⟨p,s⟩ := last rfl
        have a0 : q 276=false := by simp [q,intersection,f,extend,p]
        have a1 : q 277=false := by simp [q,intersection,f,extend,s]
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
    simpa [eq,q,intersection,f,extend] using badLast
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
  by_cases core : t≤n ∧ n<278 ∧ t≤277-n
  · have other : f (277-n)=false := by simpa [q,intersection,core,rn] using rq
    exact ⟨core.1,core.2.2,by simpa [f,extend,show 277-n≠278 by omega,n] using other⟩
  · simp [q,intersection,core,rn] at rq

#print axioms central_gap

#print axioms nine_exhaust
#print axioms localize
end Green17Mirror280.Central
