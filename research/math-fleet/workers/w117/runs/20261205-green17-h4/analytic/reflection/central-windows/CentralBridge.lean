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

#print axioms localize
end Green17Mirror280.Central
