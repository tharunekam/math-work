import GroupsSource
import CentralBridge

/-! A disjoint family of proved reflection obstructions forces one distinct mismatched mirror pair in every member. -/
namespace Green17Mirror280.Groups
open Green17Mirror280 Green17Mirror280.Single Green17Dyadic

private theorem folded_eval (b : Std.Sat.CNF Nat) (f : Nat → Bool) (ys : List Nat)
    (base : b.eval f=true) (blue : ∀ y∈ys, f y=false) :
    (ys.foldl (fun (g : Std.Sat.CNF Nat) n=>g.add [(n,false)]) b).eval f=true := by
  induction ys generalizing b with
  | nil => exact base
  | cons a xs ih =>
    apply ih
    · simp [Std.Sat.CNF.eval_add,Std.Sat.CNF.Clause.eval,base,blue a (by simp)]
    · intro y hy;exact blue y (by simp [hy])

private theorem choose_red {b : Std.Sat.CNF Nat} {f : Nat → Bool} (base : b.eval f=true)
    (xs prev : List Nat) (off : ∀ n∈prev, f n=false) (hit : ∃n∈xs,f n=true)
    (cover : covering b prev xs) : False := by
  induction xs generalizing prev with
  | nil => simpa using hit
  | cons x ys ih =>
    obtain ⟨first,more⟩ := cover
    by_cases on : f x=true
    · have value : (condition b prev x).eval f=true := by
        simp [condition,Std.Sat.CNF.eval_add,Std.Sat.CNF.Clause.eval,folded_eval b f prev base off,on]
      exact Bool.noConfusion ((first f).symm.trans value)
    · apply ih (prev++[x]) _ _ more
      · intro v hv
        rcases List.mem_append.mp hv with old|self
        · exact off _ old
        · have : v=x := by simpa using self
          simpa [this] using (Bool.eq_false_iff.mpr on)
      · obtain ⟨y,hy,red⟩ := hit
        refine ⟨y,?_,red⟩
        rcases List.mem_cons.mp hy with self|inside
        · exact False.elim (on (by simpa [self] using red))
        · exact inside

theorem all_by_cover (base : Std.Sat.CNF Nat) (xs : List Nat)
    (positive : ∀f, base.eval f=true → ∃i∈xs,f i=true)
    (cert : covering base [] xs) : base.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro val
  exact choose_red val xs [] (by simp) (positive f val) cert


theorem positive_by_row (pairs id : Nat) (row : List (Nat × Bool)) (xs : List Nat)
    (present : all279.clauses[id]?=some row)
    (project : row.all (fun l => decide (l.2=true ∧ label pairs l.1∈xs))=true)
    (f : Nat → Bool) (ok : (original pairs false).eval f=true) : ∃i∈xs,f i=true := by
  have holds : all279.eval (f ∘ label pairs)=true := by
    simp [original,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,Bool.and_eq_true] at ok
    tauto
  have sat := (Array.all_eq_true_iff_forall_mem.mp holds) row (Array.mem_of_getElem? present)
  obtain ⟨l,mem,value⟩ := List.any_eq_true.mp sat
  have h : l.2=true ∧ label pairs l.1∈xs := of_decide_eq_true (List.all_eq_true.mp project l mem)
  exact ⟨label pairs l.1,h.2,(beq_iff_eq.mp value).trans h.1⟩

theorem group_mismatch {pairs : Nat} {ends : Bool} (check : (original pairs ends).Unsat)
    (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (last : ends=true → bit r 276=false ∧ bit r 277=false) (bad : ¬Conclusion r) :
    ∃ i : Fin 139, pairs.testBit i.val=true ∧ bit r i.val≠bit r (277-i.val) := by
  classical
  by_contra none
  let f := extend (bit r) true
  have agree : f ∘ label pairs=f := by
    funext n
    change f (if 139≤n ∧ n<278 ∧ pairs.testBit (277-n)=true then 277-n else n)=f n
    split
    · rename_i h
      have lt : 277-n<139 := by omega
      have eq : bit r (277-n)=bit r (277-(277-n)) := by
        by_contra different
        exact none ⟨⟨277-n,lt⟩,h.2.2,different⟩
      simpa [f,extend,show 277-(277-n)=n by omega,show 277-n≠278 by omega,show n≠278 by omega] using eq
    · rfl
  have red : NoAP 279 2 f true := by
    apply extend_safe 2 (bit r) true true (fun a d hd lim => hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim)
    right
    rintro ⟨d,hd,lim,mono⟩
    exact bad ⟨⟨d,by omega⟩,hd,fun i => mono i.val i.isLt⟩
  have blue : NoAP 279 16 f false :=
    extend_safe 16 (bit r) false true (fun a d hd lim => hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd lim) (Or.inl (by decide))
  have g := Central.good279 f red blue
  have atEnd : f 278=true := by simp [f,extend]
  have value : (original pairs ends).eval f=true := by
    cases ends with
    | false => simp [original,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,Std.Sat.CNF.Clause.eval,agree,g,atEnd]
    | true =>
      obtain ⟨p,q⟩ := last rfl
      have a0 : f 276=false := by simpa [f,extend] using p
      have a1 : f 277=false := by simpa [f,extend] using q
      simp [original,Std.Sat.CNF.eval_add,Std.Sat.CNF.eval_relabel,Std.Sat.CNF.Clause.eval,agree,g,atEnd,a0,a1]
  exact Bool.noConfusion ((check _).symm.trans value)

#print axioms all_by_cover
#print axioms group_mismatch
end Green17Mirror280.Groups
