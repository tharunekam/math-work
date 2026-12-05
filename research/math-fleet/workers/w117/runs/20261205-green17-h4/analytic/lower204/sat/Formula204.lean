import TypedClauses

namespace Green17Prefix204
open Std.Sat

def updateLits (i k : Nat) : List (CNF.Clause Nat) :=
  let a := prefixId i (k+1)
  let b := prefixId i k
  let x := redId i
  let y := prefixId (i+1) (k+1)
  [[(a,false),(y,true)],[(b,false),(x,false),(y,true)],
   [(y,false),(a,true),(b,true)],[(y,false),(a,true),(x,true)]]

private theorem updateGood (i k : Nat) (hk : k<17) (c : CNF.Clause Nat)
    (mem : c ∈ updateLits i k) (f : Nat → Bool) (_ : LocalModel f) :
    c.eval (assignment f) = true := by
  have u : k<18 := by omega
  have v : k+1<18 := by omega
  have eqn := threshold_step f i k
  simp only [updateLits,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp only [CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_false,red_value,
      prefix_value _ _ _ u,prefix_value _ _ _ v] <;>
    cases a : threshold f i (k+1) <;> cases b : threshold f i k <;> cases x : f i <;>
    simp_all

def changes (i : Nat) (k : Fin 17) : List CheckedClause :=
  (updateLits i k.val).attach.map fun c => ⟨c.val,updateGood i k.val k.isLt c.val c.property⟩

def allClauses : List CheckedClause :=
  let starts := List.range 204
  let slots := List.finRange 17
  let red := starts.flatMap fun d => starts.flatMap fun a =>
    if h : 0<d ∧ a+2*d<204 then [redClause a d h.1 h.2] else []
  let blue := starts.flatMap fun d => starts.flatMap fun a =>
    if h : 0<d ∧ a+16*d<204 then [blueClause a d h.1 h.2] else []
  let basic := (List.range 205).flatMap fun i =>
    zeroClause i :: slots.flatMap fun k =>
      (if h : i<k.val+1 then [rangeClause i (k.val+1) h (by have := k.isLt; omega)] else []) ++
      [monotoneClause i k.val k.isLt]
  let recs := starts.flatMap fun i => slots.flatMap (changes i)
  let windows := (List.finRange 188).flatMap fun s =>
    slots.map fun k => rowCountClause s.val k.val (by have := s.isLt; omega) k.isLt
  red ++ blue ++ basic ++ recs ++ [capClause] ++ windows

def formula : CNF Nat := ⟨(allClauses.map CheckedClause.clause).toArray⟩

theorem model_satisfies (f : Nat → Bool) (m : LocalModel f) : formula.Sat (assignment f) := by
  change (allClauses.map CheckedClause.clause).toArray.all (fun c => c.eval (assignment f)) = true
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  have mem : c ∈ allClauses.map CheckedClause.clause := by simpa using hc
  obtain ⟨checked,_,rfl⟩ := List.mem_map.mp mem
  exact checked.sound f m

theorem excludes_sparse (checked : formula.Unsat) (f : Nat → Bool) (m : LocalModel f) : False := by
  have one := model_satisfies f m
  have zero := checked (assignment f)
  change formula.eval (assignment f) = true at one
  rw [one] at zero
  contradiction

#print axioms model_satisfies
#print axioms excludes_sparse
end Green17Prefix204
