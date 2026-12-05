import Typed138

namespace Green17Prefix138
open Green17Prefix204
open Std.Sat

def updateLits (i k : Nat) : List (CNF.Clause Nat) :=
  let a := prefixId i (k+1)
  let b := prefixId i k
  let x := redId i
  let y := prefixId (i+1) (k+1)
  [[(a,false),(y,true)],[(b,false),(x,false),(y,true)],
   [(y,false),(a,true),(b,true)],[(y,false),(a,true),(x,true)]]

private theorem updateGood (i k : Nat) (hk : k<11) (c : CNF.Clause Nat)
    (mem : c ∈ updateLits i k) (f : Nat → Bool) (_ : LocalModel f) :
    c.eval (assignment f) = true := by
  have u : k<12 := by omega
  have v : k+1<12 := by omega
  have eqn := threshold_step f i k
  simp only [updateLits,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;>
    simp only [CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_false,red_value,
      prefix_value _ _ _ u,prefix_value _ _ _ v] <;>
    cases a : threshold f i (k+1) <;> cases b : threshold f i k <;> cases x : f i <;>
    simp_all

def changes (i : Nat) (k : Fin 11) : List CheckedClause :=
  (updateLits i k.val).attach.map fun c => ⟨c.val,updateGood i k.val k.isLt c.val c.property⟩


def blocked (v : Nat → Bool) : CNF.Clause Nat → Prop
  | [] => False
  | (i,b)::xs => v i=(!b) → blocked v xs

theorem blocked_of_eval (v : Nat → Bool) (c : CNF.Clause Nat) (sat : c.eval v=true) :
    blocked v c := by
  induction c with
  | nil => simp [CNF.Clause.eval] at sat
  | cons p xs ih =>
    obtain ⟨i,b⟩ := p
    intro bad
    apply ih
    cases b <;> simpa [CNF.Clause.eval,bad] using sat

#print axioms blocked_of_eval
end Green17Prefix138
