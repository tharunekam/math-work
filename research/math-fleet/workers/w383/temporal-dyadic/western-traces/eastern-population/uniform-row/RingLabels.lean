prelude
import RingCompletions

namespace Rule30RingCount

/-- An initial ring is read westward, starting with its distinguished
site. For a white center, the last black in this list is the first
eastern black in physical coordinates. -/
def encode (d : Nat) (w:List Bool) := false :: (w ++ true :: List.replicate (d-1) false)

/-- The ordinary first-black decomposition in eastern reading order. -/
def scan : List Bool → Option (Nat×List Bool)
  | [] => none
  | true::w => some (0,w.reverse)
  | false::w => (scan w).map (fun p=>(p.1+1,p.2))

private theorem prepend_zero (n:Nat) (w:List Bool) :
    scan (List.replicate n false ++ true::w)=some (n,w.reverse) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (scan (List.replicate n false ++ true::w)).map _=_
    rw [ih];rfl

theorem decode_encode (d : Nat) (w:List Bool) (_pos:0<d) :
    scan (encode d w).tail.reverse=some (d-1,w) := by
  simp [encode,List.reverse_append,prepend_zero]

private theorem east_cases (q:List Bool) :
    q=List.replicate q.length false ∨
      ∃j w,q=List.replicate j false ++ true::w := by
  induction q with
  | nil => exact Or.inl rfl
  | cons b q ih =>
    cases b with
    | true => exact Or.inr ⟨0,q,rfl⟩
    | false =>
      rcases ih with e|⟨j,w,e⟩
      · apply Or.inl
        rw [List.length_cons,List.replicate_succ,e]
        simp
      · exact Or.inr ⟨j+1,w,by rw [List.replicate_succ,e];rfl⟩

/-- Every labeled white-center ring word is either the zero word or is
uniquely encoded by its positive eastern black distance and free tail. -/
theorem exhaustive (q:List Bool) :
    false::q=List.replicate (q.length+1) false ∨
      ∃d w,0<d ∧ d<q.length+1 ∧ w.length=q.length+1-d-1 ∧ false::q=encode d w := by
  rcases east_cases q.reverse with all_|⟨j,w,e⟩
  · have rev:=congrArg List.reverse all_
    have q0:q=List.replicate q.length false := by simpa using rev
    apply Or.inl
    rw [List.replicate_succ]
    exact congrArg (List.cons false) q0
  · have len:=congrArg List.length e
    simp at len
    have rev:=congrArg List.reverse e
    have rq:q=w.reverse ++ true::List.replicate j false := by
      simpa [List.reverse_append,List.append_assoc] using rev
    refine Or.inr ⟨j+1,w.reverse,by omega,by omega,by simp;omega,?_⟩
    simp [encode,rq]

theorem unique_code (d e:Nat) (u v:List Bool) (dp:0<d) (ep:0<e)
    (same:encode d u=encode e v) : d=e ∧ u=v := by
  have eq:=congrArg (fun w:List Bool=>scan w.tail.reverse) same
  change scan (encode d u).tail.reverse=scan (encode e v).tail.reverse at eq
  rw [decode_encode d u dp,decode_encode e v ep] at eq
  have pair:(d-1,u)=(e-1,v) := Option.some.inj eq
  have a:=congrArg Prod.fst pair
  have b:=congrArg Prod.snd pair
  change d-1=e-1 at a
  exact ⟨by omega,b⟩

end Rule30RingCount
#print axioms Rule30RingCount.decode_encode
#print axioms Rule30RingCount.exhaustive
#print axioms Rule30RingCount.unique_code
