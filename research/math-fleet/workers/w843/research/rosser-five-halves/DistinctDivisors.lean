import RetainedDivisors

namespace Fleet687.Rosser

variable {ι : Type*}

theorem retained_only_input (stop : Bool) (gate : Gate) (charge : ι→Nat)
    (ps : List ι) (parity : Bool) (cost : Nat) {term : List ι}
    (inTerms : term ∈ retained stop gate charge ps parity cost)
    {x : ι} (inTerm : x∈term) : x∈ps := by
  induction ps generalizing term parity cost with
  | nil =>
    have empty : term=[] := by simpa [retained] using inTerms
    simpa [empty] using inTerm
  | cons p rest ih =>
    rw [retained,List.mem_append] at inTerms
    rcases inTerms with skipped | taken
    · exact List.mem_cons_of_mem _ (ih parity cost skipped inTerm)
    · by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · simp [cut] at taken
      · simp only [if_neg cut,List.mem_map] at taken
        obtain ⟨tail,member,rfl⟩ := taken
        rcases List.mem_cons.mp inTerm with eq | inTail
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ (ih (!parity) (cost+charge p) member inTail)

theorem retained_unique (stop : Bool) (gate : Gate) (charge : ι→Nat)
    (ps : List ι) (distinct : ps.Nodup) (parity : Bool) (cost : Nat) :
    (retained stop gate charge ps parity cost).Nodup := by
  induction ps generalizing parity cost with
  | nil => simp [retained]
  | cons p rest ih =>
    obtain ⟨fresh,pairwise⟩ := List.nodup_cons.mp distinct
    have skip := ih pairwise parity cost
    have take := ih pairwise (!parity) (cost+charge p)
    rw [retained]
    by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
    · simpa [cut] using skip
    · rw [if_neg cut,List.nodup_append]
      refine ⟨skip,take.map_on (fun a _ b _ eq => (List.cons.inj eq).2),?_⟩
      intro term hs other ht equal
      subst other
      obtain ⟨tail,_,rfl⟩ := List.mem_map.mp ht
      exact fresh (retained_only_input stop gate charge rest parity cost hs (List.mem_cons_self ..))

end Fleet687.Rosser

#print axioms Fleet687.Rosser.retained_only_input
#print axioms Fleet687.Rosser.retained_unique
