import PackedRup
namespace Green17PackedRup

def step (db : Nat → Nat) (hints : Nat → List Nat) (i : Nat) : Bool :=
  (hints i).all (fun h => decide (h<i)) && run (db i) ((hints i).map db)

theorem through (db : Nat → Nat) (hints : Nat → List Nat) (start last : Nat)
    (v : Nat → Bool) (opp : ∀ j, v j=true → v (opposite j)=false)
    (base : ∀ i, i<start → Satisfied v (db i))
    (checks : ∀ i, start≤i → i≤last → step db hints i=true) :
    ∀ i, i≤last → Satisfied v (db i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro upper
    by_cases orig : i<start
    · exact base i orig
    · have result := checks i (by omega) upper
      rw [step,Bool.and_eq_true] at result
      apply justified v opp _ _ _ result.2
      intro c hc
      obtain ⟨h,hmem,rfl⟩ := List.mem_map.mp hc
      have before := List.all_eq_true.mp result.1 h hmem
      have lt : h<i := of_decide_eq_true before
      exact ih h lt (by omega)

#print axioms through
end Green17PackedRup
