import StaticRup

namespace Green17StaticRup

theorem through (db : Nat → Clause) (hints : Nat → List Nat) (first last : Nat)
    (f : Nat → Bool) (base : ∀ i, i<first → (db i).eval f=true)
    (steps : ∀ i, first≤i → i≤last → verifiedStep db hints i=true) :
    ∀ i, i≤last → (db i).eval f=true := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro le
    by_cases original : i<first
    · exact base i original
    · have checked := steps i (by omega) le
      rw [verifiedStep,Bool.and_eq_true] at checked
      apply justified f _ _ _ checked.2
      intro c hc
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
      have small := List.all_eq_true.mp checked.1 j hj
      have lt : j<i := of_decide_eq_true small
      exact ih j lt (by omega)

def decode (row : List Int) : Clause :=
  row.map (fun lit => (lit.natAbs-1,decide (0<lit)))

#print axioms through
end Green17StaticRup
