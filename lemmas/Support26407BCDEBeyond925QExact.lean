prelude
import Support26407BCDEBeyond925QThirdConsequences

namespace Support26407BCDEBeyond925QExact
open Support26407PredecessorForcing Support26407BCDEBeyond925QThirdConsequences

private def combined (x y : Nat × Nat) := (extension x ++ extension y).eraseDups

/-- Every union of two distinct classified chains has Euler product strictly above two. -/
private theorem bounds {x y : Nat × Nat} (hx : x ∈ pairs) (hy : y ∈ pairs) :
    x = y ∨ ((combined x y).Nodup ∧
      2 * (combined x y).prod < Repeated41TailEulerOvershoot.numerator (combined x y)) := by
  have table : pairs.all (fun a => pairs.all (fun b => decide
      (a = b ∨ ((combined a b).Nodup ∧ 2 * (combined a b).prod <
        Repeated41TailEulerOvershoot.numerator (combined a b))))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ hx) _ hy)

/-- Exactly one of the five paired chains extends the 34-prime core on the Q arm. -/
theorem unique_chain {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (a : 137437872127 ∈ V) :
    ∃ z ∈ pairs, extension z ⊆ V ∧ ∀ t ∈ pairs, extension t ⊆ V → t = z := by
  obtain ⟨z,hz,sub⟩ := chain h known a
  refine ⟨z,hz,sub,?_⟩
  intro t ht included
  rcases bounds ht hz with identical | over
  · exact identical
  · apply False.elim
    have floorPos : 0 < Support26407PackingMass.exceptionalFloor := by decide +kernel
    apply Repeated41TailEulerOvershoot.excess (Nat.lt_of_lt_of_le floorPos h.binaryFloor)
      (Nat.lt_of_lt_of_le floorPos h.otherFloor) V (combined t z)
      (fun p hp => Nat.lt_trans Nat.zero_lt_one (h.ordinary p hp).1.1) over.1 _ over.2 h.balance
    intro p hp
    rcases List.mem_append.mp (List.mem_eraseDups.mp hp) with left | right
    · exact included left
    · exact sub right

#print axioms unique_chain
end Support26407BCDEBeyond925QExact
