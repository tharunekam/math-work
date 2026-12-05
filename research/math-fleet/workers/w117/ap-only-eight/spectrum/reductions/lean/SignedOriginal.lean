import OriginalBridge
import SignedReplay

namespace W117SignedReplay
open GreenHitting

theorem originalGuard {reds blues : List Nat}
    (domain : ∀ x ∈ reds ++ blues, x < 278)
    (excluded : ∀ {g : Nat → Bool}, NoTriple g → HasEdges g → initial.OK g →
      (∀ x ∈ reds, g x = true) → (∀ x ∈ blues, g x = false) → False)
    (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False := by
  apply excluded (noTriple_of_cnf hf) (edges_of_cnf hf) (initial_of_cnf hf)
  · intro x hx
    simpa only [extend, if_pos (domain x (List.mem_append.mpr (.inl hx)))] using hr x hx
  · intro x hx
    simpa only [extend, if_pos (domain x (List.mem_append.mpr (.inr hx)))] using hb x hx

end W117SignedReplay
#print axioms W117SignedReplay.originalGuard
