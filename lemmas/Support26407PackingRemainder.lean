prelude
import Init.Data.List.Perm
import Init.Data.List.Erase
import Init.Data.List.Pairwise
import Init.NotationExtra

namespace Support26407PackingPhysical
/-- Remove the listed core entries once, in the recorded order. -/
def remainder (V : List Nat) : List Nat → List Nat
  | [] => V
  | k :: ks => remainder (V.erase k) ks

theorem split (V K : List Nat) (nd : K.Nodup) (inc : K ⊆ V) :
    V.Perm (K ++ remainder V K) := by
  induction K generalizing V with
  | nil => exact List.Perm.refl _
  | cons k ks ih =>
    have hx : k ∈ V := inc (List.mem_cons_self ..)
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have sub : ks ⊆ V.erase k := by
      intro t ht
      have ne : t ≠ k := fun h => fresh (h ▸ ht)
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem _ ht))
    exact (List.perm_cons_erase hx).trans (List.Perm.cons _ (ih _ tail sub))


#print axioms split
end Support26407PackingPhysical
