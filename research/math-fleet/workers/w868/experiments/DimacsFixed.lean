import W868Draft.DimacsGraphCounts
import W868Draft.RegistryWord

namespace W868.DimacsPairs

open W868.CriticalBlocks W868.SatProfiles

/-- A numerical fixed-edge mask that agrees with the recorded profile at the
decoded endpoints automatically agrees with the graph assignment of every
graph numbered according to that profile. -/
theorem fixed_of_profile {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (fixed : Nat → Option Bool)
    (bounded : ∀ k b, fixed k = some b → k ∈ allVariables n)
    (table : ∀ k ∈ allVariables n, fixed k =
      prescribed p (endpoints n k).1 (endpoints n k).2)
    (numbering : ∀ (x y : Fin n) (b : Bool), prescribed p x.val y.val = some b →
      (G.Adj x y ↔ b=true)) (k : Nat) (b : Bool) (h : fixed k = some b) :
    edgeValue G k = b := by
  classical
  have mem := bounded k b h
  obtain ⟨lt,high,_⟩ := from_index w mem
  let x := Fin.ofNat n (endpoints n k).1
  let y := Fin.ofNat n (endpoints n k).2
  have left : x.val = (endpoints n k).1 := Nat.mod_eq_of_lt (lt.trans high)
  have right : y.val = (endpoints n k).2 := Nat.mod_eq_of_lt high
  have listed : prescribed p x.val y.val = some b := by
    rw [left,right,← table k mem]
    exact h
  apply Bool.eq_iff_iff.mpr
  have value : edgeValue G k = true ↔ G.Adj x y := by simp [edgeValue,edgePair,x,y]
  exact value.trans (numbering x y b listed)

end W868.DimacsPairs

#print axioms W868.DimacsPairs.fixed_of_profile
