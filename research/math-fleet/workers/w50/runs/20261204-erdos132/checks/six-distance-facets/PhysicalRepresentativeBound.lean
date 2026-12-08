import CanonicalMeasuredLabels
import EdgeListIsomorphism

namespace Erdos132.SixColourFacets

open Finset
open OMA.S_erdos_132 (rareDistances)
open Erdos132.SixColourFacets.Packed

/-- A measured six-colour word isomorphic to a checked catalogue
representative transfers its entire lower rare-distance bound to the
canonical statement. The ordering of sites and labels is arbitrary. -/
theorem canonical_bound_of_rep {A : Finset EuclideanPlane}
    (vs : List EuclideanPlane) (unique : vs.Nodup) (same : ∀ x, x ∈ vs ↔ x ∈ A)
    (label : EuclideanPlane × EuclideanPlane → Nat) (value : Nat → ℝ)
    (bounded : ∀ e ∈ upperPairs vs, label e < 6)
    (separate : ∀ a < 6, ∀ b < 6, value a = value b → a = b)
    (measures : ∀ e ∈ upperPairs vs, edgeDistance e = value (label e))
    (rep : List Nat) (rename : Nat → Nat)
    (injective : ∀ a < 6, ∀ b < 6, rename a = rename b → a=b)
    (onto : ([0,1,2,3,4,5].map rename).Perm [0,1,2,3,4,5])
    (isomorphic : (((upperPairs vs).map label).map rename).Perm rep)
    (n b : Nat) (size : A.card=n) (checked : b ≤ rareEdgeColours n rep) :
    b ≤ (rareDistances A).card := by
  let es := (upperPairs vs).map label
  have small (x : Nat) (hx : x ∈ es) : x < 6 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact bounded e he
  have perm := rareEdgeColours_isomorphic (xs:=es) (ys:=rep) n rename small injective onto isomorphic
  have low := canonical_rare_lower_of_labels A vs unique same label value 6 bounded separate measures
  rw [size] at low
  change rareEdgeColours n es ≤ (rareDistances A).card at low
  exact checked.trans (perm ▸ low)

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.canonical_bound_of_rep
