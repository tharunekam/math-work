import PackedColourCatalogue
import PackedColourMeaning

namespace Erdos132.SixColourFacets.Packed

def rareEdgeColours (n : Nat) (edges : List Nat) : Nat :=
  ([0,1,2,3,4,5].filter fun c => decide (0 < edges.count c ∧ edges.count c ≤ n)).length

theorem eleven_listed_edges (es : List Nat) (len : es.length=55)
    (palette : ∀ c ∈ es, c<6) (listed : encode es ∈ words11) : 2 ≤ rareEdgeColours 11 es := by
  have h := lower11 _ listed
  rw [rareCount_encode 11 es palette (by simpa using len)] at h
  exact h

theorem twelve_listed_edges (es : List Nat) (len : es.length=66)
    (palette : ∀ c ∈ es, c<6) (listed : encode es ∈ words12) : 3 ≤ rareEdgeColours 12 es := by
  have h := lower12 _ listed
  rw [rareCount_encode 12 es palette (by simpa using len)] at h
  exact h

theorem thirteen_listed_edges (es : List Nat) (len : es.length=78)
    (palette : ∀ c ∈ es, c<6) (listed : encode es ∈ words13) : 3 ≤ rareEdgeColours 13 es := by
  have h := lower13 _ listed
  rw [rareCount_encode 13 es palette (by simpa using len)] at h
  exact h

theorem fourteen_no_listed_edges (es : List Nat) : encode es ∉ words14 := by
  simp [words14]

end Erdos132.SixColourFacets.Packed
#print axioms Erdos132.SixColourFacets.Packed.eleven_listed_edges
#print axioms Erdos132.SixColourFacets.Packed.twelve_listed_edges
#print axioms Erdos132.SixColourFacets.Packed.thirteen_listed_edges
#print axioms Erdos132.SixColourFacets.Packed.fourteen_no_listed_edges
