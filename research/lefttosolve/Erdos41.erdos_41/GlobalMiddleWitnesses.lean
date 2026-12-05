module
prelude
public import GlobalNextCoordinate

@[expose] public section
namespace Erdos41.GlobalMiddleWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 32768

/-- The first possible new coordinate above a given finite row, together
with a B₃ witness proving that the lower bound is sharp. -/
def LeastNext (row : List Nat) (n x : Nat) : Prop :=
  (∀ {P : Nat → Prop}, PrefixTransplant.B3 P → PrefixTransplant.Supported P row →
    ∀y, (∀a∈row,a<y) → P y → x≤y) ∧
  GlobalCubicCertificate.Attains (row++[x]) (n+1) x ((n+1)^3) n

def row12 : List Nat := [0,4,7,27,32,93,137,212,355,500,667,864]

theorem attained12 : GlobalCubicCertificate.Attains row12 12 667 1331 10 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem leastNext12 : LeastNext row12 12 1573 := by
  constructor
  · intro P valid old y later present
    exact GlobalNextCoordinate.next_lower valid row12 1573 y (by decide +kernel) old later present
  · exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),
      by decide,by decide,by decide⟩

def row13 : List Nat := [0,3,8,27,52,92,110,232,338,490,705,887,1188]

theorem attained13 : GlobalCubicCertificate.Attains row13 13 1188 2197 12 :=
  ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem leastNext13 : LeastNext row13 13 1967 := by
  constructor
  · intro P valid old y later present
    exact GlobalNextCoordinate.next_lower valid row13 1967 y (by decide +kernel) old later present
  · exact ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),
      by decide,by decide,by decide⟩

end Erdos41.GlobalMiddleWitnesses
#print axioms Erdos41.GlobalMiddleWitnesses.attained12
#print axioms Erdos41.GlobalMiddleWitnesses.leastNext12
#print axioms Erdos41.GlobalMiddleWitnesses.attained13
#print axioms Erdos41.GlobalMiddleWitnesses.leastNext13
