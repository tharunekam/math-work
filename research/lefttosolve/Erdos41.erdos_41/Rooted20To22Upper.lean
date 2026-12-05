module

prelude
public import SortedTripleMask

@[expose] public section

namespace Erdos41.Rooted20To22Upper

def fixedPrefix : List Nat := [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566]

/-- The fixed prefix has an increasing B₃ extension with the given uniform
cubic deadline. The bound is attained at the specified one-based rank. -/
def Attains (row : List Nat) (size p q tight : Nat) : Prop :=
  row.take 14 = fixedPrefix ∧ row.Pairwise (· < ·) ∧ row.length=size ∧
    PrefixTransplant.B3 (fun x => x ∈ row) ∧
    (∀ i : Fin size, q*(row[i.val]?.getD 0) ≤ p*(i.val+1)^3) ∧
    0<tight ∧ tight≤size ∧ q*(row[tight-1]?.getD 0)=p*tight^3

def row20 : List Nat := fixedPrefix ++ [2704,4347,4979,6088,7330,8483]

theorem attained_20 : Attains row20 20 7330 6859 19 := by
  exact ⟨by decide,by decide,by decide,
    SortedTripleMask.b3_of_pass row20 (by decide +kernel),
    by decide,by decide,by decide,by decide⟩

def row21 : List Nat := fixedPrefix ++ [3141,4501,5133,6589,7921,8993,10704]

theorem attained_21 : Attains row21 21 10704 9261 21 := by
  exact ⟨by decide,by decide,by decide,
    SortedTripleMask.b3_of_pass row21 (by decide +kernel),
    by decide,by decide,by decide,by decide⟩

def row22 : List Nat := fixedPrefix ++ [2704,3946,4578,6460,8193,9358,11084,12861]

theorem attained_22 : Attains row22 22 12861 10648 22 := by
  exact ⟨by decide,by decide,by decide,
    SortedTripleMask.b3_of_pass row22 (by decide +kernel),
    by decide,by decide,by decide,by decide⟩

end Erdos41.Rooted20To22Upper
#print axioms Erdos41.Rooted20To22Upper.attained_20
#print axioms Erdos41.Rooted20To22Upper.attained_21
#print axioms Erdos41.Rooted20To22Upper.attained_22
