import ThreeSpokeLongPalette
namespace Erdos132.ThreeSpokeLongExclusion
open Erdos132.ThreeSpokeLongProfiles Erdos132.ThreeSpokeLongScreen
open Erdos132.ThreeSpokeLongPositive Erdos132.ThreeSpokeLongQuadratic

def forbidAt (i j : ℕ) (z : Q3) : Bool :=
  let b : Bank := ⟨.equilateral,decode i,decode j,1⟩
  geZero (neg (Eij b z)) || !(signedScreen b z)

def longRow (i : ℕ) : Bool := (List.range i).all (fun j=>
  casePass .equilateral i j 1 && ratios.all (forbidAt i j))

end Erdos132.ThreeSpokeLongExclusion
