module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import DenseCentreGame

@[expose] public section
namespace Erdos41.OriginalDenseCentreGame
open scoped BigOperators

/-- Fractions of true dense centres at arbitrarily located integer radii
round to a common deterministic cover of actual ordinary B₃ sites. -/
theorem round {J : Type*} (A : Set Nat) (B : NtupleCondition A 3)
    (row : Finset Nat) (sub : ∀x∈row,x∈A)
    (K : Finset J) (Y : J → Finset Int) (h m : J → Nat)
    (rich : ∀j∈K,∀y∈Y j,m j≤(DenseCentreGame.selected row (DenseCentreGame.window y (h j))).card)
    (d : Nat) (dpos : 0<d) (cap : ∀j∈K,
      2*(2*h j+2*h j+1)<(m j-1)*((d+1)*(m j).choose 2))
    (atoms : Finset Int) (w : Int → ℝ) (positive : ∀x∈atoms,0≤w x)
    (prob : (∑x ∈ atoms,w x)=1) (g : ℝ) (gpos : 0<g)
    (pay : ∀j∈K,g≤∑ x ∈ atoms,if x∈Y j then w x else 0) :
    ∃ T : Finset Int,(T.card:ℝ)*g≤(d:ℝ) ∧
      ∀ j∈K,∃ t∈T,m j≤(DenseCentreGame.selected row (DenseCentreGame.window t (3*h j))).card :=
  DenseCentreGame.round A B row sub K Y h m rich d dpos cap atoms w positive prob g gpos pay

end Erdos41.OriginalDenseCentreGame
#print axioms Erdos41.OriginalDenseCentreGame.round
