module
prelude
public import InfiniteCubicClique
public import CubicCliqueCount

@[expose] public section
namespace Erdos41.PolynomialCubicClique

/-- The same set contains m distinct vertices after the prescribed base
within a quartic bound on the rank interval, for every m simultaneously. -/
theorem quartic_prefix (a : Nat → Nat) (rising : StrictMono a)
    (valid : NtupleCondition (Set.range a) 3) (b : Nat) :
    ∃S : Nat → Prop,S b ∧
      (∀x y,S x → S y → x<y → InfiniteCubicClique.Forward a x y) ∧
      ∀m : Nat,0<m → ∃xs : List Nat,m≤xs.length ∧ xs.Nodup ∧
        ∀x∈xs,S x ∧ b<x ∧ x≤b+(3375^2*m^4)*35202141973725 := by
  obtain ⟨S,sb,pairs,fresh,_⟩ := InfiniteCubicClique.exists_set a rising valid b
  refine ⟨S,sb,pairs,?_⟩
  intro m hp
  obtain ⟨j,count,upper⟩ := CubicCliqueCount.stage_for m hp
  obtain ⟨xs,size,unique,support⟩ := fresh j
  refine ⟨xs,by simpa only [size] using count,unique,?_⟩
  intro x hx
  have facts := support x hx
  have bound : InfiniteCubicClique.radius (j+1)≤(3375^2*m^4)*35202141973725 :=
    Nat.mul_le_mul_right _ upper
  exact ⟨facts.1,by omega,Nat.le_trans facts.2.2 (Nat.add_le_add_left bound b)⟩

end Erdos41.PolynomialCubicClique
#print axioms Erdos41.PolynomialCubicClique.quartic_prefix
