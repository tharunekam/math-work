import FrontNineTwentyFive

/-! The two boundary progressions choose opposite parities when neither half can hit both. -/
namespace Green17Projected.Registry
open Green17Embed12 Green17Embed12.Catalogue

def FrontHit (f : Nat → Bool) (e : Nat) : Prop :=
  ∃i : Nat, 2*i+e<17 ∧ half f e i=true

def BackHit (f : Nat → Bool) (e : Nat) : Prop :=
  ∃i : Nat, 261≤2*i+e ∧ 2*i+e<278 ∧ half f e i=true

theorem opposite_boundary_parities (f : Nat → Bool) (m : Coloring f)
    (even : ¬(FrontHit f 0 ∧ BackHit f 0))
    (odd : ¬(FrontHit f 1 ∧ BackHit f 1)) :
    (FrontHit f 0 ∧ ¬FrontHit f 1 ∧ ¬BackHit f 0 ∧ BackHit f 1) ∨
    (FrontHit f 1 ∧ ¬FrontHit f 0 ∧ ¬BackHit f 1 ∧ BackHit f 0) := by
  have left : FrontHit f 0 ∨ FrontHit f 1 := by
    obtain ⟨j,hj,h⟩:=m.hit 0 1 (by decide) (by decide)
    have b : f j=true := by simpa using h
    by_cases he : j%2=0
    · left
      refine ⟨j/2,by omega,?_⟩
      simpa only [half,show 2*(j/2)+0=j by omega] using b
    · right
      refine ⟨j/2,by omega,?_⟩
      simpa only [half,show 2*(j/2)+1=j by omega] using b
  have right : BackHit f 0 ∨ BackHit f 1 := by
    obtain ⟨j,hj,h⟩:=m.hit 261 1 (by decide) (by decide)
    have b : f (261+j)=true := by simpa using h
    by_cases he : (261+j)%2=0
    · left
      refine ⟨(261+j)/2,by omega,by omega,?_⟩
      simpa only [half,show 2*((261+j)/2)+0=261+j by omega] using b
    · right
      refine ⟨(261+j)/2,by omega,by omega,?_⟩
      simpa only [half,show 2*((261+j)/2)+1=261+j by omega] using b
  rcases left with le|lo
  · have re : ¬BackHit f 0:=fun h=>even ⟨le,h⟩
    have ro : BackHit f 1:=right.resolve_left re
    exact Or.inl ⟨le,fun h=>odd ⟨h,ro⟩,re,ro⟩
  · have ro : ¬BackHit f 1:=fun h=>odd ⟨lo,h⟩
    have re : BackHit f 0:=right.resolve_right ro
    exact Or.inr ⟨lo,fun h=>even ⟨h,re⟩,ro,re⟩

#print axioms opposite_boundary_parities
end Green17Projected.Registry
