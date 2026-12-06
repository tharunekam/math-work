import ElevenReplacementBudget

namespace Erdos132.ElevenTwoMatchedEdges

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.ElevenTriangleCards
open Erdos132.ElevenReplacementBudget

abbrev Sites := Fin 7 ⊕ (Bool × Bool)
def left : V := 7
def right : V := 8

/-- A card contains all seven unmarked sites and one chosen site from each
of the two marked pairs. -/
def site (i j : Bool) : V → Sites :=
  Fin.lastCases (.inr (true,j)) (Fin.lastCases (.inr (false,i)) Sum.inl)

private theorem numbering : ∀ (i j : Bool) (x y : V), site i j x=site i j y → x=y := by decide

private theorem left_agrees : ∀ (i j : Bool) (x : V), x≠left → site (!i) j x=site i j x := by decide
private theorem right_agrees : ∀ (i j : Bool) (x : V), x≠right → site i (!j) x=site i j x := by decide

private theorem same_internal (d e : Table) (z : V)
    (common : ∀ x y, x≠y → x≠z → y≠z → label d x y=label e x y) (c : C) :
    internalCount d z c=internalCount e z c := by
  apply congrArg (fun n : ℕ => n/2)
  apply Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (V×V)) ?_)
  rintro ⟨x,y⟩
  change (x≠y ∧ x≠z ∧ y≠z ∧ label d x y=c) ↔ (x≠y ∧ x≠z ∧ y≠z ∧ label e x y=c)
  constructor
  · rintro ⟨xy,xz,yz,e⟩
    exact ⟨xy,xz,yz,(common x y xy xz yz).symm.trans e⟩
  · rintro ⟨xy,xz,yz,e⟩
    exact ⟨xy,xz,yz,(common x y xy xz yz).trans e⟩

/-- Four nine-site cards sharing seven points, using the same physical radii.
The paired edges omitted by every card may carry the fifth length. The last
unit in the inequality accounts for the edge between the two new sites. -/
theorem impossible (p : Sites → Plane) (pinj : Function.Injective p)
    (d : Bool → Bool → Table) (radius : C → ℝ) (rinj : Function.Injective radius)
    (metric : ∀ i j x y, x≠y →
      sqDist (p (site i j x)) (p (site i j y))=radius (label (d i j) x y))
    (popular : ∀ i j c, 12≤total (d i j) c+degree (d (!i) j) left c+
      degree (d i (!j)) right c+1) : False := by
  have real (i j : Bool) : Realizable (d i j) := by
    refine ⟨fun x=>p (site i j x),radius,pinj.comp (numbering i j),rinj,?_⟩
    intro x y xy
    simpa only [label,min_eq_left xy.le,max_eq_right xy.le] using metric i j x y xy.ne
  have regular (i j : Bool) : ∀ v c, degree (d i j) v c=2 := by
    rcases (physical (d i j) (real i j) left right).2 with reg|⟨c,low⟩
    · exact reg
    · have L : internalCount (d (!i) j) left c=internalCount (d i j) left c := by
        apply same_internal
        intro x y xy xz yz
        apply rinj
        rw [←metric (!i) j x y xy,←metric i j x y xy,left_agrees i j x xz,left_agrees i j y yz]
      have R : internalCount (d i (!j)) right c=internalCount (d i j) right c := by
        apply same_internal
        intro x y xy xz yz
        apply rinj
        rw [←metric i (!j) x y xy,←metric i j x y xy,right_agrees i j x xz,right_agrees i j y yz]
      have l := (physical (d (!i) j) (real (!i) j) left right).1 c
      have r := (physical (d i (!j)) (real i (!j)) right left).1 c
      rw [L] at l
      rw [R] at r
      have large := popular i j c
      omega
  have eq := unique_regular_completion (d false false) (d true false) left (real false false)
    (fun x=>p (site false false x)) (fun x=>p (site true false x)) (pinj.comp (numbering false false))
    radius rinj (fun x ne=>congrArg p (left_agrees false false x ne).symm)
    (metric false false) (metric true false) (regular false false) (regular true false)
  exact (by decide : site false false left≠site true false left) (pinj eq)

end Erdos132.ElevenTwoMatchedEdges
#print axioms Erdos132.ElevenTwoMatchedEdges.impossible
