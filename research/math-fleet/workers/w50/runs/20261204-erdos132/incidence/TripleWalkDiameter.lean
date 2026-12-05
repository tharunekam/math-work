import TriangleFreeDiameter
import CollinearRare

namespace Erdos132.TripleWalkDiameter

open Erdos132.CollinearRare Finset
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- For a color graph H containing the D-edges, controlling the Euclidean
length of every three-step color walk suffices for the n-edge bound. -/
theorem walk3_bound {κ : Type*} (A : Finset Plane) (color : Plane → κ)
    (H : κ → κ → Prop) (symm : ∀ {a b}, H a b → H b a) (D : ℝ) (pos : 0 < D)
    (fits : ∀ x ∈ A, ∀ y ∈ A, dist x y=D → H (color x) (color y))
    (upper : ∀ y ∈ A, ∀ z ∈ A, ∀ a b, H (color y) a → H a b → H b (color z) → dist y z≤D) :
    pairMultiplicity A D ≤ A.card := by
  classical
  apply Nat.div_le_of_le_mul
  refine (card_le_card ?_).trans (Erdos132.TriangleFreeDiameter.core_bound A (fun x y => dist x y=D) ?_ ?_)
  · intro e he
    simpa only [mem_filter,mem_offDiag] using he
  · intro x y h
    exact (dist_comm y x).trans h
  intro x hx
  let B := A.filter fun y => H (color x) (color y)
  let R := A.filter fun z => ∃ b, H (color x) b ∧ H b (color z)
  have ub (y) (hy : y ∈ B) (z) (hz : z ∈ R) : dist y z≤D := by
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    obtain ⟨hz,b,xb,bz⟩ := mem_filter.mp hz
    exact upper _ hy _ hz _ _ (symm xy) xb bz
  apply le_trans _ (Erdos132.BichromaticFiber.shared_neighbors_le_two R B x D pos ub)
  apply card_le_card
  intro y hy
  obtain ⟨hy,xy,degr⟩ := mem_filter.mp hy
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp
    (show 1 < (A.filter (fun z => dist y z=D)).card from degr)
  have other : ∃ z ∈ A.filter (fun z => dist y z=D), z ≠ x := by
    by_cases eq : a=x
    · exact ⟨b,hb,fun h => ab (eq.trans h.symm)⟩
    · exact ⟨a,ha,eq⟩
  obtain ⟨z,hz,zx⟩ := other
  obtain ⟨hz,yz⟩ := mem_filter.mp hz
  have hxy := fits _ hx _ hy xy
  have hyz := fits _ hy _ hz yz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hxy⟩,(dist_comm _ _).trans xy,
    z,mem_filter.mpr ⟨hz,color y,hxy,hyz⟩,zx,yz⟩

variable {G : Type*} [AddCommGroup G]

def step (δ a b : G) : Prop := b=a+δ ∨ b=a-δ

private theorem step_symm {δ a b : G} (h : step δ a b) : step δ b a := by
  rcases h with rfl | rfl
  · exact Or.inr (by abel)
  · exact Or.inl (by abel)

theorem step_three {δ a b c d : G} (one : step δ a b) (two : step δ b c)
    (three : step δ c d) : step δ a d ∨ step (δ+δ+δ) a d := by
  rcases one with rfl | rfl <;> rcases two with rfl | rfl <;> rcases three with rfl | rfl
  · exact Or.inr (Or.inl (by abel))
  · exact Or.inl (Or.inl (by abel))
  · exact Or.inl (Or.inl (by abel))
  · exact Or.inl (Or.inr (by abel))
  · exact Or.inl (Or.inl (by abel))
  · exact Or.inl (Or.inr (by abel))
  · exact Or.inl (Or.inr (by abel))
  · exact Or.inr (Or.inr (by abel))

/-- A signed digit grade δ gives a rare largest length provided that
the competing grade 3δ has no larger pair. Parent classes are arbitrary. -/
theorem signed_grade_bound {ι : Type*} (A : Finset Plane) (parent : Plane → ι)
    (digit : Plane → G) (δ : G) (D : ℝ) (pos : 0 < D)
    (fits : ∀ x ∈ A, ∀ y ∈ A, dist x y=D →
      parent x=parent y ∧ step δ (digit x) (digit y))
    (upper : ∀ x ∈ A, ∀ y ∈ A, parent x=parent y →
      (step δ (digit x) (digit y) ∨ step (δ+δ+δ) (digit x) (digit y)) → dist x y≤D) :
    pairMultiplicity A D ≤ A.card := by
  let color (x : Plane) := (parent x,digit x)
  let H (a b : ι × G) := a.1=b.1 ∧ step δ a.2 b.2
  apply walk3_bound A color H (fun h => ⟨h.1.symm,step_symm h.2⟩) D pos fits
  intro x hx y hy a b h₁ h₂ h₃
  exact upper x hx y hy (h₁.1.trans (h₂.1.trans h₃.1)) (step_three h₁.2 h₂.2 h₃.2)

end Erdos132.TripleWalkDiameter

#print axioms Erdos132.TripleWalkDiameter.walk3_bound
#print axioms Erdos132.TripleWalkDiameter.signed_grade_bound
