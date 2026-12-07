module
prelude
public import DifferenceGraph

@[expose] public section
namespace Erdos41.GapPalmEndpoint

private theorem supports {P : Nat → Prop} {x y z : Nat} (h : P x ∧ P y ∧ P z) :
    ∀a∈[x,y,z], P a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem gap_unique (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {x y b a : Nat} (hx : P x) (hy : P y) (hb : P b) (ha : P a)
    (ne : b≠a) (h : (x:Int)-y=(b:Int)-a) : x=b ∧ y=a := by
  have perm := uniq [a,x,a] [a,y,b] (supports ⟨ha,hx,ha⟩) (supports ⟨ha,hy,hb⟩)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have tip := perm.cons_inv.mem_iff.mp (show x∈[x,a] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tip
  omega

/-- At a realised nonzero site gap, two proper difference records have a
unique free common head or a unique free common tail. -/
theorem iff_common (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    {x y z w b a : Nat} (hx : P x) (hy : P y) (hz : P z) (hw : P w)
    (hb : P b) (ha : P a) (ne : b≠a) (nxy : x≠y) (nzw : z≠w) :
    ((x:Int)-y)-((z:Int)-w)=(b:Int)-a ↔
      (x=z ∧ y=a ∧ w=b ∧ x≠a ∧ x≠b) ∨
      (y=w ∧ x=b ∧ z=a ∧ y≠a ∧ y≠b) := by
  constructor
  · intro eq
    obtain eqh|eqt := DifferenceGraph.share_endpoint P uniq hx hy hz hw nxy nzw
      (show DifferenceGraph.Difference P (((x:Int)-y)-((z:Int)-w)) from ⟨b,a,hb,ha,eq⟩)
    · have same := gap_unique P uniq hw hy hb ha ne (by omega)
      exact Or.inl ⟨eqh,same.2,same.1,by omega,by omega⟩
    · have same := gap_unique P uniq hx hz hb ha ne (by omega)
      exact Or.inr ⟨eqt,same.1,same.2,by omega,by omega⟩
  · rintro (⟨h₁,h₂,h₃,_,_⟩|⟨h₁,h₂,h₃,_,_⟩) <;> omega

end Erdos41.GapPalmEndpoint
#print axioms Erdos41.GapPalmEndpoint.iff_common

