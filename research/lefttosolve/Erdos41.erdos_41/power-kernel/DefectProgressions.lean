module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.DefectProgressions
open RationalPowerOrder

private theorem supported (P : Nat → Prop) (x y p q : Nat) (hx : P x) (hy : P y) :
    ∀ z∈List.replicate p x ++ List.replicate q y, P z := by
  intro z hz
  rcases List.mem_append.mp hz with a|b
  · exact (List.eq_of_mem_replicate a) ▸ hx
  · exact (List.eq_of_mem_replicate b) ▸ hy

/-- The ordered map (x,y) ↦ px−qy is injective on distinct support points
of any (p+q)-Sidon set, without a size ordering on x and y. -/
theorem injective (P : Nat → Prop) (p q : Nat) (pp : 0<p) (qp : 0<q)
    (uniq : BH (p+q) P) (x y u v : Nat)
    (hx : P x) (hy : P y) (hu : P u) (hv : P v) (xy : x≠y)
    (eq : p*x+q*v=p*u+q*y) : x=u ∧ y=v := by
  let left := List.replicate p x ++ List.replicate q v
  let right := List.replicate p u ++ List.replicate q y
  have perm := uniq left right (supported _ _ _ _ _ hx hv) (supported _ _ _ _ _ hu hy)
    (by simp [left]) (by simp [right])
    (by simpa only [left,right,List.sum_append,List.sum_replicate_nat] using eq)
  have xL : x∈left := List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  have yR : y∈right := List.mem_append.mpr (Or.inr (List.mem_replicate.mpr ⟨by omega,rfl⟩))
  have xu : x=u := by
    rcases List.mem_append.mp (perm.mem_iff.mp xL) with a|b
    · exact List.eq_of_mem_replicate a
    · exact False.elim (xy (List.eq_of_mem_replicate b))
  have yv : y=v := by
    rcases List.mem_append.mp (perm.mem_iff.mpr yR) with a|b
    · exact False.elim (xy (List.eq_of_mem_replicate a).symm)
    · exact List.eq_of_mem_replicate b
  exact ⟨xu,yv⟩

/-- A crossed nonedge gives an integer missing from the entire edge image.
No degree or congruence assumption is needed for this implication. -/
theorem crossed_missing (P : Nat → Prop) (p q : Nat) (pp : 0<p) (qp : 0<q)
    (uniq : BH (p+q) P) (G : Nat → Nat → Prop)
    (support : ∀ u v, G u v → P u ∧ P v) (x y : Nat)
    (hx : P x) (hy : P y) (xy : x≠y) (absent : ¬G x y) :
    ¬ ∃ u v, G u v ∧ (p*x:Int)-(q*y:Int)=(p*u:Int)-(q*v:Int) := by
  rintro ⟨u,v,edge,eq⟩
  obtain ⟨hu,hv⟩ := support u v edge
  have ar : p*x+q*v=p*u+q*y := by
    have z : ((p*x:Nat):Int)+((q*v:Nat):Int)=((p*u:Nat):Int)+((q*y:Nat):Int) := by
      simp only [Int.natCast_mul] at *
      omega
    omega
  obtain ⟨rfl,rfl⟩ := injective P p q pp qp uniq x y u v hx hy hu hv xy ar
  exact absent edge

end Erdos41.DefectProgressions
#print axioms Erdos41.DefectProgressions.injective
#print axioms Erdos41.DefectProgressions.crossed_missing
