module
prelude
public import SumIncidencePaths

@[expose] public section
namespace Erdos41.DigitGraphPaths
open SumIncidencePaths

private theorem three_sites {P : Nat → Prop} {x y z : Nat}
    (px : P x) (py : P y) (pz : P z) : ∀a∈[x,y,z], P a := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> assumption

private theorem path_perm (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (x y : Nat) (p q : Nat × Nat) (hp : Valid P x y p) (hq : Valid P x y q) :
    ([x+p.2,p.1+y,q.1+q.2] : List Nat).Perm [x+q.2,q.1+y,p.1+p.2] := by
  obtain ⟨ap,bp,cp,_,_⟩ := hp
  obtain ⟨aq,bq,cq,_,_⟩ := hq
  exact unique _ _ (three_sites ap cp bq) (three_sites aq cq bp) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)

/-- Every nonbacktracking three-edge path with the same two endpoints
has the same middle site, even when sites have multiple encodings. -/
theorem middle_sum (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (x y : Nat) (p q : Nat × Nat) (hp : Valid P x y p) (hq : Valid P x y q) :
    p.1+p.2=q.1+q.2 := by
  have perm := path_perm P unique x y p q hp hq
  obtain ⟨_,_,_,left,right⟩ := hp
  have mem := perm.mem_iff.mpr (show p.1+p.2 ∈ [x+q.2,q.1+y,p.1+p.2] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

/-- Complete classification in natural coordinates. If a path exists,
all paths are obtained by keeping or swapping its two outside site labels. -/
theorem classification (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (x y : Nat) (p q : Nat × Nat) (hp : Valid P x y p) :
    Valid P x y q ↔ p=q ∨ (x+p.2=q.1+y ∧ p.1+y=x+q.2) := by
  constructor
  · intro hq
    have middle := middle_sum P unique x y p q hp hq
    have perm := path_perm P unique x y p q hp hq
    obtain ⟨_,_,_,left,_⟩ := hp
    have mem := perm.mem_iff.mp
      (show x+p.2 ∈ [x+p.2,p.1+y,q.1+q.2] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with same | cross | impossible
    · exact Or.inl (Prod.ext (by omega) (by omega))
    · exact Or.inr ⟨cross,by omega⟩
    · omega
  · rintro (rfl | ⟨first,last⟩)
    · exact hp
    · obtain ⟨ap,bp,cp,left,right⟩ := hp
      have middle : p.1+p.2=q.1+q.2 := by omega
      exact ⟨last ▸ cp, middle ▸ bp, first ▸ ap, by omega, by omega⟩

/-- With an injective encoding on the selected middle edges, each
endpoint pair admits at most one selected nonbacktracking path. -/
theorem unique_path (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (E : Nat × Nat → Prop)
    (decode : ∀ p q : Nat × Nat, E p → E q → p.1+p.2=q.1+q.2 → p=q)
    (x y : Nat) (p q : Nat × Nat) (hp : Valid P x y p) (hq : Valid P x y q)
    (ep : E p) (eq : E q) : p=q :=
  decode p q ep eq (middle_sum P unique x y p q hp hq)

/-- The endpoints of any such path are a nonedge of the whole sum graph. -/
theorem nonedge (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (x y : Nat) (p : Nat × Nat) (hp : Valid P x y p) : ¬ P (x+y) := by
  obtain ⟨a,b,c,left,right⟩ := hp
  intro closed
  rcases ListTripleBridge.rectangle unique x p.1 y p.2 closed a c b with side | side
  · exact left side.symm
  · exact right side.symm

end Erdos41.DigitGraphPaths
#print axioms Erdos41.DigitGraphPaths.middle_sum
#print axioms Erdos41.DigitGraphPaths.classification
#print axioms Erdos41.DigitGraphPaths.unique_path
#print axioms Erdos41.DigitGraphPaths.nonedge
