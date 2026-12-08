import OrdinaryEdge
namespace PentominoPhysical

open OMA.S_oeis_a214294
open PentominoSector18.Geometry (OnV mem_official)

def mapPacking (f : Nat × Nat → Nat × Nat) (F : Finset (Finset (Nat × Nat))) :=
  F.image (fun T => T.image f)

theorem map_packing {n : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (f : Nat × Nat → Nat × Nat) (inj : Function.Injective f)
    (shape : ∀ T∈placements n, T.image f∈placements n) : IsPacking n (mapPacking f F) := by
  classical
  constructor
  · intro T h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp h
    exact shape S (pack.1 S hS)
  · intro S hS T hT different
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hT
    have uv : U≠V := fun eq => different (congrArg (fun X : Finset (Nat × Nat) => X.image f) eq)
    apply Finset.disjoint_left.mpr
    intro p a b
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp a
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp b
    have same : u=v := inj (eu.trans ev.symm)
    exact Finset.disjoint_left.mp (pack.2 hU hV uv) hu (same.symm ▸ hv)

theorem mapped_occupancy (f : Nat × Nat → Nat × Nat) (inj : Function.Injective f)
    (F : Finset (Finset (Nat × Nat))) (p : Nat × Nat) :
    f p∈(mapPacking f F).biUnion id ↔ p∈F.biUnion id := by
  classical
  constructor
  · intro h
    obtain ⟨T,hT,pt⟩ := Finset.mem_biUnion.mp h
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨q,hq,hf⟩ := Finset.mem_image.mp pt
    exact Finset.mem_biUnion.mpr ⟨S,hS,inj hf ▸ hq⟩
  · intro h
    obtain ⟨T,hT,pt⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr
      ⟨T.image f,Finset.mem_image.mpr ⟨T,hT,rfl⟩,Finset.mem_image.mpr ⟨p,pt,rfl⟩⟩

theorem mapped_defect {n : Nat} (f : Nat × Nat → Nat × Nat) (inj : Function.Injective f)
    (F : Finset (Finset (Nat × Nat))) (p : Nat × Nat)
    (board : f p∈(Finset.range n) ×ˢ (Finset.range n) ↔ p∈(Finset.range n) ×ˢ (Finset.range n)) :
    defect (n:=n) (mapPacking f F) (f p) ↔ defect (n:=n) F p := by
  simp only [defect,Finset.mem_sdiff,board,mapped_occupancy f inj F p]

def swapPoint (p : Nat × Nat) := (p.2,p.1)

def swapSlot {n : Nat} (q : Slot n) : Slot n := (q.2.1,q.1,q.2.2.2,q.2.2.1)

theorem swap_membership {n : Nat} (q : Slot n) (p : Nat × Nat) :
    p∈footprint q ↔ swapPoint p∈footprint (swapSlot q) := by
  rcases p with ⟨x,y⟩
  simp only [footprint,swapPoint,swapSlot,mem_official,OnV,or_comm]

def reflectBoard (n : Nat) (p : Nat × Nat) :=
  (if p.1<n then n-1-p.1 else p.1,p.2)

theorem reflection_involutive (n : Nat) : Function.Involutive (reflectBoard n) := by
  rintro ⟨x,y⟩
  by_cases h : x<n
  · have h' : n-1-x<n := by omega
    simp [reflectBoard,h,h'] <;> omega
  · simp [reflectBoard,h]

theorem reflection_on_board {p : Nat × Nat} {n : Nat} (x : p.1<n) :
    reflectBoard n p=flipPoint n p := by simp [reflectBoard,flipPoint,x]

theorem reverse_membership {n : Nat} (q : Slot n) (p : Nat × Nat) :
    p∈footprint q ↔ reflectBoard n p∈footprint (flipSlot q) := by
  constructor
  · intro hp
    have b := footprint_in_board hp
    rw [reflection_on_board b.1]
    exact (flip_membership q p b.1 b.2).mp hp
  · intro hp
    have b := footprint_in_board hp
    have orig : p.1<n := by
      by_contra h
      simpa [reflectBoard,h] using b.1
    have yr : p.2<n := b.2
    apply (flip_membership q p orig yr).mpr
    simpa only [reflection_on_board orig] using hp

theorem slot_is_placement {n : Nat} (q : Slot n) : footprint q∈placements n := by
  have i := q.1.isLt
  have j := q.2.1.isLt
  have a := q.2.2.1.isLt
  have b := q.2.2.2.isLt
  exact ⟨_,_,_,_,by omega,by omega,by omega,by omega,rfl⟩

theorem packing_involution {n : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (f : Nat × Nat → Nat × Nat) (inv : Function.Involutive f)
    (g : Slot n → Slot n) (membership : ∀ q p, p∈footprint q ↔ f p∈footprint (g q)) :
    IsPacking n (mapPacking f F) := by
  apply map_packing pack f inv.injective
  intro T hT
  obtain ⟨q,rfl⟩ := has_slot hT
  have image : (footprint q).image f=footprint (g q) := by
    ext p
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact (membership q x).mp hx
    · intro h
      exact Finset.mem_image.mpr ⟨f p,(membership q (f p)).mpr (by simpa only [inv p] using h),inv p⟩
  rw [image]
  exact slot_is_placement _

theorem transpose_packing {n : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) : IsPacking n (mapPacking swapPoint F) :=
  packing_involution pack swapPoint (fun p => by cases p; rfl) swapSlot swap_membership

theorem reverse_packing {n : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) : IsPacking n (mapPacking (reflectBoard n) F) :=
  packing_involution pack _ (reflection_involutive n) flipSlot reverse_membership

end PentominoPhysical
#print axioms PentominoPhysical.mapped_defect
#print axioms PentominoPhysical.transpose_packing
#print axioms PentominoPhysical.reverse_packing
