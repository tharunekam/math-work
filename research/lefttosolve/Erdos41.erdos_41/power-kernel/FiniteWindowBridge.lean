module
prelude
public import RationalPowerOrder

@[expose] public section
namespace Erdos41.FiniteWindowBridge
open RationalPowerOrder

/-- The exact-order certificate also tests shorter equal-cardinality
representations by padding with copies of one supported element. -/
theorem shorter (h : Nat) (P : Nat → Prop) (cert : BH h P) (anchor : Nat) (pa : P anchor)
    (xs ys : List Nat) (px : ∀z∈xs,P z) (py : ∀z∈ys,P z)
    (lx : xs.length≤h) (lengths : xs.length=ys.length) (sums : xs.sum=ys.sum) :
    xs.Perm ys := by
  let fill:=List.replicate (h-xs.length) anchor
  have supported (z : Nat) (hz : z∈fill) : P z := (List.eq_of_mem_replicate hz) ▸ pa
  have rx : (fill++xs).length=h := by simp only [fill,List.length_append,List.length_replicate]; omega
  have ry : (fill++ys).length=h := by simp only [fill,List.length_append,List.length_replicate]; omega
  apply (List.perm_append_left_iff fill).mp
  exact cert _ _ (fun z hz=>(List.mem_append.mp hz).elim (supported z) (px z))
    (fun z hz=>(List.mem_append.mp hz).elim (supported z) (py z)) rx ry (by simp [sums])

/-- Transfer a finite checked row to arbitrary disjoint indices in a
window where the value map is injective. -/
theorem excludes (h : Nat) (f : Nat → Nat) (P W : Nat → Prop) (cert : BH h P)
    (into : ∀i,W i → P (f i)) (inj : ∀i j,W i → W j → f i=f j → i=j)
    (xs ys : List Nat) (ne : xs≠[]) (lx : xs.length≤h) (lengths : xs.length=ys.length)
    (px : ∀i∈xs,W i) (py : ∀i∈ys,W i) (dis : ∀i∈xs,i∉ys)
    (sums : (xs.map f).sum=(ys.map f).sum) : False := by
  obtain ⟨i,hi⟩:=List.exists_mem_of_ne_nil xs ne
  have supported (us : List Nat) (Wmem : ∀j∈us,W j) : ∀z∈us.map f,P z := by
    intro z hz
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    exact into j (Wmem j hj)
  have perm:=shorter h P cert (f i) (into i (px i hi)) _ _ (supported xs px) (supported ys py)
    (by simpa only [List.length_map] using lx) (by simpa only [List.length_map] using lengths) sums
  have val:=perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
  obtain ⟨j,hj,eq⟩:=List.mem_map.mp val
  exact dis i hi (inj j i (py j hj) (px i hi) eq ▸ hj)

end Erdos41.FiniteWindowBridge
#print axioms Erdos41.FiniteWindowBridge.shorter
#print axioms Erdos41.FiniteWindowBridge.excludes
