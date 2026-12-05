module
prelude
public import ListTripleBridge
public import Init.Data.Int.Order
public import Init.Omega

@[expose] public section
namespace Erdos41.DifferenceGraph

def Difference (P : Nat → Prop) (d : Int) : Prop :=
  ∃ a b : Nat, P a ∧ P b ∧ d=(a:Int)-b

private theorem support (P : Nat → Prop) {x u v : Nat} (hx : P x) (hu : P u)
    (hv : P v) : ∀ n, n∈[x,u,v] → P n := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;> assumption

/-- Two differences out of the same graph vertex have neighboring tips
exactly when their chosen directed A-edges share a head or a tail. -/
theorem share_endpoint (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b u v : Nat} (ha : P a) (hb : P b) (hu : P u) (hv : P v)
    (hab : a≠b) (huv : u≠v) (h : Difference P (((a:Int)-b)-((u:Int)-v))) :
    a=u ∨ b=v := by
  obtain ⟨p,q,hp,hq,eqv⟩ := h
  have same := hP [a,v,q] [b,u,p] (support _ ha hv hq) (support _ hb hu hp) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have am := same.mem_iff.mp (show a∈[a,v,q] by simp)
  have vm := same.mem_iff.mp (show v∈[a,v,q] by simp)
  have bm := same.mem_iff.mpr (show b∈[b,u,p] by simp)
  have um := same.mem_iff.mpr (show u∈[b,u,p] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at am vm bm um
  omega

/-- Every common neighbor of the two endpoints of a legal edge lies in one
of the two canonical translated or reflected copies through the edge. -/
theorem common_neighbor (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b : Nat} {x y z : Int} (ha : P a) (hb : P b) (hab : a≠b)
    (edge : y-x=(a:Int)-b) (xz : Difference P (z-x)) (zy : Difference P (z-y)) :
    (∃ u : Nat, P u ∧ z=x-b+u) ∨ (∃ v : Nat, P v ∧ z=x+a-v) := by
  rcases Classical.em (z=x) with h | h
  · exact Or.inl ⟨b,hb,by omega⟩
  obtain ⟨u,v,hu,hv,e⟩ := xz
  have hov : Difference P (((u:Int)-v)-((a:Int)-b)) := by
    have same : ((u:Int)-v)-((a:Int)-b)=z-y := by omega
    exact same ▸ zy
  rcases share_endpoint P hP hu hv ha hb (by omega) hab hov with eq | eq
  · exact Or.inr ⟨v,hv,by omega⟩
  · exact Or.inl ⟨u,hu,by omega⟩

/-- Pairwise rook adjacency on any index type forces one common coordinate. -/
theorem star {ι : Type} (a b : ι → Nat) (i₀ : ι)
    (compatible : ∀ i j, a i=a j ∨ b i=b j) :
    (∀ i, a i=a i₀) ∨ (∀ i, b i=b i₀) := by
  rcases Classical.em (∀ i, a i=a i₀) with h | h
  · exact Or.inl h
  · have witness : ∃ j, a j≠a i₀ := Classical.byContradiction (fun hn =>
      h (fun j => Classical.byContradiction (fun hj => hn ⟨j,hj⟩)))
    obtain ⟨j,hj⟩ := witness
    have hji := compatible j i₀
    apply Or.inr
    intro i
    have hi := compatible i i₀
    have hij := compatible i j
    omega

/-- Arbitrary cliques of distinct integer differences embed into a translate
or reflected translate. The index family need not be finite. -/
theorem clique_copy (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {ι : Type} (a b : ι → Nat) (i₀ : ι)
    (ha : ∀ i, P (a i)) (hb : ∀ i, P (b i)) (ne : ∀ i, a i≠b i)
    (legal : ∀ i j, Difference P (((a i:Int)-b i)-((a j:Int)-b j))) :
    (∀ i, (a i:Int)-b i=(a i₀:Int)-b i) ∨
    (∀ i, (a i:Int)-b i=(a i:Int)-b i₀) := by
  have shares := fun i j =>
    share_endpoint P hP (ha i) (hb i) (ha j) (hb j) (ne i) (ne j) (legal i j)
  rcases star a b i₀ shares with h | h
  · exact Or.inl (fun i => by rw [h i])
  · exact Or.inr (fun i => by rw [h i])

end Erdos41.DifferenceGraph
#print axioms Erdos41.DifferenceGraph.share_endpoint
#print axioms Erdos41.DifferenceGraph.common_neighbor
#print axioms Erdos41.DifferenceGraph.clique_copy
