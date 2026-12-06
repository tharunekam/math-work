module
prelude
public import FrontierRankCapacity

@[expose] public section
namespace Erdos41.FrontierPairColoring
open PrefixTransplant RootedFrontier FrontierRankCapacity

/-- The candidate graph uses the smaller point as a temporary extension.
Every actual pair in every supported increasing suffix passes this test. -/
theorem pair_open {P : Nat → Prop} (B3 : B3 P) (row : List Nat) (old : Supported P row)
    (x y : Nat) (sx : P x) (sy : P y) (xy : x<y) (above : ∀a∈row,a<y) :
    openAt (x::row) y=true := by
  apply open_of_supported B3 _ _ y sy _
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact sx
    · exact old _ ht
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact xy
    · exact above _ ht

/-- A proper coloring at ANY intermediate deadline supplies an upper bound
for the number of future terms before that deadline. The palette can be
computed by any algorithm; its soundness hypotheses are explicit. -/
theorem necessary {P : Nat → Prop} (B3 : B3 P)
    (deadline : Nat → Nat) (mono : ∀i j,i≤j → deadline i≤deadline j)
    (depth : Nat) (row tail : List Nat) (old : Supported P row) (new : Supported P tail)
    (fit : Follows deadline depth row tail) (j : Nat) (length : j≤tail.length)
    (color : Nat → Nat) (palette : List Nat)
    (covers : ∀x∈pool row (deadline (depth+j)),color x∈palette)
    (separates : ∀x∈pool row (deadline (depth+j)),∀y∈pool row (deadline (depth+j)),
      x<y → openAt (x::row) y=true → color x≠color y) :
    j≤palette.length := by
  have state := later deadline depth row tail fit
  have sub := take_subset_pool B3 deadline mono depth row tail old new fit j
  have coded : ((tail.take j).map color).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ state.2.take
    intro x y hx hy xy
    have xt := List.mem_of_mem_take hx
    have yt := List.mem_of_mem_take hy
    exact separates x (sub hx) y (sub hy) xy
      (pair_open B3 row old x y (new x xt) (new y yt) xy (fun a ha => state.1 a ha y yt))
  have inside : (tail.take j).map color ⊆ palette := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    exact covers x (sub hx)
  have result := coded.length_le_of_subset inside
  simpa only [List.length_map,List.length_take,Nat.min_eq_left length] using result

end Erdos41.FrontierPairColoring
#print axioms Erdos41.FrontierPairColoring.necessary
