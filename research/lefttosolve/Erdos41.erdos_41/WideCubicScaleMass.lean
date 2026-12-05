module
prelude
public import WideCubicDeletion

@[expose] public section
namespace Erdos41.WideCubicScaleMass
open CrossingBoxes CrossingWindow CrossingLocalBudget CrossingScaleGeometry CrossingWeightedSum
open CubicDeletionBox (pick_mem pick_nodup)
open WideCubicModel WideCubicDeletion

def budget (h : Nat) := G h*(6+1)^2
def levels (h : Nat) := 4*budget h+4

/-- Uniform-in-width finite logarithmic mass estimate. Dividing every
summand by the common box volume turns its weight into 1 / width. -/
theorem mass (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat} (hp : 0<h) (mp : 0<M) :
    let L := levels h
    L*volume L M≤492*total (fun j => (bad A h (width L M j)).length*weight L M j) L := by
  let L := levels h
  let m := width L M
  let r := offsets L
  let X := volume L M
  let ys := fun j => kept A h (m j) (r j)
  let tickets := family (List.range L) ys
  let loss := fun j => (bad A h (m j)).length*weight L M j
  have nd : tickets.Nodup := distinct_family List.nodup_range (fun j _ => pick_nodup _ (distinct_box (m j) (r j)))
  have sub (z : Ticket) (hz : z∈tickets) : z∈catalog L m r := by
    obtain ⟨j,t⟩ := z
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    exact mem_family.mpr ⟨jL,(pick_mem.mp ht).1⟩
  have active (z : Ticket) (hz : z∈tickets) : allThree A (record (sample A h) (m z.1) z.2) := by
    obtain ⟨j,t⟩ := z
    obtain ⟨_,ht⟩ := mem_family.mp hz
    exact members A hp (positive (L:=L) mp j) (cap mp j) ht
  have shared := retained A (sample A h) (G h) 6 L X m r (inc A hp) valid (gaps A hp)
    (fun _ pos => horizon A hp pos) (fun j _ => positive mp j) (fun j _ => cap mp j)
    (count L M) (fun i j lt _ => separate L M i j lt) tickets nd sub active
  change (family (List.range L) ys).length≤2*(budget h*X)+1 at shared
  rw [family_total] at shared
  have each (j : Nat) (jl : j<L) : X≤(ys j).length+246*loss j := by
    have value := deletion A hp (positive (L:=L) mp j) (r j)
    change m j*m j*r j≤(ys j).length+246*loss j at value
    rwa [count L M j jl] at value
  have all := combine (fun j => (ys j).length) loss L X 246 each
  change (4*budget h+4)*X≤total (fun j => (ys j).length) L+246*total loss L at all
  change (4*budget h+4)*X≤492*total loss L
  rw [Nat.add_mul,Nat.mul_assoc] at all ⊢
  have positiveX : 0<X := volume_pos mp
  omega

end Erdos41.WideCubicScaleMass
#print axioms Erdos41.WideCubicScaleMass.mass
