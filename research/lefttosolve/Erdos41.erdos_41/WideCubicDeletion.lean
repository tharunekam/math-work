module
prelude
public import WideCubicFibers
public import CrossingWeightedSum

@[expose] public section
namespace Erdos41.WideCubicDeletion
open CrossingBoxes CrossingWindow CrossingSharedValues CrossingLocalBudget WideCubicModel WideCubicFibers
open CubicDeletionBox (pick pick_mem pick_nodup union_bound)
open CubicDeletionCode (first second first_count second_count)

noncomputable def bad (A : Nat → Prop) (h m : Nat) : List Nat :=
  pick (fun i => m≤i ∧ ¬∃x,A x ∧ band h i x) (List.range (7*m+1))

theorem bad_mem {A : Nat → Prop} {h m i : Nat} :
    i∈bad A h m ↔ m≤i ∧ i≤7*m ∧ ¬∃x,A x ∧ band h i x := by
  rw [bad,pick_mem,List.mem_range]
  change (i<7*m+1 ∧ m≤i ∧ ¬∃x,A x ∧ band h i x) ↔ _
  constructor
  · rintro ⟨top,lo,n⟩; exact ⟨lo,by omega,n⟩
  · rintro ⟨lo,top,n⟩; exact ⟨by omega,lo,n⟩

def clean (A : Nat → Prop) (h m : Nat) (t : Triple) :=
  first m t∉bad A h m ∧ second m t∉bad A h m ∧ third A h m t∉bad A h m

noncomputable def kept (A : Nat → Prop) (h m r : Nat) := pick (clean A h m) (box m r)

/-- In every box each failed band accounts for at most 246mr tickets,
uniformly in the requested width and scale. -/
theorem deletion (A : Nat → Prop) {h m : Nat} (hp : 0<h) (mp : 0<m) (r : Nat) :
    m*m*r≤(kept A h m r).length+246*((bad A h m).length*(m*r)) := by
  let xs := box m r
  let bs := bad A h m
  let P := fun t : Triple => first m t∈bs
  let Q := fun t : Triple => second m t∈bs
  let R := fun t : Triple => third A h m t∈bs
  have bound := union_bound P Q R xs
  change xs.length≤(kept A h m r).length+(pick P xs).length+(pick Q xs).length+(pick R xs).length at bound
  have a := first_count bs m r (pick P xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have b := second_count bs m r (pick Q xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have c := third_count A bs hp mp r (pick R xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have total : bs.length*(m*r)+bs.length*(m*r)+bs.length*(m*(r*244))=246*(bs.length*(m*r)) := by grind only
  have len : xs.length=m*m*r := length_box m r
  change m*m*r≤(kept A h m r).length+246*(bs.length*(m*r))
  omega

theorem members (A : Nat → Prop) {h m r : Nat} (hp : 0<h) (mp : 0<m) (rm : r≤m)
    {t : Triple} (ht : t∈kept A h m r) : allThree A (record (sample A h) m t) := by
  have accepted (i : Nat) (lo : m≤i) (top : i≤7*m) (good : i∉bad A h m) : A (sample A h i) :=
    honest A (Classical.byContradiction (fun none => good (bad_mem.mpr ⟨lo,top,none⟩)))
  obtain ⟨ht,p,q,u⟩ := pick_mem.mp ht
  obtain ⟨a,b,s⟩ := t
  obtain ⟨am,bm,sr⟩ := mem_box.mp ht
  obtain ⟨_,after,lim,_,_⟩ := frame (inc A hp) mp am bm (horizon A hp mp)
  change 2*m+b<cindex A h m a b at after
  change cindex A h m a b≤6*m at lim
  refine ⟨accepted (m+a) (by omega) (by omega) p,accepted (2*m+b) (by omega) (by omega) q,?_⟩
  exact accepted (cindex A h m a b+s) (by omega) (by omega) u

end Erdos41.WideCubicDeletion
#print axioms Erdos41.WideCubicDeletion.deletion
#print axioms Erdos41.WideCubicDeletion.members
