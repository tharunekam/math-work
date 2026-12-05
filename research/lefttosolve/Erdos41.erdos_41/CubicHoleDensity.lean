module
prelude
public import CubicDeletionBox
public import CrossingWeightedSum

@[expose] public section
namespace Erdos41.CubicHoleDensity
open CrossingBoxes CrossingHorizon CrossingWindow CrossingLocalBudget CrossingScaleGeometry
open CrossingWeightedSum CubicComparison CubicHoleMultiplicative CubicDeletionBox

/-- Any list containing every failed band in the relevant comparison window
must have length at least the base scale divided by the single-index cost. -/
theorem cover_lower (A : Nat → Prop) (valid : ListTripleBridge.Unique A) (bad : List Nat)
    {h M : Nat} (hp : 0<h) (mp : 0<M)
    (sup : ∀i,base (stages h) M≤i → i≤finalIndex h M → i∉bad → A (sample A h i)) :
    base (stages h) M≤cost h*bad.length := by
  let L := stages h
  let m := width L M
  let r := offsets L
  let X := volume L M
  let K := cost h*bad.length
  let ys := fun j => kept A bad h (m j) (r j)
  let tickets := family (List.range L) ys
  have nd : tickets.Nodup := distinct_family List.nodup_range (fun j _ => pick_nodup _ (distinct_box (m j) (r j)))
  have sub (z : Ticket) (hz : z∈tickets) : z∈catalog L m r := by
    obtain ⟨j,t⟩ := z
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    exact mem_family.mpr ⟨jL,(pick_mem.mp ht).1⟩
  have actual (z : Ticket) (hz : z∈tickets) : allThree A (record (sample A h) (m z.1) z.2) := by
    obtain ⟨j,t⟩ := z
    obtain ⟨jL,ht⟩ := mem_family.mp hz
    have small := List.mem_range.mp jL
    have w := width_bounds L M j (Nat.le_of_lt small)
    apply CubicDeletionBox.members A bad hp (positive mp j) (cap mp j) _ ht
    intro i lo top clean
    exact sup i (Nat.le_trans w.1 lo) (Nat.le_trans top (Nat.mul_le_mul_left 7 w.2)) clean
  have shared := retained A (sample A h) (G h) 6 L X m r (inc A hp) valid (gaps A hp)
    (fun _ pos => horizon A hp pos) (fun j _ => positive mp j) (fun j _ => cap mp j)
    (count L M) (fun i j lt _ => separate L M i j lt) tickets nd sub actual
  change (family (List.range L) ys).length≤2*(budget h*X)+1 at shared
  rw [family_total] at shared
  have losses (j : Nat) (lt : j<L) : X≤(ys j).length+K*weight L M j := by
    have a := deletion A bad hp (positive (L:=L) mp j) (r j)
    change m j*m j*r j≤(ys j).length+K*weight L M j at a
    rwa [count L M j lt] at a
  have raw := combine (fun j => (ys j).length) (weight L M) L X K losses
  have up := Nat.mul_le_mul_left K (geometric_sum L M)
  have reorder : K*(2*weight L M 0)=2*(K*weight L M 0) := by ac_rfl
  rw [reorder] at up
  change (2*budget h+3)*X≤CrossingWeightedSum.total (fun j => (ys j).length) L+K*CrossingWeightedSum.total (weight L M) L at raw
  rw [Nat.add_mul,Nat.mul_assoc] at raw
  have posX : 0<X := volume_pos mp
  have scaled : X≤K*weight L M 0 := by omega
  change volume L M≤K*weight L M 0 at scaled
  rw [volume_eq] at scaled
  exact Nat.le_of_mul_le_mul_right scaled (weight_pos mp)

noncomputable def failed (A : Nat → Prop) (h M : Nat) : List Nat :=
  pick (fun i => base (stages h) M≤i ∧ ¬∃x,A x ∧ band h i x) (List.range (finalIndex h M+1))

def empty (A : Nat → Prop) (h k : Nat) := ∀x,A x → k^3≤x → (k+h)^3≤x

noncomputable def starts (A : Nat → Prop) (h M : Nat) : List Nat :=
  pick (fun k => M≤k ∧ empty A h k) (List.range (factor h*M+1))

theorem starts_mem {A : Nat → Prop} {h M k : Nat} :
    k∈starts A h M ↔ M≤k ∧ k≤factor h*M ∧ empty A h k := by
  rw [starts,pick_mem,List.mem_range]
  change (k<factor h*M+1 ∧ M≤k ∧ empty A h k) ↔ _
  constructor
  · rintro ⟨top,lo,mem⟩; exact ⟨lo,by omega,mem⟩
  · rintro ⟨lo,top,mem⟩; exact ⟨by omega,lo,mem⟩

theorem scale (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat} (hp : 0<h) (mp : 0<M) :
    M≤cost h*(starts A h M).length := by
  let bad := failed A h M
  have sup (i : Nat) (lo : base (stages h) M≤i) (top : i≤finalIndex h M) (not_bad : i∉bad) :
      A (sample A h i) := by
    apply honest A
    apply Classical.byContradiction
    intro missing
    exact not_bad (pick_mem.mpr ⟨List.mem_range.mpr (by omega),lo,missing⟩)
  have forced := cover_lower A valid bad hp mp sup
  have nd : bad.Nodup := pick_nodup _ List.nodup_range
  have map (i : Nat) (hi : i∈bad) : start h i∈starts A h M := by
    obtain ⟨top,lo,missing⟩ := pick_mem.mp hi
    have bound := List.mem_range.mp top
    have htop : i≤finalIndex h M := by omega
    have upper := Nat.mul_le_mul_left (h+1) htop
    have eq : (h+1)*finalIndex h M=factor h*M := by dsimp [finalIndex,factor,base]; ac_rfl
    rw [eq] at upper
    apply starts_mem.mpr
    refine ⟨Nat.le_trans (lower_base (stages h) M) (Nat.le_trans lo (Nat.le_mul_of_pos_left i (Nat.succ_pos _))),upper,?_⟩
    intro x hx above
    exact Nat.le_of_not_gt (fun below => missing ⟨x,hx,above,below⟩)
  have one (i j : Nat) (eq : start h i=start h j) : i=j := by
    apply Nat.le_antisymm
    · exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq) (Nat.succ_pos _)
    · exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq eq.symm) (Nat.succ_pos _)
  have counts := CubicDeletionCode.injection bad (starts A h M) (start h) nd map (fun i j _ _ => one i j)
  exact Nat.le_trans (lower_base (stages h) M) (Nat.le_trans forced (Nat.mul_le_mul_left (cost h) counts))

end Erdos41.CubicHoleDensity
#print axioms Erdos41.CubicHoleDensity.cover_lower
#print axioms Erdos41.CubicHoleDensity.scale
