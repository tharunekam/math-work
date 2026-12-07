import OddDiameterConnected
import OddDiameterPhysical

namespace Erdos132.OddDiameterDichotomy
open Finset
open Erdos132.CircleIncidence (Plane)
open OddDiameterPartition OddDiameterConnected

/-- Convert the genuine spanning walk to a residue-indexed enumeration.
The wrap from the last residue uses the walk's original closing edge. -/
theorem order {m : Nat} (hm : 1≤m) {A : Finset Plane} {D : ℝ}
    (size : A.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) :
    ∃ p : ZMod (2*m+1) ≃ ↥A, ∀ i : ZMod (2*m+1), dist (p i : Plane) (p (i+1) : Plane)=D := by
  classical
  obtain ⟨u,w,H⟩ := spanning_cycle hm size upper dense
  have length : w.length=2*m+1 := by simpa [size] using H.length_eq
  let reg (i : ZMod (2*m+1)) := w.getVert i.val
  have sur : Function.Surjective reg := by
    intro x
    obtain ⟨i,at_x⟩ := H.isHamiltonian_tail.getVert_surjective x
    rw [SimpleGraph.Walk.getVert_tail] at at_x
    by_cases under : i+1<2*m+1
    · refine ⟨((i+1:Nat):ZMod (2*m+1)),?_⟩
      change w.getVert (((i+1:Nat):ZMod (2*m+1)).val)=x
      rw [ZMod.val_natCast_of_lt under]
      exact at_x
    · have h : w.length≤i+1 := by omega
      rw [w.getVert_of_length_le h] at at_x
      refine ⟨0,?_⟩
      simpa [reg] using at_x
  let t : ↥A ≃ ZMod (2*m+1) := Finset.equivFinOfCardEq size
  have ri : Function.Injective (t ∘ reg) := Finite.injective_iff_surjective.mpr (t.surjective.comp sur)
  let p := Equiv.ofBijective reg ⟨fun _ _ e => ri (congrArg t e),sur⟩
  refine ⟨p,?_⟩
  intro j
  have jlt := ZMod.val_lt j
  have step := w.adj_getVert_succ (by omega : j.val<w.length)
  have one : (1:ZMod (2*m+1)).val=1 := by rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have idx : (j+1).val=(j.val+1)%(2*m+1) := by rw [ZMod.val_add,one]
  have edge : (graph A D).Adj (reg j) (reg (j+1)) := by
    change (graph A D).Adj (w.getVert j.val) (w.getVert (j+1).val)
    rw [idx]
    by_cases below : j.val+1<2*m+1
    · rw [Nat.mod_eq_of_lt below]; exact step
    · have last : j.val+1=2*m+1 := by omega
      rw [last,Nat.mod_self,w.getVert_zero]
      rw [last,←length,w.getVert_length] at step
      exact step
  exact edge.2

theorem all_rare_of_dense {m : Nat} (hm : 2≤m) {A : Finset Plane} {D : ℝ}
    (size : A.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (dense : Dense m A D) :
    (∀ d : ℝ, OMA.S_erdos_132.pairMultiplicity A d≤A.card) ∧ m≤(OMA.S_erdos_132.rareDistances A).card := by
  obtain ⟨p,arc⟩ := order (by omega) size upper dense
  exact ⟨OddDiameterPhysical.every_distance_rare hm p D arc upper,OddDiameterPhysical.half_rare hm p D arc upper⟩

/-- Every odd finite planar set of size at least five either contains a
strictly larger-than-half subset omitting its diameter, or every radius has
at most |A| pairs and at least (|A|−1)/2 radii occur. -/
theorem dichotomy {m : Nat} (hm : 2≤m) {A : Finset Plane} {D : ℝ}
    (size : A.card=2*m+1) (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) :
    (∃ B⊆A, B.card=m+1 ∧ Independent B D) ∨
    ((∀ d : ℝ, OMA.S_erdos_132.pairMultiplicity A d≤A.card) ∧ m≤(OMA.S_erdos_132.rareDistances A).card) := by
  classical
  by_cases dense : Dense m A D
  · exact Or.inr (all_rare_of_dense hm size upper dense)
  · left
    unfold Dense at dense
    push_neg at dense
    obtain ⟨S,sub,free,lo⟩ := dense
    obtain ⟨B,small,n⟩ := Finset.exists_subset_card_eq (by omega : m+1≤S.card)
    exact ⟨B,small.trans sub,n,fun x hx y hy => free x (small hx) y (small hy)⟩

end Erdos132.OddDiameterDichotomy
#print axioms Erdos132.OddDiameterDichotomy.order
#print axioms Erdos132.OddDiameterDichotomy.all_rare_of_dense
#print axioms Erdos132.OddDiameterDichotomy.dichotomy
