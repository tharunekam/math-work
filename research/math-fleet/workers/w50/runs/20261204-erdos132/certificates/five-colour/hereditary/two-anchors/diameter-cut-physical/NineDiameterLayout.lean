import NineDiameterFrame
import NineCutBits

namespace Erdos132.NineDiameterLayout
open Finset
open Erdos132.CircleIncidence (Plane)
open NineDiameterPartition NineDiameterFrame PinnedIncidences

/-- A labelling of the physical side sets, prior to encoding any edge bits. -/
structure Layout (A : Finset Plane) (D : ℝ) where
  p : Fin 9 ≃ ↥A
  flag : Bool
  edge01 : dist (p 0 : Plane) (p 1 : Plane)=D
  edge02 : dist (p 0 : Plane) (p 2 : Plane)=D
  edge1 : dist (p 1 : Plane) (p (if flag then 3 else 2) : Plane)=D
  large : ∀ i j : Fin 9, 2≤i.val → i.val<6 → 2≤j.val → j.val<6 → i≠j →
    dist (p i : Plane) (p j : Plane)≠D
  little : ∀ i j : Fin 9, 6≤i.val → 6≤j.val → i≠j →
    dist (p i : Plane) (p j : Plane)≠D

theorem frame {A : Finset Plane} {D : ℝ} (L : Layout A D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (size : A.card=9) (dense : NoFive A D) :
    Nonempty (Frame A D) := by
  classical
  let pt := fun i : Fin 9 => (L.p i : Plane)
  have inject : Function.Injective pt := Subtype.val_injective.comp L.p.injective
  let hit := fun i j : Fin 9 => i≠j ∧ dist (pt i) (pt j)=D
  let graph := fun i j : Fin 9 => decide (hit i j)
  have exactly (x a b : Fin 9) (ab : a≠b) (xa : hit x a) (xb : hit x b) (j : Fin 9) :
      hit x j ↔ j=a ∨ j=b := by
    refine ⟨?_,?_⟩
    · intro hj
      by_contra! outside
      have nb {i : Fin 9} (h : hit x i) : pt i∈neighbors A (pt x) D :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨inject.ne h.1.symm,(L.p i).property⟩,h.2⟩
      have many : 2<(neighbors A (pt x) D).card := two_lt_card.mpr
        ⟨_,nb xa,_,nb xb,_,nb hj,inject.ne ab,inject.ne outside.1.symm,inject.ne outside.2.symm⟩
      exact (not_lt_of_ge (degree_at_most_two size upper dense (pt x) (L.p x).property)) many
    · rintro (rfl|rfl) <;> assumption
  have row (x a b : Fin 9) (ab : a≠b) (xa : hit x a) (xb : hit x b) (j : Fin 9) :
      graph x j=((j.val==a.val)||(j.val==b.val)) := by
    have e := exactly x a b ab xa xb j
    by_cases ja : j=a
    · simp [graph,e,ja]
    by_cases jb : j=b
    · simp [graph,e,jb]
    have da : j.val≠a.val := fun h => ja (Fin.ext h)
    have db : j.val≠b.val := fun h => jb (Fin.ext h)
    simp [graph,e,ja,jb,da,db]
  have sym (i j : Fin 9) : graph i j=graph j i := by
    have h : hit i j ↔ hit j i := and_congr ne_comm (by rw [dist_comm (pt i) (pt j)])
    simp [graph,h]
  have left (j : Fin 9) : graph 0 j=((j.val==1)||(j.val==2)) :=
    row 0 1 2 (by decide) ⟨by decide,L.edge01⟩ ⟨by decide,L.edge02⟩ j
  let t : Fin 9 := if L.flag then 3 else 2
  have tne : t≠0 ∧ t≠1 := by dsimp [t]; cases L.flag <;> decide
  have right (j : Fin 9) (j0 : j≠0) : graph 1 j=(j.val==(if L.flag then 3 else 2)) := by
    have r := row 1 0 t tne.1.symm ⟨by decide,(dist_comm _ _).trans L.edge01⟩ ⟨tne.2.symm,L.edge1⟩ j
    have d : j.val≠0 := fun h => j0 (Fin.ext h)
    cases fl : L.flag <;> simpa [t,fl,d] using r
  have big (i j : Fin 9) (li : 2≤i.val) (ui : i.val<6) (lj : 2≤j.val) (uj : j.val<6) :
      graph i j=false := by
    have no : ¬hit i j := fun h => L.large i j li ui lj uj h.1 h.2
    simp [graph,no]
  have small (i j : Fin 9) (li : 6≤i.val) (lj : 6≤j.val) : graph i j=false := by
    have no : ¬hit i j := fun h => L.little i j li lj h.1 h.2
    simp [graph,no]
  obtain ⟨q,matrix⟩ := NineCutBits.encode graph L.flag sym left right big small
  refine ⟨⟨L.p,q,?_⟩⟩
  intro i j
  change NineCut.adjacent q.val i.val j.val=true ↔ hit i j
  rw [matrix]
  exact decide_eq_true_iff

end Erdos132.NineDiameterLayout
#print axioms Erdos132.NineDiameterLayout.frame
