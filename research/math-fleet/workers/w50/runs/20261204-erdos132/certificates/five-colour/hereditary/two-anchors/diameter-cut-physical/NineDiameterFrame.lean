import NineCutHamiltonian
import NineDiameterPartition
import NineDiameterPhysical

namespace Erdos132.NineDiameterFrame
open Finset
open Erdos132.CircleIncidence (Plane)
open NineDiameterPartition PinnedIncidences
open DiameterMatchingCrossings (separate side)
open NineCut (E)

structure Frame (A : Finset Plane) (D : ℝ) where
  p : Fin 9 ≃ ↥A
  code : Fin 8192
  edges : ∀ i j : Fin 9, E code.val i j ↔ i≠j ∧ dist (p i : Plane) (p j : Plane)=D

private theorem degrees {A : Finset Plane} {D : ℝ} (F : Frame A D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (size : A.card=9) (dense : NoFive A D) :
    ∀ x a b c : Fin 9, a≠b → a≠c → b≠c → E F.code.val x a → E F.code.val x b → E F.code.val x c → False := by
  have valinj : Function.Injective (fun i : Fin 9 => (F.p i : Plane)) :=
    Subtype.val_injective.comp F.p.injective
  intro x a b c ab ac bc ea eb ec
  have mem {y : Fin 9} (e : E F.code.val x y) : (F.p y : Plane)∈neighbors A (F.p x) D := by
    obtain ⟨ne,dist⟩ := (F.edges x y).mp e
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨valinj.ne ne.symm,(F.p y).property⟩,dist⟩
  have high : 2<(neighbors A (F.p x) D).card := two_lt_card.mpr
    ⟨_,mem ea,_,mem eb,_,mem ec,valinj.ne ab,valinj.ne ac,valinj.ne bc⟩
  exact (not_lt_of_ge (degree_at_most_two size upper dense (F.p x) (F.p x).property)) high

theorem admissible {A : Finset Plane} {D : ℝ} (F : Frame A D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (size : A.card=9) (dense : NoFive A D) :
    NineCut.Admissible F.code.val := by
  classical
  have inject : Function.Injective (fun i : Fin 9 => (F.p i : Plane)) :=
    Subtype.val_injective.comp F.p.injective
  refine ⟨degrees F upper size dense,?_,?_⟩
  · intro f inj independent
    let pts := fun i : Fin 5 => (F.p (f i) : Plane)
    let S := univ.image pts
    have i5 : Function.Injective pts := inject.comp (fun _ _ e => inj _ _ e)
    have inside : S⊆A := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (F.p _).property
    have free : Independent S D := by
      intro x hx y hy xy eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have ij : i≠j := fun e => xy (congrArg pts e)
      have bad := (F.edges (f i) (f j)).mpr ⟨fun e => ij (inj i j e),eq⟩
      change NineCut.adjacent F.code.val (f i).val (f j).val=true at bad
      rw [independent i j ij] at bad
      contradiction
    have n : S.card=5 := by simp [S,card_image_of_injective _ i5]
    have bound := dense S inside free
    omega
  · intro a b edge
    refine ⟨fun v => decide (0<side (F.p a) (F.p b) (F.p v)),?_⟩
    intro x y xa xb ya yb xy
    have neg := separate (F.p a).property (F.p b).property (F.p x).property (F.p y).property
      ((F.edges a b).mp edge).2 ((F.edges x y).mp xy).2 (inject.ne xa) (inject.ne xb)
      (inject.ne ya) (inject.ne yb) upper
    rcases mul_neg_iff.mp neg with ⟨hx,hy⟩ | ⟨hx,hy⟩
    all_goals first | exact by simp [hx,not_lt_of_ge hy.le] | exact by simp [hy,not_lt_of_ge hx.le]

theorem geometric_cycle {A : Finset Plane} {D : ℝ} (F : Frame A D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (size : A.card=9) (dense : NoFive A D) :
    ∃ p : Fin 9 ≃ ↥A, ∀ i j, NineCycleGeometry.neighbour i j →
      dist (NineDiameterPhysical.sites p i) (NineDiameterPhysical.sites p j)=D := by
  obtain ⟨s,inject,edge⟩ := NineCut.hamiltonian F.code (admissible F upper size dense)
  have inj : Function.Injective s := fun _ _ eq => inject _ _ eq
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective s ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨e.trans F.p,?_⟩
  intro i j adj
  rcases adj with rfl | rfl
  · exact ((F.edges _ _).mp (edge i)).2
  · exact (dist_comm _ _).trans ((F.edges _ _).mp (edge j)).2

theorem four_rare {A : Finset Plane} {D : ℝ} (F : Frame A D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (size : A.card=9) (dense : NoFive A D) :
    4≤(OMA.S_erdos_132.rareDistances A).card := by
  obtain ⟨p,edges⟩ := geometric_cycle F upper size dense
  exact NineDiameterPhysical.four_rare p D edges upper

end Erdos132.NineDiameterFrame
#print axioms Erdos132.NineDiameterFrame.admissible
#print axioms Erdos132.NineDiameterFrame.geometric_cycle
#print axioms Erdos132.NineDiameterFrame.four_rare
