import TwoRingGeometry
import Mathlib.Data.Fintype.EquivFin

namespace Erdos132.PinnedIncidences

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

noncomputable def neighbors (A : Finset Plane) (x : Plane) (d : ℝ) : Finset Plane :=
  (A.erase x).filter (fun y => dist x y=d)

noncomputable def deg (A : Finset Plane) (x : Plane) (d : ℝ) : ℕ := (neighbors A x d).card

noncomputable def edges (A : Finset Plane) (d : ℝ) : Finset (Plane × Plane) :=
  A.offDiag.filter (fun p => dist p.1 p.2=d)

theorem row (A : Finset Plane) {x : Plane} (hx : x∈A) :
    ∑ d ∈ spectrum A, deg A x d = A.card-1 := by
  have found (y : Plane) (hy : y∈A.erase x) : dist x y ∈ spectrum A := by
    obtain ⟨ne,yA⟩ := mem_erase.mp hy
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,yA,ne.symm⟩,rfl⟩
  exact (card_eq_sum_card_fiberwise found).symm.trans (card_erase_of_mem hx)

theorem column (A : Finset Plane) (d : ℝ) :
    ∑ x ∈ A, deg A x d = (edges A d).card := by
  classical
  have ends : ∀ p ∈ edges A d, p.1 ∈ A :=
    fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) ends]
  apply sum_congr rfl
  intro x hx
  symmetric
  apply card_bij (fun p _ => p.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨hE,eq⟩ := mem_filter.mp h
    obtain ⟨off,len⟩ := mem_filter.mp hE
    obtain ⟨_,bA,ne⟩ := mem_offDiag.mp off
    change a=x at eq
    subst a
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,bA⟩,len⟩
  · intro p hp q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  · intro y hy
    obtain ⟨inside,len⟩ := mem_filter.mp hy
    obtain ⟨ne,yA⟩ := mem_erase.mp inside
    exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,yA,ne.symm⟩,len⟩,rfl⟩,rfl⟩

private noncomputable def rank (A : Finset Plane) (x : Plane) : ℕ :=
  if hx : x∈A then ((Fintype.equivFin ↥A) ⟨x,hx⟩).val else 0

private theorem rank_inj {A : Finset Plane} {x y : Plane} (hx : x∈A) (hy : y∈A)
    (eq : rank A x=rank A y) : x=y := by
  simp only [rank,dif_pos hx,dif_pos hy] at eq
  exact congrArg Subtype.val ((Fintype.equivFin ↥A).injective (Fin.ext eq))

private theorem swap_mem {A : Finset Plane} {d : ℝ} {p : Plane × Plane} (h : p∈edges A d) :
    p.swap ∈ edges A d := by
  obtain ⟨off,len⟩ := mem_filter.mp h
  obtain ⟨a,b,ne⟩ := mem_offDiag.mp off
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨b,a,ne.symm⟩,(dist_comm p.2 p.1).trans len⟩

/-- The directed edge table contains exactly two orientations for every
unordered edge. A finite enumeration fixes the orientation without using
a global order on the Euclidean plane. -/
theorem twice_multiplicity (A : Finset Plane) (d : ℝ) :
    (edges A d).card = 2*pairMultiplicity A d := by
  classical
  let E := edges A d
  let up (p : Plane × Plane) := rank A p.1 < rank A p.2
  have ranked {p : Plane × Plane} (h : p∈E) : rank A p.1 ≠ rank A p.2 := by
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp (mem_filter.mp h).1
    exact fun eq => ne (rank_inj a b eq)
  have flip : (E.filter up).card = (E.filter (fun p => ¬up p)).card := by
    apply card_bij (fun p _ => p.swap)
    · intro p hp
      obtain ⟨inside,lt⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨swap_mem inside,not_lt_of_ge (le_of_lt lt)⟩
    · intro p _ q _ eq
      exact Prod.swap_injective eq
    · intro p hp
      obtain ⟨inside,nlt⟩ := mem_filter.mp hp
      have ne := ranked inside
      change ¬ rank A p.1 < rank A p.2 at nlt
      have lt : rank A p.2 < rank A p.1 := by omega
      exact ⟨p.swap,mem_filter.mpr ⟨swap_mem inside,lt⟩,Prod.swap_swap p⟩
  have split := card_filter_add_card_filter_not (s:=E) up
  change E.card = 2*(E.card/2)
  omega

end Erdos132.PinnedIncidences
#print axioms Erdos132.PinnedIncidences.row
#print axioms Erdos132.PinnedIncidences.column
#print axioms Erdos132.PinnedIncidences.twice_multiplicity
