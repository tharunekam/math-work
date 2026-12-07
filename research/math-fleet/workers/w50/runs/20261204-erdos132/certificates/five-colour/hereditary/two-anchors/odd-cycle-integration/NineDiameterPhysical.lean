import DiameterMatchingCrossings
import PinnedIncidences
import NineCycleFibers
import NineCyclePalette

namespace Erdos132.NineDiameterPhysical
open Finset
open OddDiameterChords NineCycleGeometry NineCycleFibers
open Erdos132.CircleIncidence (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

def coords (x : Plane) : Point := (x 0,x 1)

private theorem coordinates (x y : Plane) : sq (coords x) (coords y)=(dist x y)^2 := by
  rw [Erdos132.DiameterArc.dist_sq_coords]
  simp only [sq,q,coords,Prod.fst_sub,Prod.snd_sub] <;> ring

def sites {A : Finset Plane} (p : Fin 9 ≃ ↥A) (i : Fin 9) : Plane := (p i).val

theorem geometric_input {A : Finset Plane} (p : Fin 9 ≃ ↥A) (D : ℝ)
    (edge : ∀ i j, neighbour i j → dist (sites p i) (sites p j)=D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) :
    (∀ a b, neighbour a b → sq (coords (sites p b)) (coords (sites p a))=D^2) ∧
    (∀ a b x y, legal a b x y →
      orient (coords (sites p a)) (coords (sites p b)) (coords (sites p x)) *
      orient (coords (sites p a)) (coords (sites p b)) (coords (sites p y)) <0) := by
  constructor
  · intro a b adj
    rw [coordinates,dist_comm,edge a b adj]
  · intro a b x y adj
    obtain ⟨ab,xy,ax,ay,bx,by'⟩ := adj
    have injective : Function.Injective (sites p) := fun _ _ eq => p.injective (Subtype.ext eq)
    exact Erdos132.DiameterMatchingCrossings.separate (p a).property (p b).property
      (p x).property (p y).property (edge a b ab) (edge x y xy)
      (fun e => ax (injective e).symm) (fun e => bx (injective e).symm)
      (fun e => ay (injective e).symm) (fun e => by' (injective e).symm) upper

theorem degree {A : Finset Plane} (p : Fin 9 ≃ ↥A) (D d : ℝ)
    (edge : ∀ i j, neighbour i j → dist (sites p i) (sites p j)=D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) (i : Fin 9) :
    Erdos132.PinnedIncidences.deg A (sites p i) d≤2 := by
  classical
  let z := fun i => coords (sites p i)
  let B := atDistance (fun a b => sq (z a) (z b)) i (d^2)
  have src := geometric_input p D edge upper
  have hb : B.card≤2 := physical_degree_le_two z (D^2) (d^2) src.1 src.2 i
  have sub : Erdos132.PinnedIncidences.neighbors A (sites p i) d ⊆ B.image (sites p) := by
    intro y hy
    obtain ⟨inA,len⟩ := mem_filter.mp hy
    obtain ⟨ne,inside⟩ := mem_erase.mp inA
    let j := p.symm ⟨y,inside⟩
    have eq : sites p j=y := congrArg Subtype.val (p.apply_symm_apply ⟨y,inside⟩)
    have ji : j≠i := by
      intro ij
      exact ne (eq.symm.trans (congrArg (sites p) ij))
    apply mem_image.mpr
    refine ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ji,mem_univ _⟩,?_⟩,eq⟩
    change sq (coords (sites p i)) (coords (sites p j))=d^2
    rw [coordinates,eq,len]
  exact (card_le_card sub).trans (card_image_le.trans hb)

theorem all_rare {A : Finset Plane} (p : Fin 9 ≃ ↥A) (D d : ℝ)
    (edge : ∀ i j, neighbour i j → dist (sites p i) (sites p j)=D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) : pairMultiplicity A d≤A.card := by
  classical
  have at_vertex (x : Plane) (hx : x ∈ A) : Erdos132.PinnedIncidences.deg A x d≤2 := by
    let i := p.symm ⟨x,hx⟩
    have eq : sites p i=x := congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    rw [←eq]
    exact degree p D d edge upper i
  have h : (∑ x ∈ A, Erdos132.PinnedIncidences.deg A x d) ≤ ∑ _x ∈ A, (2 : ℕ) :=
    Finset.sum_le_sum at_vertex
  have eq := (Erdos132.PinnedIncidences.column A d).trans (Erdos132.PinnedIncidences.twice_multiplicity A d)
  rw [eq] at h
  have bounded : 2*pairMultiplicity A d ≤ A.card*2 := by simpa using h
  omega

theorem four_rare {A : Finset Plane} (p : Fin 9 ≃ ↥A) (D : ℝ)
    (edge : ∀ i j, neighbour i j → dist (sites p i) (sites p j)=D)
    (upper : ∀ x ∈ A, ∀ y ∈ A, dist x y≤D) :
    4≤(OMA.S_erdos_132.rareDistances A).card := by
  classical
  let f := fun j : Fin 4 => dist (sites p 0) (sites p (row 0 false j))
  have geom := geometric_input p D edge upper
  have strict := row_injective _ (physical_steps (fun i => coords (sites p i)) (D^2) geom.1 geom.2) 0 false
  have unique : Function.Injective f := by
    intro i j e
    apply strict
    exact (coordinates _ _).trans ((congrArg (fun r : ℝ => r^2) e).trans (coordinates _ _).symm)
  have different : ∀ j : Fin 4, row 0 false j≠0 := by decide +kernel
  have range : Finset.univ.image f⊆OMA.S_erdos_132.rareDistances A := by
    intro d hd
    obtain ⟨j,_,eq⟩ := mem_image.mp hd
    have p_ne : sites p 0≠sites p (row 0 false j) := fun h =>
      different j (p.injective (Subtype.ext h.symm))
    have occur : d ∈ A.offDiag.image (fun q => dist q.1 q.2) := mem_image.mpr
      ⟨(sites p 0,sites p (row 0 false j)),mem_offDiag.mpr ⟨(p 0).property,(p _).property,p_ne⟩,eq⟩
    exact mem_filter.mpr ⟨occur,Erdos132.CollinearRare.realized_pos occur,all_rare p D d edge upper⟩
  have compared := card_le_card range
  rw [card_image_of_injective _ unique] at compared
  simpa only [card_univ,Fintype.card_fin] using compared

end Erdos132.NineDiameterPhysical
#print axioms Erdos132.NineDiameterPhysical.geometric_input
#print axioms Erdos132.NineDiameterPhysical.degree
#print axioms Erdos132.NineDiameterPhysical.all_rare
#print axioms Erdos132.NineDiameterPhysical.four_rare
