module
public import DiameterSeparation
public import SixRamseyComplement
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

public section
namespace Erdos132.DiameterSeparation
open Erdos132.PlanarGram Finset

private theorem sqDist_flip (a b : Plane) : sqDist a b=sqDist b a := by
  simp only [sqDist,dist_comm a b]

/-- Any six sites have three whose mutual distances are strictly below a common
upper bound. A diameter triangle, if present, rules out all edges in its complement. -/
theorem six_diameter_independent (A : Finset Plane) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y≤D)
    (p : Fin 6 → Plane) (pi : Function.Injective p) (pm : ∀ i, p i∈A) :
    ∃ i j k : Fin 6, i≠j ∧ i≠k ∧ j≠k ∧
      sqDist (p i) (p j)<D ∧ sqDist (p i) (p k)<D ∧ sqDist (p j) (p k)<D := by
  classical
  let E (i j : Fin 6) := sqDist (p i) (p j)=D
  have hits (i j k a b : Fin 6) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (u : E i j) (v : E i k) (w : E j k) (ab : a≠b)
      (ha : a≠i ∧ a≠j ∧ a≠k) (hb : b≠i ∧ b≠j ∧ b≠k) : ¬E a b := by
    intro hab
    let t : Fin 3 → Plane := ![p i,p j,p k]
    refine no_diameter_triangle_outside_edge A D bound (p a) (p b) t
      (pm _) (pm _) ?_ (pi.ne ab) hab ?_ ?_ ?_
    · intro r
      fin_cases r <;> exact pm _
    · intro r
      fin_cases r
      · exact pi.ne ha.1
      · exact pi.ne ha.2.1
      · exact pi.ne ha.2.2
    · intro r
      fin_cases r
      · exact pi.ne hb.1
      · exact pi.ne hb.2.1
      · exact pi.ne hb.2.2
    · intro r s rs
      fin_cases r <;> fin_cases s <;> first
        | exact (rs rfl).elim | exact u | exact v | exact w
        | exact (sqDist_flip _ _).trans u | exact (sqDist_flip _ _).trans v
        | exact (sqDist_flip _ _).trans w
  obtain ⟨i,j,k,ij,ik,jk,u,v,w⟩ := independent_triple_of_triangle_hits_edges E hits
  exact ⟨i,j,k,ij,ik,jk,lt_of_le_of_ne (bound _ (pm _) _ (pm _)) u,
    lt_of_le_of_ne (bound _ (pm _) _ (pm _)) v,lt_of_le_of_ne (bound _ (pm _) _ (pm _)) w⟩

/-- An isolated site in a seven-site diameter graph belongs to a set of four
sites without a diametral pair. The other three sites are distinct and are
chosen from the six remaining sites. -/
theorem seven_isolated_anchors (A : Finset Plane) (hcard : A.card=7) (D : ℝ)
    (bound : ∀ x ∈ A, ∀ y ∈ A, sqDist x y≤D) (o : Plane) (ho : o∈A)
    (iso : ∀ z ∈ A, z≠o → sqDist o z<D) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x≠o ∧ y≠o ∧ z≠o ∧ x≠y ∧ x≠z ∧ y≠z ∧
      sqDist o x<D ∧ sqDist o y<D ∧ sqDist o z<D ∧
      sqDist x y<D ∧ sqDist x z<D ∧ sqDist y z<D := by
  classical
  have h6 : (A.erase o).card=6 := by rw [card_erase_of_mem ho,hcard]
  let e := Finset.equivFinOfCardEq h6
  let p (i : Fin 6) : Plane := (e.symm i).val
  have inErase (i : Fin 6) : p i∈A.erase o := (e.symm i).property
  have pm (i : Fin 6) : p i∈A := (mem_erase.mp (inErase i)).2
  have other (i : Fin 6) : p i≠o := (mem_erase.mp (inErase i)).1
  have pi : Function.Injective p := fun _ _ h => e.symm.injective (Subtype.ext h)
  obtain ⟨i,j,k,ij,ik,jk,xy,xz,yz⟩ := six_diameter_independent A D bound p pi pm
  exact ⟨p i,pm _,p j,pm _,p k,pm _,other _,other _,other _,pi.ne ij,pi.ne ik,pi.ne jk,
    iso _ (pm _) (other _),iso _ (pm _) (other _),iso _ (pm _) (other _),xy,xz,yz⟩

end Erdos132.DiameterSeparation
#print axioms Erdos132.DiameterSeparation.six_diameter_independent
#print axioms Erdos132.DiameterSeparation.seven_isolated_anchors
