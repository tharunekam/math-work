import CircleChordProgressions
import RhombusPolarization

namespace Erdos132.CyclicRimGeometry

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.RhombusPolarization (Plane Realizes key)
open Erdos132.CircleChordProgressions (sq_pos consecutive segment)

def complex (p : Plane) : ℂ := ⟨p 0,p 1⟩

theorem complex_injective : Function.Injective complex := by
  intro p q same
  ext i
  fin_cases i
  · exact congrArg Complex.re same
  · exact congrArg Complex.im same

theorem distance_coordinates (p q : Plane) : Erdos132.CircleChordProgressions.sq (complex p-complex q)=(dist p q)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] <;> rfl

theorem sq_sub_comm (a b : ℂ) : Erdos132.CircleChordProgressions.sq (a-b)=Erdos132.CircleChordProgressions.sq (b-a) := by
  simp only [Erdos132.CircleChordProgressions.sq,Complex.sub_re,Complex.sub_im]
  ring

theorem measured {word : ℕ} (f : Vertex ↪ Plane) (v : ℕ→ℝ) (real : Realizes word f v)
    (centre : ℂ) (i j : Vertex) :
    Erdos132.CircleChordProgressions.sq ((complex (f i)-centre)-(complex (f j)-centre))=v (key word i j) := by
  rw [show (complex (f i)-centre)-(complex (f j)-centre)=complex (f i)-complex (f j) by abel]
  exact (distance_coordinates _ _).trans (real i j)

private theorem finite_coordinate_sum (x : ℝ) (a : Vertex→ℝ) :
    (∑ i : Vertex, (x-a i)^2)=13*x^2-2*x*(∑ i : Vertex, a i)+(∑ i : Vertex, (a i)^2) := by
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←mul_sum]
  simp <;> ring

/-- A constant row sum of the squared-distance matrix puts all thirteen
sites on the circle about their barycentre. -/
theorem barycentre (z : Vertex ↪ ℂ) (mass : ℝ)
    (balanced : ∀ i, (∑ k : Vertex, Erdos132.CircleChordProgressions.sq (z i-z k))=mass) :
    ∃ C : ℂ, ∃ R : ℝ, 0<R ∧ ∀ i, Erdos132.CircleChordProgressions.sq (z i-C)=R := by
  let C : ℂ := ⟨(∑ k : Vertex,(z k).re)/13,(∑ k : Vertex,(z k).im)/13⟩
  let R := Erdos132.CircleChordProgressions.sq (z 0-C)
  have radial (i : Vertex) : Erdos132.CircleChordProgressions.sq (z i-C)=R := by
    have h := (balanced i).trans (balanced 0).symm
    simp only [Erdos132.CircleChordProgressions.sq,Complex.sub_re,Complex.sub_im,sum_add_distrib,finite_coordinate_sum] at h
    change ((z i).re-(∑ k : Vertex,(z k).re)/13)^2+((z i).im-(∑ k : Vertex,(z k).im)/13)^2=
      ((z 0).re-(∑ k : Vertex,(z k).re)/13)^2+((z 0).im-(∑ k : Vertex,(z k).im)/13)^2
    linear_combination (1/13:ℝ)*h
  have positive : 0<R := by
    by_contra! bad
    have all (i : Vertex) : z i=C := by
      by_contra ne
      exact (not_lt_of_ge bad) ((sq_pos (sub_ne_zero.mpr ne)).trans_eq (radial i))
    exact (by decide : (0:Vertex)≠1) (z.injective ((all 0).trans (all 1).symm))
  exact ⟨C,R,positive,radial⟩

/-- Equiradial sites on an injectively advancing equichord chain have a
single complex ratio. No orientation of the chain has to be selected. -/
theorem equichord_segment (z : ℕ→ℂ) (top : ℕ) {R d : ℝ} (positive : 0<R)
    (norms : ∀ k≤top, Erdos132.CircleChordProgressions.sq (z k)=R)
    (chords : ∀ k, k+1≤top → Erdos132.CircleChordProgressions.sq (z k-z (k+1))=d)
    (noback : ∀ k, k+2≤top → z k≠z (k+2)) :
    ∀ k≤top, z k=z 0*(z 1/z 0)^k := by
  have nz (k : ℕ) (bound : k≤top) : z k≠0 := by
    intro zero
    have r := norms k bound
    rw [zero] at r
    simp [Erdos132.CircleChordProgressions.sq] at r
    linarith
  apply segment z top nz
  intro k across
  apply consecutive (nz (k+1) (by omega)) (noback k across)
  · exact (norms k (by omega)).trans (norms (k+1) (by omega)).symm
  · exact (norms (k+2) across).trans (norms (k+1) (by omega)).symm
  · exact (chords k (by omega)).trans ((sq_sub_comm _ _).trans (chords (k+1) across)).symm

end Erdos132.CyclicRimGeometry
#print axioms Erdos132.CyclicRimGeometry.measured
#print axioms Erdos132.CyclicRimGeometry.barycentre
#print axioms Erdos132.CyclicRimGeometry.equichord_segment
