import PlanarGram
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Erdos132.RealResidueGram
open Matrix Erdos132.PlanarGram
open scoped BigOperators

def centered {ι R : Type*} [Ring R] (D : ι→ι→R) (o : ι) (row col : Fin 5→ι) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of (fun i j => D (row i) o+D (col j) o-D (row i) (col j))

/-- Every five-by-five minor of the centered difference of two actual
Euclidean plane tables vanishes after arbitrary scalar specialization.
The coefficient ring may have many noninjective residue maps. Only
its original realization in the reals is required to be injective. -/
theorem five_minor {ι R S : Type*} [CommRing R] [CommRing S]
    (realize : R →+* ℝ) (injective : Function.Injective realize) (reduce : R →+* S)
    (A B : ι→Plane) (D : ι→ι→R) {scale : ℝ} (ns : scale≠0)
    (difference : ∀i j, scale*realize (D i j)=sqDist (B i) (B j)-sqDist (A i) (A j))
    (o : ι) (row col : Fin 5→ι) :
    ((centered D o row col).map reduce).det=0 := by
  classical
  let H := centered D o row col
  let L : Matrix (Fin 5) (Fin 4) ℝ := Matrix.of fun i =>
    ![B (row i) 0-B o 0,B (row i) 1-B o 1,A (row i) 0-A o 0,A (row i) 1-A o 1]
  let C : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun t j =>
    ![2*(B (col j) 0-B o 0),2*(B (col j) 1-B o 1),
      -2*(A (col j) 0-A o 0),-2*(A (col j) 1-A o 1)] t
  have factor : scale • (H.map realize)=L*C := by
    ext i j
    have r := difference (row i) o
    have c := difference (col j) o
    have rc := difference (row i) (col j)
    simp only [sqDist_coords] at r c rc
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,H,centered,Matrix.of_apply,
      map_sub,map_add,Matrix.mul_apply,Fin.sum_univ_four,L,C]
    change scale*(realize (D (row i) o)+realize (D (col j) o)-realize (D (row i) (col j)))=
      (B (row i) 0-B o 0)*(2*(B (col j) 0-B o 0))+
      (B (row i) 1-B o 1)*(2*(B (col j) 1-B o 1))+
      (A (row i) 0-A o 0)*(-2*(A (col j) 0-A o 0))+
      (A (row i) 1-A o 1)*(-2*(A (col j) 1-A o 1))
    linear_combination r+c-rc
  have det_zero : (L*C).det=0 := by
    by_contra nz
    have full := Matrix.rank_of_det_ne_zero nz
    have bound := (Matrix.rank_mul_le_left L C).trans L.rank_le_width
    simp only [Fintype.card_fin] at full
    omega
  rw [←factor,Matrix.det_smul] at det_zero
  have real_zero := (mul_eq_zero.mp det_zero).resolve_left (pow_ne_zero _ ns)
  have base_zero : H.det=0 := injective ((realize.map_det H).trans (real_zero.trans (map_zero realize).symm))
  change (H.map reduce).det=0
  rw [←reduce.map_det,base_zero,map_zero]

end Erdos132.RealResidueGram
#print axioms Erdos132.RealResidueGram.five_minor
