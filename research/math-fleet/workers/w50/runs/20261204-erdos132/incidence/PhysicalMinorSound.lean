import PhysicalMinorCertificate
import RealResidueGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.PhysicalMinorSound
open Matrix Erdos132.PlanarGram Erdos132.PhysicalMinorCertificate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The small integer determinant evaluated in every finite certificate is
exactly the matrix determinant, for arbitrary integer entries. -/
theorem determinant (a : Nat→Nat→Int) :
    det5 a=(Matrix.of (fun i j : Fin 5 => a i.val j.val)).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four,
    Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply]
  unfold det5
  ring

/-- The exact integer remainder accepted for any one witness is incompatible
with a zero determinant in the prime field. -/
theorem modulus (a : Nat→Nat→Int) (H : Matrix (Fin 5) (Fin 5) (ZMod 3))
    (same : ∀i j : Fin 5, (a i.val j.val : ZMod 3)=H i j) (zero : H.det=0) :
    det5 a%3=0 := by
  let A : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (fun i j => a i.val j.val)
  have change_ring : (Int.castRingHom (ZMod 3)).mapMatrix A=H := by
    ext i j
    exact same i j
  have cast_zero : (A.det : ZMod 3)=0 := by
    have ht := (Int.castRingHom (ZMod 3)).map_det A
    rw [change_ring,zero] at ht
    exact ht
  have dv : (3:ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 3).mp cast_zero
  rw [determinant]
  exact Int.emod_eq_zero_of_dvd dv

/-- Thus every rejection by a nonzero actual minor contradicts the existence
of the two given Euclidean realizations. The rows and columns may overlap. -/
theorem physical {ι R : Type*} [CommRing R]
    (realize : R →+* ℝ) (injective : Function.Injective realize) (reduce : R →+* ZMod 3)
    (A B : ι→Plane) (D : ι→ι→R) {scale : ℝ} (ns : scale≠0)
    (difference : ∀i j, scale*realize (D i j)=sqDist (B i) (B j)-sqDist (A i) (A j))
    (o : ι) (row col : Fin 5→ι) (a : Nat→Nat→Int)
    (entries : ∀i j : Fin 5, (a i.val j.val : ZMod 3)=
      reduce (D (row i) o+D (col j) o-D (row i) (col j))) : det5 a%3=0 := by
  apply modulus a ((RealResidueGram.centered D o row col).map reduce) entries
  exact RealResidueGram.five_minor realize injective reduce A B D ns difference o row col

end Erdos132.PhysicalMinorSound
#print axioms Erdos132.PhysicalMinorSound.determinant
#print axioms Erdos132.PhysicalMinorSound.modulus
#print axioms Erdos132.PhysicalMinorSound.physical
