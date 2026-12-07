import PhysicalMinorSound
import Mathlib.Algebra.CharP.Basic

namespace Erdos132.PhysicalResidueLaws
open Matrix Erdos132.PhysicalMinorCertificate

/-- An integer determinant whose image vanishes in any characteristic-three
ring is divisible by three, even if that ring is larger than the prime field. -/
theorem int_minor {S : Type*} [CommRing S] [CharP S 3] (tab : Nat→Nat→Int)
    (H : Matrix (Fin 5) (Fin 5) S) (entry : ∀i j : Fin 5,(tab i.val j.val : S)=H i j)
    (zero : H.det=0) : det5 tab%3=0 := by
  let A : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (fun i j => tab i.val j.val)
  have map : (Int.castRingHom S).mapMatrix A=H := by ext i j; exact entry i j
  have zero' : (A.det:S)=0 := by
    have same := (Int.castRingHom S).map_det A
    rw [map,zero] at same
    exact same
  rw [PhysicalMinorSound.determinant]
  exact Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff S 3 A.det).mp zero')

end Erdos132.PhysicalResidueLaws
#print axioms Erdos132.PhysicalResidueLaws.int_minor
