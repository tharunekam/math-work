import PhysicalCensusLaws
import Mathlib.Algebra.CharP.Basic

namespace Erdos132.PhysicalResidueLaws
open Matrix Erdos132.PlanarGram Erdos132.PhysicalMinorCertificate Erdos132.PhysicalCensusLaws
open Erdos132.DyadicPhysicalMinors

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

/-- All marked squared distances may have arbitrary different positive
coefficients. Only the common nonzero residue after normalization is used. -/
theorem of_common_residue {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] [CharP S 3]
    (realize : R→+*ℝ) (emb : Function.Injective realize) (reduce : R→+*S)
    (X Y : V→Plane) (E : V→V→Bool) (weight : V→V→R)
    (inj : Function.Injective X) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    {x h : ℝ} (nx : x≠0) (hp : 0<h) (hh : h≠1)
    (level : ∀i j,E i j=true→sqDist (X i) (X j)=x*realize (weight i j))
    (one : ∀i j,E i j=true→reduce (weight i j)=1)
    (rule : ∀i j,sqDist (Y i) (Y j)=if E i j then h*sqDist (X i) (X j) else sqDist (X i) (X j)) :
    Laws E := by
  let D (i j : V) := if E i j then weight i j else 0
  have normalized (a b : V) : reduce (D a b)=(indicator (E a b):S) := by
    cases q : E a b
    · simp [D,indicator,q]
    · simp [D,indicator,q,one a b q]
  have delta (i j : V) : (h-1)*x*realize (D i j)=sqDist (Y i) (Y j)-sqDist (X i) (X j) := by
    cases e : E i j
    · simp [D,e,rule]
    · rw [rule,if_pos e,level _ _ e]
      simp only [D,e,if_true]
      ring
  have three : (3:S)=0 := by exact_mod_cast (CharP.cast_eq_zero S 3)
  apply of_tests X Y E inj sym ir hp hh rule
  · intro o row col tab integer
    apply int_minor tab ((RealResidueGram.centered D o row col).map reduce)
    · intro i j
      rw [integer]
      change ((indicator (E (row i) o)+indicator (E (col j) o)-indicator (E (row i) (col j)):ℤ):S)=
        reduce (D (row i) o+D (col j) o-D (row i) (col j))
      simp only [Int.cast_add,Int.cast_sub,map_add,map_sub,normalized]
    · exact RealResidueGram.five_minor realize emb reduce X Y D (mul_ne_zero (sub_ne_zero.mpr hh) nx)
        delta o row col
  · intro a b c d ab ac ad bc bd cd
    exact FourPhysicalMarks.physical realize emb reduce three (X a) (X b) (X c) (X d) nx
      _ _ _ _ _ _ (level _ _ ab) (level _ _ ac) (level _ _ ad) (level _ _ bc) (level _ _ bd) (level _ _ cd)
      (one _ _ ab) (one _ _ ac) (one _ _ ad) (one _ _ bc) (one _ _ bd) (one _ _ cd)

end Erdos132.PhysicalResidueLaws
#print axioms Erdos132.PhysicalResidueLaws.int_minor
#print axioms Erdos132.PhysicalResidueLaws.of_common_residue
