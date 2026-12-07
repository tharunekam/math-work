import IntegerPolynomialTape
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

namespace Erdos132.SpokeResultantTransfer
open Polynomial Erdos132.IntegerPolynomialTape
open scoped Polynomial

/-- Every zero integer polynomial at the complex primitive root also vanishes
at any primitive root of the same order over the chosen prime field. -/
theorem specializes {m p : ℕ} [Fact p.Prime] (hm : 0<m) {z : ℂ} {u : ZMod p}
    (complexRoot : IsPrimitiveRoot z m) (finiteRoot : IsPrimitiveRoot u m)
    (P : ℤ[X]) (vanish : aeval z P=0) : aeval u P=0 := by
  have divides : cyclotomic m ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly complexRoot hm]
    exact minpoly.isIntegrallyClosed_dvd (complexRoot.isIntegral hm) vanish
  obtain ⟨q,eq⟩:=divides
  have modzero : aeval u (cyclotomic m ℤ)=0 := by
    have hp:=(IsPrimitiveRoot.isRoot_cyclotomic hm finiteRoot)
    rw [Polynomial.IsRoot.def,←Polynomial.map_cyclotomic_int m (ZMod p),Polynomial.eval_map] at hp
    exact hp
  rw [eq,map_mul,modzero,zero_mul]

theorem degree_bound {R : Type*} [CommRing R] (z : R) (t : Table) (n : ℕ)
    (size : t.length≤n+1) : (polynomial z t).natDegree≤n := by
  induction t generalizing n with
  | nil => simp [polynomial]
  | cons c t ih =>
    cases t with
    | nil => simp [polynomial]
    | cons a rest =>
      cases n with
      | zero => simp at size
      | succ n =>
        change (C (val z c)+X*polynomial z (a::rest)).natDegree≤n+1
        apply (natDegree_add_le _ _).trans
        apply max_le
        · simp
        · apply (natDegree_mul_le ..).trans
          have small:=(ih n (by simp only [List.length_cons] at size ⊢; omega))
          have xd : (X:R[X]).natDegree≤1:=natDegree_X_le
          omega

/-- Nonvanishing of the fixed bidegree resultant at the finite primitive
root excludes a common complex root of the two characteristic-zero tables. -/
theorem resultant_excludes {m p : ℕ} [Fact p.Prime] (hm : 0<m) {z : ℂ} {u : ZMod p}
    (complexRoot : IsPrimitiveRoot z m) (finiteRoot : IsPrimitiveRoot u m)
    (f e : Table) (df de : ℕ) (fdeg : f.length≤df+1) (edeg : e.length≤de+1)
    (positive : df≠0 ∨ de≠0)
    (cert : (polynomial u f).resultant (polynomial u e) df de≠0)
    (w : ℂ) (first : IntegerPolynomialTape.eval z w f=0) (last : IntegerPolynomialTape.eval z w e=0) : False := by
  let F:=polynomial (X : ℤ[X]) f
  let E:=polynomial (X : ℤ[X]) e
  let T:=F.resultant E df de
  have transport {R : Type*} [CommRing R] (v : R) :
      (aeval v T : R)=(polynomial v f).resultant (polynomial v e) df de := by
    let hom:ℤ[X]→+*R:=(aeval v).toRingHom
    change hom (F.resultant E df de)=_
    rw [←Polynomial.resultant_map_map]
    simp only [F,E,polynomial_map]
    have hv : hom X=v:=by simp [hom]
    rw [hv]
  obtain ⟨U,V,_,_,ident⟩:=Polynomial.exists_mul_add_mul_eq_C_resultant
    (polynomial z f) (polynomial z e) (degree_bound z f df fdeg) (degree_bound z e de edeg) positive
  have evalId:=congrArg (Polynomial.eval w) ident
  have atComplex : aeval z T=0 := by
    rw [transport]
    simpa [poly_eval,first,last] using evalId.symm
  exact cert ((transport u).symm.trans (specializes hm complexRoot finiteRoot T atComplex))

/-- The finite residue proof needs only a small Bezout relation and a
surviving coefficient in degree df. The second degree may drop on reduction. -/
theorem coprime_excludes {m p : ℕ} [Fact p.Prime] (hm : 0<m) {z : ℂ} {u : ZMod p}
    (complexRoot : IsPrimitiveRoot z m) (finiteRoot : IsPrimitiveRoot u m)
    (f e : Table) (df de : ℕ) (fdeg : f.length≤df+1) (edeg : e.length≤de+1)
    (positive : df≠0 ∨ de≠0) (head : (polynomial u f).coeff df≠0)
    (coprime : IsCoprime (polynomial u f) (polynomial u e))
    (w : ℂ) (first : IntegerPolynomialTape.eval z w f=0) (last : IntegerPolynomialTape.eval z w e=0) : False := by
  apply resultant_excludes hm complexRoot finiteRoot f e df de fdeg edeg positive _ w first last
  let F:=polynomial u f
  let E:=polynomial u e
  have fd : F.natDegree=df:=(degree_bound u f df fdeg).antisymm (Polynomial.le_natDegree_of_ne_zero head)
  have ed : E.natDegree≤de:=degree_bound u e de edeg
  have nonzero:=Polynomial.resultant_ne_zero F E coprime
  change F.resultant E df de≠0
  have expanded:=Polynomial.resultant_add_right_deg F E df E.natDegree (de-E.natDegree) (le_refl _)
  rw [Nat.add_sub_of_le ed] at expanded
  rw [expanded]
  apply mul_ne_zero (pow_ne_zero _ head)
  simpa only [fd] using nonzero

end Erdos132.SpokeResultantTransfer
#print axioms Erdos132.SpokeResultantTransfer.specializes
#print axioms Erdos132.SpokeResultantTransfer.resultant_excludes
#print axioms Erdos132.SpokeResultantTransfer.coprime_excludes
