import CoveredPredecessor

namespace WilsonJacobi
open Finset

/-- A finite list of multipliers covers every possible residue of D.
The same list covers every positive integer D, including residues with
common factors with the modulus. -/
theorem witness_of_multiplier_cover {D Q C M : ℕ} (T B : Finset ℕ) (J : List ℕ)
    (large : 2≤D) (val : D=∏ p∈T,p) (tprime : ∀ p∈T,p.Prime)
    (bprime : ∀ p∈B,p.Prime) (dis : Disjoint T B) (oddT : 2∉T) (oddB : 2∉B)
    (Mpos : 0<M) (each : ∀ p∈B,p∣M)
    (Qdiv : Q∣D) (minus : jacobiSym (-1) Q = -1)
    (one : ∀ p∈insert 2 B,jacobiSym (p:ℤ) Q=1)
    (bounds : ∀ j∈J,0<j ∧ j≤C)
    (cover : ∀ u : Fin M, J.any (fun j => decide ((j*u.val)*(j*u.val) ≡ j*u.val [MOD M]))=true) :
    ∃ r : ℕ, 1≤r ∧ r≤C*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+B.card+2 ∧
      (∀ p∈S,p.Prime) ∧ (∏ p∈S,p)∣r*(r+1) := by
  let u : Fin M := ⟨D%M,Nat.mod_lt _ Mpos⟩
  obtain ⟨j,hj,pass⟩ := List.any_eq_true.mp (cover u)
  obtain ⟨jpos,jle⟩ := bounds j hj
  have compare : j*D ≡ j*u.val [MOD M] := (Nat.mod_modEq D M).symm.mul_left j
  have idem : (j*D)*(j*D) ≡ j*D [MOD M] :=
    ((compare.mul compare).trans (of_decide_eq_true pass)).trans compare.symm
  have Xlarge : 2≤j*D := large.trans (Nat.le_mul_of_pos_left _ jpos)
  have mult : M∣(j*D-1)*(j*D) := by
    rw [Nat.sub_mul,one_mul]
    exact (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left _ (by omega : 0<j*D))).mp idem.symm
  obtain ⟨S,sz,prime,factors⟩ := covered_predecessor T B large jpos val tprime bprime dis
    oddT oddB Qdiv minus one (fun p hp => (each p hp).trans mult)
  refine ⟨j*D-1,by omega,Nat.sub_le_sub_right (Nat.mul_le_mul_right D jle) 1,S,sz,prime,?_⟩
  simpa only [Nat.sub_add_cancel (show 1≤j*D by omega)] using factors

/-- At an earliest alleged overshoot, every successful multiplier bounds
the entire cofactor, including omitted primes and all excess powers. -/
theorem record_cofactor {n m D C : ℕ} (hD : D∣m*(m+1)) (Dpos : 0<D)
    (positive : 1≤m) (Cpos : 0<C)
    (witness : ∃ r : ℕ, 1≤r ∧ r≤C*D-1 ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ p∈S,p.Prime) ∧ (∏ p∈S,p)∣r*(r+1))
    (first : ¬∃ r : ℕ, 1≤r ∧ r<m ∧ ∃ S : Finset ℕ, S.card=n ∧
      (∀ p∈S,p.Prime) ∧ (∏ p∈S,p)∣r*(r+1)) : m*(m+1)/D≤C*m := by
  obtain ⟨r,rpos,cap,S,card,pr,div⟩ := witness
  have le : m≤r := by
    by_contra! earlier
    exact first ⟨r,rpos,earlier,S,card,pr,div⟩
  have prodpos : 0<C*D := Nat.mul_pos Cpos Dpos
  have bound : m+1≤C*D := by omega
  have divPositive : 0<m*(m+1)/D :=
    (Nat.div_pos (Nat.le_of_dvd (by positivity) hD) Dpos)
  have combine := Nat.mul_le_mul_right (m*(m+1)/D) bound
  rw [Nat.mul_assoc,Nat.mul_div_cancel' hD] at combine
  by_contra! greater
  have more := Nat.mul_lt_mul_of_pos_left greater (by omega : 0<m+1)
  have eq : (m+1)*(C*m)=C*(m*(m+1)) := by ring
  omega

#print axioms witness_of_multiplier_cover
#print axioms record_cofactor
end WilsonJacobi
