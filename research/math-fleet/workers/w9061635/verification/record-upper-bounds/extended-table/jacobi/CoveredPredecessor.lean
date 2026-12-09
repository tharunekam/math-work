import Mathlib

namespace WilsonJacobi
open Finset

/-- The Jacobi symbol of a product of primes from a character-one set is one. -/
private theorem symbol_of_factors (l : List ℕ) (Q : ℕ)
    (one : ∀ p ∈ l,jacobiSym (p:ℤ) Q=1) : jacobiSym (l.prod:ℤ) Q=1 := by
  induction l with
  | nil => simpa only [List.prod_nil,Nat.cast_one] using jacobiSym.one_left Q
  | cons p l ih =>
    rw [List.prod_cons,Nat.cast_mul,jacobiSym.mul_left,one p (List.mem_cons_self),
      ih (fun t ht => one t (List.mem_cons_of_mem _ ht)),one_mul]

/-- A divisor of D distinguishes -1 from the semigroup of the designated
small primes. Therefore jD-1 has a prime outside this set, for every j > 0. -/
theorem prime_outside_of_symbol {D j Q : ℕ} (large : 2 ≤ D) (jpos : 0 < j) (Qdiv : Q ∣ D)
    (B : Finset ℕ) (minus : jacobiSym (-1) Q = -1)
    (one : ∀ p ∈ B,jacobiSym (p:ℤ) Q=1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ j*D-1 ∧ p ∉ B ∧ ¬p ∣ D := by
  have Xlarge : 2 ≤ j*D := large.trans (Nat.le_mul_of_pos_left _ jpos)
  let z := j*D-1
  have zpos : 0 < z := by dsimp [z]; omega
  have divides : (Q:ℤ) ∣ ((j*D:ℕ):ℤ) := by
    exact_mod_cast (dvd_mul_of_dvd_right Qdiv j : Q ∣ j*D)
  have congruence : ((j*D:ℕ):ℤ) ≡ 0 [ZMOD Q] := Int.modEq_zero_iff_dvd.mpr divides
  have shifted : (z:ℤ) ≡ -1 [ZMOD Q] := by
    have h := congruence.sub (Int.ModEq.refl (n:=(Q:ℤ)) (1:ℤ))
    simpa only [z,Nat.cast_sub (show 1 ≤ j*D by omega),Nat.cast_one,zero_sub] using h
  have sign : jacobiSym (z:ℤ) Q = -1 := (jacobiSym.mod_left' shifted).trans minus
  obtain ⟨p,hp,notB⟩ : ∃ p ∈ z.primeFactorsList, p ∉ B := by
    by_contra! all
    have prod := symbol_of_factors z.primeFactorsList Q (fun p hp => one p (all p hp))
    rw [Nat.prod_primeFactorsList zpos.ne'] at prod
    omega
  have pr := Nat.prime_of_mem_primeFactorsList hp
  have div := Nat.dvd_of_mem_primeFactorsList hp
  refine ⟨p,pr,div,notB,?_⟩
  intro into
  have both := Nat.dvd_sub (dvd_mul_of_dvd_right into j) div
  change p ∣ j*D-(j*D-1) at both
  rw [show j*D-(j*D-1)=1 by omega] at both
  exact pr.not_dvd_one both

/-- A multiplier places the prescribed primes in the consecutive pair.
The character produces one more prime in the predecessor, while the factor
2 is present in every consecutive product. -/
theorem covered_predecessor {D j Q : ℕ} (T B : Finset ℕ) (large : 2 ≤ D) (jpos : 0 < j)
    (val : D=∏ p ∈ T,p) (tprime : ∀ p ∈ T,p.Prime) (bprime : ∀ p ∈ B,p.Prime)
    (dis : Disjoint T B) (oddT : 2 ∉ T) (oddB : 2 ∉ B)
    (Qdiv : Q ∣ D) (minus : jacobiSym (-1) Q = -1)
    (one : ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) Q=1)
    (covers : ∀ p ∈ B,p ∣ (j*D-1)*(j*D)) :
    ∃ S : Finset ℕ, S.card=T.card+B.card+2 ∧ (∀ p ∈ S,p.Prime) ∧
      (∏ p ∈ S,p) ∣ (j*D-1)*(j*D) := by
  classical
  have Xlarge : 2 ≤ j*D := large.trans (Nat.le_mul_of_pos_left _ jpos)
  obtain ⟨p,prime,dvd,missing,coprime⟩ :=
    prime_outside_of_symbol large jpos Qdiv (insert 2 B) minus one
  have pT : p ∉ T := by
    intro hp
    apply coprime
    rw [val]
    exact Finset.dvd_prod_of_mem id hp
  have pB : p ∉ B := fun h => missing (mem_insert_of_mem h)
  have pne : p ≠ 2 := by
    intro eq
    apply missing
    rw [eq]
    exact mem_insert_self _ _
  have ptot : p ∉ T∪B := by simp [pT,pB]
  have two : (2:ℕ) ∉ insert p (T∪B) := by simp [pne.symm,oddT,oddB]
  have even : 2 ∣ (j*D-1)*(j*D) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ j*D by omega)] using Nat.two_dvd_mul_add_one (j*D-1)
  let S := insert 2 (insert p (T∪B))
  have all (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ∣ (j*D-1)*(j*D) := by
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨Nat.prime_two,even⟩
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨prime,dvd_mul_of_dvd_left dvd _⟩
    rcases mem_union.mp hq with h | h
    · have d : q ∣ D := by rw [val]; exact Finset.dvd_prod_of_mem id h
      exact ⟨tprime q h,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d j) _⟩
    · exact ⟨bprime q h,covers q h⟩
  refine ⟨S,?_,fun q h => (all q h).1,?_⟩
  · change (insert 2 (insert p (T∪B))).card = _
    rw [Finset.card_insert_of_notMem two,Finset.card_insert_of_notMem ptot,Finset.card_union_of_disjoint dis]
  · exact Finset.prod_primes_dvd (s := S) ((j*D-1)*(j*D)) (fun q h => Nat.prime_iff.mp (all q h).1) (fun q h => (all q h).2)

#print axioms prime_outside_of_symbol
#print axioms covered_predecessor
end WilsonJacobi
