import lemmas.SquareEvenDenominator

namespace SquareAdditiveSearch

private theorem dividesDiff {m x y : Nat} (h : x%m=y%m) : m∣x-y := by
  refine ⟨x/m-y/m,?_⟩
  rw [Nat.mul_sub]
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  omega

private theorem factorsOfResidue {m a b : Nat} (le : a≤b) (eqn : b^2%m=a^2%m) :
    m∣(b-a)*(b+a) := by
  have h := dividesDiff eqn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have id : (a+t)^2=a^2+t*((a+t)+a) := by
    simp [Nat.pow_two,Nat.mul_add,Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  rw [id,Nat.add_sub_cancel_left] at h
  simpa only [Nat.add_sub_cancel_left] using h

private theorem subModulus {m n a b : Nat} (div : m∣n) (eq : a%n=b%n) : a%m=b%m := by
  rw [← Nat.mod_mod_of_dvd a div, ← Nat.mod_mod_of_dvd b div,eq]

private theorem squaredBlock {p k q : Nat} (block : p^k∣q) : p^(2*k)∣q^2 := by
  rw [Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two,Nat.pow_two]
  exact Nat.mul_dvd_mul block block

private theorem coprimeOfNotDvd {p a : Nat} (prime : ∀ d : Nat,d∣p→d=1 ∨ d=p)
    (nd : ¬p∣a) : p.Coprime a := by
  rcases prime (p.gcd a) (Nat.gcd_dvd_left _ _) with one | equal
  · exact one
  · have div := Nat.gcd_dvd_right p a
    rw [equal] at div
    exact False.elim (nd div)

private theorem moveSigns {m u v : Nat}
    (f : ∀ a b : Nat, a≤b → ((a=u ∧ b=v) ∨ (b=u ∧ a=v)) → m∣b-a ∨ m∣b+a) :
    (m:Int)∣(v:Int)-u ∨ (m:Int)∣(v:Int)+u := by
  by_cases le : u≤v
  · rcases f u v le (Or.inl ⟨rfl,rfl⟩) with h|h
    · exact Or.inl (by simpa [Int.natCast_sub le] using Int.natCast_dvd_natCast.mpr h)
    · exact Or.inr (by simpa [Int.natCast_add] using Int.natCast_dvd_natCast.mpr h)
  · have rev : v≤u := by omega
    rcases f v u rev (Or.inr ⟨rfl,rfl⟩) with h|h
    · have hh : (m:Int)∣(u:Int)-v := by
        simpa [Int.natCast_sub rev] using Int.natCast_dvd_natCast.mpr h
      exact Or.inl (by simpa only [show -((u:Int)-v)=(v:Int)-u by omega] using Int.dvd_neg.mpr hh)
    · exact Or.inr (by simpa [Int.natCast_add,Int.add_comm] using Int.natCast_dvd_natCast.mpr h)

/-- A common square residue at denominator q yields one of two signed congruences
per odd prime-power block. Coprimality is required only for the reference root. -/
theorem oddSquareSigns {p k q u v : Nat}
    (prime : 1<p ∧ ∀ d : Nat,d∣p→d=1 ∨ d=p) (odd : p%2=1) (unit : p.Coprime u)
    (block : p^k∣q) (eqn : v^2%(q^2)=u^2%(q^2)) :
    ((p^(2*k):Nat):Int)∣(v:Int)-u ∨ ((p^(2*k):Nat):Int)∣(v:Int)+u := by
  have eq := subModulus (squaredBlock block) eqn
  apply moveSigns
  intro a b le order
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact primePowerSigned prime odd unit le (factorsOfResidue le eq)
  · have h := factorsOfResidue le eq.symm
    by_cases first : p∣b-a
    · have last : ¬p∣b+a := by
        intro both
        have twice := Nat.dvd_add first both
        rw [show b-a+(b+a)=2*b by omega] at twice
        have bound := Nat.le_of_dvd (by decide : 0<2) (unit.dvd_of_dvd_mul_right twice)
        have gt := prime.1
        omega
      exact Or.inl (((coprimeOfNotDvd prime.2 last).pow_left (2*k)).dvd_of_dvd_mul_right h)
    · exact Or.inr (((coprimeOfNotDvd prime.2 first).pow_left (2*k)).dvd_of_dvd_mul_left h)

/-- At the 2-primary block, an odd reference root yields the signed congruence
modulo 2^(2a-1), including both possible orders of the roots. -/
theorem evenSquareSigns {a q u v : Nat} (ha : 0<a) (odd : u%2=1)
    (block : 2^a∣q) (eqn : v^2%(q^2)=u^2%(q^2)) :
    ((2^(2*a-1):Nat):Int)∣(v:Int)-u ∨ ((2^(2*a-1):Nat):Int)∣(v:Int)+u := by
  let n := 2*a-1
  have ex : 2*a=n+1 := by dsimp [n]; omega
  have eq := subModulus (squaredBlock block) eqn
  rw [ex] at eq
  apply moveSigns
  intro lo hi le order
  rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact twoPowerSigned odd le (factorsOfResidue le eq)
  · have h := factorsOfResidue le eq.symm
    by_cases lowOdd : lo%2=1
    · exact twoPowerSigned lowOdd le h
    · have ro : (hi-lo)%2=1 := by omega
      have cop : Nat.Coprime 2 (hi-lo) := by
        change Nat.gcd 2 (hi-lo)=1
        rw [Nat.gcd_rec,ro]
        decide
      have sub : 2^n∣2^(n+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _
      exact Or.inr ((cop.pow_left n).dvd_of_dvd_mul_left (Nat.dvd_trans sub h))

/-- Pairwise coprime natural blocks that divide one signed integer divide it
simultaneously through their full product, also for an empty list. -/
theorem intDvdProductOfPairwise {ks : List Nat} {z : Int} (co : ks.Pairwise Nat.Coprime)
    (all : ∀ k∈ks,(k:Int)∣z) : (ks.prod:Int)∣z := by
  have cd (k : Nat) (xs : List Nat) (hs : ∀ j∈xs,k.Coprime j) : k.Coprime xs.prod := by
    induction xs with
    | nil => simp
    | cons b bs ih =>
      exact Nat.coprime_mul_iff_right.mpr ⟨hs b (by simp),ih (fun j hj => hs j (by simp [hj]))⟩
  have cast (k : Nat) : (k:Int)∣z ↔ k∣z.natAbs := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a:=(k:Int)) (b:=z)).symm
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rcases List.pairwise_cons.mp co with ⟨pair,tail⟩
    have one := (cast k).mp (all k (by simp))
    have rest := (cast ks.prod).mp (ih tail (fun j hj => all j (by simp [hj])))
    exact (cast (k*ks.prod)).mpr ((cd k ks pair).mul_dvd_of_dvd_of_dvd one rest)

#print axioms oddSquareSigns
#print axioms evenSquareSigns
#print axioms intDvdProductOfPairwise

end SquareAdditiveSearch
