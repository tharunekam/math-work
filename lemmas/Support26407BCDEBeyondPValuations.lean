prelude
import Support26407BCDEBeyondPPair

namespace Support26407BCDEBeyondPValuations
open Repeated41TailRows Repeated41TailEulerOvershoot Support26407PredecessorForcing
open Support26407BCDEFullChain

private theorem extract {K V : List Nat} (nd : K.Nodup) (inc : K ⊆ V) :
    ∃ X, V.Perm (K++X) := by
  induction K generalizing V with
  | nil => exact ⟨V,by simp⟩
  | cons p ps ih =>
    obtain ⟨fresh,tnd⟩ := List.nodup_cons.mp nd
    have hp : p∈V := inc (by simp)
    obtain ⟨X,perm⟩ := ih tnd (V := V.erase p) (by
      intro q hq
      have ne : q≠p := fun eq => fresh (eq ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (inc (List.mem_cons_of_mem _ hq)))
    exact ⟨X,(List.perm_cons_erase hp).trans (List.Perm.cons _ perm)⟩

private theorem prime_coprime {p t : Nat} (hp : PrimeDivisors p)
    (ht : PrimeDivisors t) (ne : p ≠ t) : Nat.Coprime p t := by
  rcases hp.2 _ (Nat.gcd_dvd_left p t) with hone|he
  · exact hone
  · rcases ht.2 _ (Nat.gcd_dvd_right p t) with hone|other
    · exact hone
    · exact (ne (he.symm.trans other)).elim

private theorem prod_coprime {p : Nat} (V : List Nat) (h : ∀ t∈V, Nat.Coprime p t) :
    Nat.Coprime p V.prod := by
  induction V with
  | nil => simp
  | cons t ts ih =>
    exact (h t (by simp)).mul_right (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

/-- Powers of 2 and 41 in the known ordinary numerator survive in uv. The
initial factor 2 is consumed by the outer factor 2 in the Euler balance. -/
theorem forces_divisor {V K : List Nat} {u v seed m n : Nat}
    (h : Support V u v seed) (nd : K.Nodup) (inc : K ⊆ V)
    (val : 2*(2^m*41^n) ∣ numerator K) : 2^m*41^n ∣ u*v := by
  have primeTwo : PrimeDivisors 2 := trialPrime_sound (by decide +kernel)
  have primeFortyOne : PrimeDivisors 41 := trialPrime_sound (by decide +kernel)
  have c2 := prod_coprime V (p := 2) (fun p hp =>
    prime_coprime primeTwo (h.ordinary p hp).1 (Ne.symm (h.ordinary p hp).2.1))
  have c41 := prod_coprime V (p := 41) (fun p hp =>
    prime_coprime primeFortyOne (h.ordinary p hp).1 (Ne.symm (h.ordinary p hp).2.2))
  obtain ⟨X,perm⟩ := extract nd inc
  have num : numerator V = numerator K*numerator X := by
    unfold numerator
    rw [(perm.map (·+1)).prod_nat, List.map_append, List.prod_append]
  have dv : 2*(2^m*41^n) ∣ 2*(u*v*V.prod) := by
    rw [show 2*(u*v*V.prod)=2*u*v*V.prod by ac_rfl, ← h.balance]
    change 2*(2^m*41^n) ∣ (u+1)*(v+1)*numerator V
    rw [num]
    exact Nat.dvd_trans val (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  exact ((c2.pow_left m).mul_left (c41.pow_left n)).dvd_of_dvd_mul_right
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv)

/-- Under the physical exceptional powers the two coprime divisors give
separate lower bounds on their exponents. -/
theorem exponent_bounds {m n a b : Nat} (val : 2^m*41^n ∣ 2^a*41^b) :
    m≤a ∧ n≤b := by
  have cop : Nat.Coprime 2 41 := by decide +kernel
  have l := ((cop.pow_left m).pow_right b).dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.dvd_mul_right (2^m) (41^n)) val)
  have r := ((cop.symm.pow_left n).pow_right a).dvd_of_dvd_mul_left
    (Nat.dvd_trans (Nat.dvd_mul_left (41^n) (2^m)) val)
  exact ⟨(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (Nat.pow_pos (by decide)) l),
    (Nat.pow_le_pow_iff_right (by decide : 1<41)).mp (Nat.le_of_dvd (Nat.pow_pos (by decide)) r)⟩

theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) : 2^227*41^21 ∣ u*v :=
  forces_divisor h core_nodup known (by decide +kernel)

theorem from_initial {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) (p : 92594535421 ∈ V) :
    (1804423130623 ∈ V ∧ 237≤a ∧ 21≤b) ∨
    (4541118036991 ∈ V ∧ 238≤a ∧ 22≤b) := by
  have known := add_known (Support26407BCDEFullChain.from_initial h initial absent).1 p
  rcases Support26407BCDEBeyondPPair.from_initial h initial absent p with ⟨left,_⟩ | ⟨_,right⟩
  · exact Or.inl ⟨left,exponent_bounds (forces_divisor (m:=237) (n:=21) h
      (by decide +kernel) (add_known known left) (by decide +kernel))⟩
  · exact Or.inr ⟨right,exponent_bounds (forces_divisor (m:=238) (n:=22) h
      (by decide +kernel) (add_known known right) (by decide +kernel))⟩

theorem seeded_lower_bounds {V : List Nat} {a b : Nat} (h : Support V (2^a) (41^b) a)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) (p : 92594535421 ∈ V) : 238 ≤ a ∧ 21 ≤ b := by
  have congruence := h.binaryCongruence
  rcases from_initial h initial absent p with ⟨_,ha,hb⟩ | ⟨_,ha,hb⟩ <;> omega

#print axioms forces_divisor
#print axioms from_initial
#print axioms seeded_lower_bounds
end Support26407BCDEBeyondPValuations
