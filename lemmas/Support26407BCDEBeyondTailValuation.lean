prelude
import Support26407BCDEBeyondPValuations
import Support26407BCDEBeyondFivePairs

namespace Support26407BCDEBeyondTailValuation
open Repeated41TailRows Repeated41TailEulerOvershoot Support26407PredecessorForcing
open Support26407PackingPhysical Support26407BCDEFullChain
open Support26407BCDEBeyondPValuations

private theorem tail_divisor (X : List Nat)
    (odd : ∀ p ∈ X, 2 ∣ p+1) : 2^X.length ∣ numerator X := by
  induction X with
  | nil => decide
  | cons p xs ih =>
    change 2^(xs.length+1) ∣ (p+1)*numerator xs
    rw [Nat.pow_succ, Nat.mul_comm (2^xs.length)]
    exact Nat.mul_dvd_mul (odd p (by simp)) (ih (fun q hq => odd q (by simp [hq])))

/-- Every ordinary prime outside a known core contributes at least one
additional factor of two to the numerator in the Euler balance. -/
theorem ordinary_numerator {V K : List Nat} {u v seed m : Nat}
    (h : Support V u v seed) (nd : K.Nodup) (inc : K ⊆ V)
    (val : 2^m ∣ numerator K) :
    2^(m+(V.length-K.length)) ∣ numerator V := by
  let X := remainder V K
  have perm : V.Perm (K++X) := split V K nd inc
  have len := perm.length_eq
  rw [List.length_append] at len
  have sub : V.length - K.length = X.length := by omega
  rw [sub]
  have extra : 2^X.length ∣ numerator X := tail_divisor X (fun q hq => by
    have qv := perm.mem_iff.mpr (List.mem_append.mpr (Or.inr hq))
    have odd : ¬ 2 ∣ q := by
      intro ev
      rcases (h.ordinary q qv).1.2 _ ev with one | eq
      · omega
      · exact (h.ordinary q qv).2.1 eq.symm
    omega)
  have eq : numerator V = numerator K * numerator X := by
    unfold numerator
    rw [(perm.map (·+1)).prod_nat, List.map_append, List.prod_append]
  rw [eq, Nat.pow_add]
  exact Nat.mul_dvd_mul val extra

/-- Every ordinary prime outside a known core contributes at least one
additional factor of two to the numerator in the Euler balance. -/
theorem tail_valuation {V K : List Nat} {u v seed m n : Nat}
    (h : Support V u v seed) (nd : K.Nodup) (inc : K ⊆ V)
    (val : 2*(2^m*41^n) ∣ numerator K) :
    2^(m+(V.length-K.length))*41^n ∣ u*v := by
  let X := remainder V K
  have perm : V.Perm (K++X) := split V K nd inc
  have len := perm.length_eq
  rw [List.length_append] at len
  have sub : V.length - K.length = X.length := by omega
  rw [sub]
  apply forces_divisor h h.distinct (fun _ hx => hx)
  have extra : 2^X.length ∣ numerator X := tail_divisor X (fun q hq => by
    have qv := perm.mem_iff.mpr (List.mem_append.mpr (Or.inr hq))
    have odd : ¬ 2 ∣ q := by
      intro ev
      rcases (h.ordinary q qv).1.2 _ ev with one | eq
      · omega
      · exact (h.ordinary q qv).2.1 eq.symm
    omega)
  have eq : numerator V = numerator K * numerator X := by
    unfold numerator
    rw [(perm.map (·+1)).prod_nat, List.map_append, List.prod_append]
  rw [eq, Nat.pow_add]
  calc
    2 * (2^m * 2^X.length * 41^n) = (2*(2^m*41^n))*2^X.length := by ac_rfl
    _ ∣ _ := Nat.mul_dvd_mul val extra

private theorem pair_bound {V : List Nat} {a b seed p q m n : Nat}
    (h : Support V (2^a) (41^b) seed) (known : core ⊆ V) (hp : p∈V) (hq : q∈V)
    (nd : (core++[p]++[q]).Nodup)
    (val : 2*(2^m*41^n) ∣ numerator (core++[p]++[q])) :
    m + (V.length-36) ≤ a ∧ n ≤ b := by
  have res := exponent_bounds (tail_valuation h nd (add_known (add_known known hp) hq) val)
  have card : (core++[p]++[q]).length = 36 := by rfl
  simpa only [card] using res

/-- The seeded binary exponent grows with the full number of ordinary primes,
uniformly over the five allowed two-prime continuations of the BCDE core. -/
theorem from_initial {V : List Nat} {a b seed : Nat} (h : Support V (2^a) (41^b) seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) : V.length + 197 ≤ a ∧ 21 ≤ b := by
  have ⟨len,known,_,alts⟩ := Support26407BCDEBeyondFivePairs.from_initial h initial absent
  rcases alts with ⟨p,_,_,⟨q,_⟩|⟨_,q⟩⟩ | ⟨_,p,_,⟨q,_⟩|⟨_,q⟩⟩ | ⟨_,_,p,q⟩
  · have bounds := pair_bound (m:=237) (n:=21) h known p q (by decide +kernel) (by decide +kernel)
    omega
  · have bounds := pair_bound (m:=238) (n:=22) h known p q (by decide +kernel) (by decide +kernel)
    omega
  · have bounds := pair_bound (m:=249) (n:=21) h known p q (by decide +kernel) (by decide +kernel)
    omega
  · have bounds := pair_bound (m:=244) (n:=22) h known p q (by decide +kernel) (by decide +kernel)
    omega
  · have bounds := pair_bound (m:=233) (n:=23) h known p q (by decide +kernel) (by decide +kernel)
    omega

#print axioms tail_valuation
#print axioms from_initial
end Support26407BCDEBeyondTailValuation
