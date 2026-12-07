import RamseyCanonicalSubstitution
import Mathlib.Tactic.Ring

namespace Erdos77Substitution

open Finset SimpleGraph

/-- A rational child budget rounded at scale K loses at most one.
The integer inequality is normalized at a fixed startup scale s. -/
theorem scaled_child_floor (a B s K : ℕ) (hB : 0<B) (hK : s≤K) :
    K*(s*a-B) ≤ (s*B)*(K*a/B) := by
  by_cases cut : s*a≤B
  · simp [Nat.sub_eq_zero_of_le cut]
  have large : B≤s*a := by omega
  have hrem := Nat.mul_le_mul hK (Nat.mod_lt (K*a) hB).le
  have lhs : K*(s*a-B)+K*B=s*(K*a) := by
    rw [←Nat.mul_add,Nat.sub_add_cancel large]
    ring
  have rhs : s*(K*a)=s*((K*a)%B)+(s*B)*(K*a/B) := by
    calc
      s*(K*a) = s*((K*a)%B + B*(K*a/B)) := congrArg (s*·) (Nat.mod_add_div (K*a) B).symm
      _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]
  omega

/-- One integer comparison at startup certifies the p-th power
inequality for all later integer budgets, including unaligned residues. -/
theorem all_scale_power_certificate {I : Type*} [Fintype I] (a : I → ℕ)
    (B s p K : ℕ) (hB : 0<B) (hs : 0<s) (hK : s≤K)
    (cert : (s*B)^p ≤ ∑ i,(s*a i-B)^p) :
    K^p ≤ ∑ i,(K*a i/B)^p := by
  classical
  have each (i : I) : K^p*(s*a i-B)^p ≤ (s*B)^p*(K*a i/B)^p := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (scaled_child_floor (a i) B s K hB hK) p
  apply Nat.le_of_mul_le_mul_left _ (show 0<(s*B)^p by positivity)
  calc
    (s*B)^p*K^p = K^p*(s*B)^p := Nat.mul_comm _ _
    _ ≤ K^p*(∑ i,(s*a i-B)^p) := Nat.mul_le_mul_left _ cert
    _ = ∑ i,K^p*(s*a i-B)^p := Finset.mul_sum ..
    _ ≤ ∑ i,(s*B)^p*(K*a i/B)^p := Finset.sum_le_sum (fun i _ => each i)
    _ = (s*B)^p*∑ i,(K*a i/B)^p := (Finset.mul_sum ..).symm

/-- An integral monochromatic budget certificate for a real finite
graph gives a child's recursion at every scale of the actual sequence. -/
theorem canonical_rational_substitution {I : Type*} [Fintype I] (T : SimpleGraph I)
    (a : I → ℕ) (B K : ℕ) (hB : 0<B)
    (cap : ∀ C : Finset I,T.IsClique (C : Set I) ∨ Tᶜ.IsClique (C : Set I) →
      (∑ i∈C,a i)≤B) :
    (∑ i,extremalMass (K*a i/B))≤extremalMass K := by
  classical
  apply canonical_substitution T _ K
  intro C clique
  apply Nat.le_of_mul_le_mul_right _ hB
  calc
    (∑ i∈C,K*a i/B)*B = ∑ i∈C,(K*a i/B)*B := Finset.sum_mul ..
    _ ≤ ∑ i∈C,K*a i := Finset.sum_le_sum (fun i _ => Nat.div_mul_le_self (K*a i) B)
    _ = K*∑ i∈C,a i := (Finset.mul_sum ..).symm
    _ ≤ K*B := Nat.mul_le_mul_left _ (cap C clique)

/-- Transfer a single finite integer certificate and a checked base
prefix to EVERY integer order of the canonical diagonal Ramsey numbers. -/
theorem canonical_power_bootstrap {I : Type*} [Fintype I] (T : SimpleGraph I)
    (a : I → ℕ) (B s p c : ℕ) (hB : 0<B) (hs : 0<s) (small : ∀ i,a i<B)
    (cap : ∀ C : Finset I,T.IsClique (C : Set I) ∨ Tᶜ.IsClique (C : Set I) →
      (∑ i∈C,a i)≤B)
    (cert : (s*B)^p ≤ ∑ i,(s*a i-B)^p)
    (base : ∀ j<s,j^p ≤ c*extremalMass j) (K : ℕ) :
    K^p ≤ c*extremalMass K := by
  classical
  induction K using Nat.strong_induction_on with
  | h K ih =>
    by_cases cut : K<s
    · exact base K cut
    have hK : s≤K := by omega
    have dec (i : I) : K*a i/B<K := (Nat.div_lt_iff_lt_mul hB).mpr
      (Nat.mul_lt_mul_of_pos_left (small i) (by omega : 0<K))
    calc
      K^p ≤ ∑ i,(K*a i/B)^p := all_scale_power_certificate a B s p K hB hs hK cert
      _ ≤ ∑ i,c*extremalMass (K*a i/B) := Finset.sum_le_sum (fun i _ => ih _ (dec i))
      _ = c*(∑ i,extremalMass (K*a i/B)) := (Finset.mul_sum ..).symm
      _ ≤ c*extremalMass K := Nat.mul_le_mul_left _ (canonical_rational_substitution T a B K hB cap)

end Erdos77Substitution

#print axioms Erdos77Substitution.scaled_child_floor
#print axioms Erdos77Substitution.all_scale_power_certificate
#print axioms Erdos77Substitution.canonical_rational_substitution
#print axioms Erdos77Substitution.canonical_power_bootstrap
