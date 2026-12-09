import Mathlib
import PrefixPilotCore

namespace WilsonPrefixKernel
open Finset

/-- A residual prime either occurs in the remaining trial list or exceeds
every prime in that list. This invariant does not require factoring it. -/
def Covered (ps : List ℕ) (N : ℕ) : Prop :=
  ∀ q ∈ N.primeFactors,q∈ps ∨ ∀ p∈ps,p<q

theorem covered_of_list_all_primes {ps : List ℕ} {H N : ℕ}
    (upper : ∀ p∈ps,p≤H) (complete : ∀ p≤H,p.Prime → p∈ps) : Covered ps N := by
  intro q hq
  by_cases h : q≤H
  · exact Or.inl (complete q h (Nat.mem_primeFactors.mp hq).1)
  · exact Or.inr fun p hp => lt_of_le_of_lt (upper p hp) (by omega)

theorem clearPower_factor (p fuel r : ℕ) : ∃ e : ℕ,r=p^e*clearPower p fuel r := by
  induction fuel generalizing r with
  | zero => exact ⟨0,by simp [clearPower]⟩
  | succ fuel ih =>
    by_cases zero : r=0
    · exact ⟨0,by simp [clearPower,zero]⟩
    by_cases divisible : r%p=0
    · obtain ⟨e,eq⟩ := ih (r/p)
      have dvd : p∣r := Nat.dvd_of_mod_eq_zero divisible
      refine ⟨e+1,?_⟩
      rw [show clearPower p (fuel+1) r = clearPower p fuel (r/p) by simp [clearPower,zero,divisible]]
      calc
        r=(r/p)*p := (Nat.div_mul_cancel dvd).symm
        _=(p^e*clearPower p fuel (r/p))*p := congrArg (fun v => v*p) eq
        _=p^(e+1)*clearPower p fuel (r/p) := by ring
    · exact ⟨0,by simp [clearPower,zero,divisible]⟩

private theorem next_covered {p r N : ℕ} {ps : List ℕ} (dom : Covered (p::ps) N)
    (positive : 0<N) (div : r∣N) (miss : ¬p∣r) : Covered ps r := by
  intro q hq
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
  rcases dom q (Nat.mem_primeFactors.mpr ⟨prime,dvd.trans div,positive.ne'⟩) with inside | large
  · rcases List.mem_cons.mp inside with eq | tail
    · exact False.elim (miss (eq ▸ dvd))
    · exact Or.inl tail
  · exact Or.inr fun a ha => large a (List.mem_cons_of_mem _ ha)

private theorem count_drop_power {p e N r : ℕ} (pp : p.Prime) (pos : 0<r)
    (value : N=p^e*r) : N.primeFactors.card ≤ r.primeFactors.card+1 := by
  have sub : N.primeFactors ⊆ insert p r.primeFactors := by
    intro q hq
    obtain ⟨pq,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    rw [value] at dvd
    rcases pq.dvd_mul.mp dvd with left | right
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow left)))
    · exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨pq,right,pos.ne'⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- The pure executable kernel predicate is a sound upper certificate for the
number of distinct primes. Running out of supplied primes always returns false. -/
theorem rejectRemaining_sound (ps : List ℕ) {k N : ℕ} (pos : 0<N)
    (pr : ∀ p∈ps,p.Prime) (sorted : ps.Pairwise (·<·)) (dom : Covered ps N)
    (pass : rejectRemaining ps k N=true) : N.primeFactors.card<k := by
  induction ps generalizing N k with
  | nil =>
    cases k <;> simp [rejectRemaining] at pass
  | cons p ps ih =>
    cases k with
    | zero => simp [rejectRemaining] at pass
    | succ k =>
      obtain ⟨ordered,orderedTail⟩ := List.pairwise_cons.mp sorted
      have pp := pr p List.mem_cons_self
      have tailPr : ∀a∈ps,a.Prime := fun a ha => pr a (List.mem_cons_of_mem _ ha)
      by_cases small : N<p^(k+1)
      · have lower (q : ℕ) (hq : q∈N.primeFactors) : p≤q := by
          rcases dom q hq with present | large
          · rcases List.mem_cons.mp present with eq | tail
            · exact le_of_eq eq.symm
            · exact (ordered q tail).le
          · exact (large p List.mem_cons_self).le
        have mass := Finset.pow_card_le_prod N.primeFactors id p lower
        have atMost := Nat.le_of_dvd pos N.prod_primeFactors_dvd
        by_contra! many
        have grow := Nat.pow_le_pow_right pp.pos many
        exact (Nat.not_lt_of_ge ((grow.trans mass).trans atMost)) small
      by_cases divisible : N%p=0
      · let r := clearPower p 160 N
        have h : (r % p != 0 && rejectRemaining ps k r)=true := by
          simpa only [rejectRemaining,if_neg small,if_pos divisible,r] using pass
        obtain ⟨nonzero,checked⟩ := Bool.and_eq_true_iff.mp h
        have miss : ¬p∣r := by
          intro d
          have z := Nat.mod_eq_zero_of_dvd d
          simp [z] at nonzero
        obtain ⟨e,he⟩ := clearPower_factor p 160 N
        change N=p^e*r at he
        have positive : 0<r := by
          by_contra! zero
          have rz : r=0 := by omega
          rw [rz,Nat.mul_zero] at he
          omega
        have div : r∣N := by rw [he]; exact dvd_mul_left r (p^e)
        have smaller := ih positive tailPr orderedTail (next_covered dom pos div miss) checked
        have count := count_drop_power pp positive he
        omega
      · have miss : ¬p∣N := fun d => divisible (Nat.mod_eq_zero_of_dvd d)
        have checked : rejectRemaining ps (k+1) N=true := by
          simpa only [rejectRemaining,if_neg small,if_neg divisible] using pass
        exact ih pos tailPr orderedTail (next_covered dom pos (dvd_refl _) miss) checked

#print axioms clearPower_factor
#print axioms rejectRemaining_sound
end WilsonPrefixKernel
#print "W9061635_GENERIC_AUDIT_c02c19e2ec64edc317f3a310a19c66e9"
#print axioms _root_.WilsonPrefixKernel.clearPower_factor
#print axioms _root_.WilsonPrefixKernel.rejectRemaining_sound
