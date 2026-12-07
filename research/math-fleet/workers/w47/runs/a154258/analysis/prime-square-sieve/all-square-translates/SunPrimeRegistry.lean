module
prelude
public import CertifiedMenuRow

@[expose] public section
namespace SunA154258.PrimeRegistry
open PrimeSquareGap

/-- The entries certify consecutive composite numbers following a listed prime root. -/
def composite (start : Nat) : List Nat → Bool
  | [] => true
  | d::ds => decide (1<d ∧ d<start ∧ start%d=0) && composite (start+1) ds

theorem within_gap (start m : Nat) (divisors : List Nat)
    (ok : composite start divisors=true) (lo : start≤m)
    (hi : m<start+divisors.length) : ¬Prime m := by
  induction divisors generalizing start with
  | nil => simp only [List.length_nil,Nat.add_zero] at hi; omega
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    simp only [List.length_cons] at hi
    by_cases eq : m=start
    · subst m
      obtain ⟨low,small,dvd⟩ := of_decide_eq_true head
      intro prime
      rcases prime.2 d (Nat.dvd_of_mod_eq_zero dvd) with one | other <;> omega
    · exact ih (start+1) tail (by omega) (by omega)

theorem cover_gap {P : Nat → Prop} (root m : Nat) (divisors : List Nat) (at_root : P root)
    (ok : composite (root+1) divisors=true) (lo : root≤m) (hi : m<root+1+divisors.length)
    (prime : Prime m) : P m := by
  by_cases eq : m=root
  · exact eq ▸ at_root
  · exact False.elim (within_gap (root+1) m divisors ok (by omega) hi prime)

#print axioms cover_gap
end SunA154258.PrimeRegistry
