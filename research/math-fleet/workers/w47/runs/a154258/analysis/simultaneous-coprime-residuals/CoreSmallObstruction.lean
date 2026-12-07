module

prelude
public import CoreDirectCoprimeRows
public import CorePigeon
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open Nat

private theorem fib_step (a : Nat) : fib a ≤ fib (a+1) := by
  cases a with
  | zero => decide
  | succ i =>
    change (fibPair i).2 ≤ (fibPair i).1 + (fibPair i).2
    omega

private theorem fib_mono {i j : Nat} (le : i≤j) : fib i≤fib j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_step _)

abbrev CoversAt (n m : Nat) (d : Fin m → Nat) :=
  ∀ s : Fin 12, ∀ t : Fin 8, 2≤s.val → 2≤t.val →
    (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val + fib t.val^2
    3≤n-h → (n-h)%2=1 → ∃ j, 1<d j ∧ d j ∣ n-h

private theorem from_finite_cover {n m h : Nat} (small : n≤91) (d : Fin m → Nat)
    (cover : CoversAt n m d) (allowed : Eligible h) (positive : 3≤n-h) (odd : (n-h)%2=1) :
    ∃ j, 1<d j ∧ d j ∣ n-h := by
  obtain ⟨s,t,hs,ht,eligible,value⟩ := allowed
  have sb : s<12 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 12≤s by omega)
    change 144≤fib s at l
    omega
  have tb : t<8 := by
    apply Classical.byContradiction
    intro bad
    have l := fib_mono (show 8≤t by omega)
    change 21≤fib t at l
    have sq := Nat.mul_le_mul l l
    change 441≤fib t * fib t at sq
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at value
    omega
  rw [←value] at positive odd ⊢
  exact cover ⟨s,sb⟩ ⟨t,tb⟩ hs ht eligible positive odd

theorem finite_cover_has_factor {n m h : Nat} (small : n≤91) (d : Fin m → Nat)
    (cover : CoversAt n m d) (allowed : Eligible h) (positive : 3≤n-h) (odd : (n-h)%2=1) :
    ∃ j, 1<d j ∧ d j ∣ n-h := from_finite_cover small d cover allowed positive odd

theorem no_candidates_covered {n m k bound : Nat} (small : n≤91) (less : m<k)
    (d : Fin m → Nat) (cover : CoversAt n m d) : ¬CandidateConclusion k bound n := by
  intro yes
  obtain ⟨w,entries,pairs⟩ := yes
  have witness (i : Fin k) := from_finite_cover small d cover (entries i).1 (entries i).2.2.1 (entries i).2.2.2
  let color (i : Fin k) := Classical.choose (witness i)
  have factor (i : Fin k) : 1 < d (color i) ∧ d (color i) ∣ n-w i := Classical.choose_spec (witness i)
  have injective (i j : Fin k) (same : color i = color j) : i=j := by
    apply Classical.byContradiction
    intro ne
    have valNe : i.val≠j.val := fun e => ne (Fin.eq_of_val_eq e)
    have coprime : Coprime (n-w i) (n-w j) := by
      rcases Classical.em (i.val<j.val) with lt|lt
      · exact (pairs i j lt).2
      · exact (pairs j i (show j.val<i.val by omega)).2.symm
    have b := (factor j).2
    rw [←same] at b
    have div := Nat.dvd_gcd (factor i).2 b
    rw [coprime.gcd_eq_one] at div
    have one := Nat.eq_one_of_dvd_one div
    have big := (factor i).1
    omega
  have count := fin_width color injective
  omega

#print axioms no_candidates_covered
end A154258.ResidueCertificate.Core
