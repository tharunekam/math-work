import GapPrimeData
import RunnerUpPrime
import RunnerUpSpacing

namespace SunA154258.ConsecutiveShifts.SharpRunnerUpGap
open SunA154258.ConsecutiveShifts
open PrimeObstructions RunnerUpPrime LeastBases RunnerUpSpacing

def base : Nat := 477824319377
def first : List Nat := [0,6,12,32,44,60,80]
def second : List Nat := [0,6,12,46,52,84,96]

theorem odd_of_root (n : Nat) (mem : n∈Pratt.roots) : OddPrime n := by
  have all : Pratt.roots.all (fun q => 3≤q && q%2==1) = true := by decide +kernel
  have data := List.all_eq_true.mp all n mem
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at data
  refine ⟨data.1,data.2,?_⟩
  intro d lo hi zero
  exact (Nat.prime_def_lt'.mp (Pratt.roots_prime n mem)).2 d lo hi (Nat.dvd_of_mod_eq_zero zero)

theorem first_primes (d : Nat) (h : d∈first) : OddPrime (base+d) := by
  have all : first.all (fun t => decide (base+t∈Pratt.roots)) = true := by decide +kernel
  exact odd_of_root _ (of_decide_eq_true (List.all_eq_true.mp all d h))

theorem second_primes (d : Nat) (h : d∈second) : OddPrime (base+20+d) := by
  have all : second.all (fun t => decide (base+20+t∈Pratt.roots)) = true := by decide +kernel
  exact odd_of_root _ (of_decide_eq_true (List.all_eq_true.mp all d h))

theorem two_blocks (j : Fin 126) :
    primeCovers first base (base+(2+j.val)) ∧
    primeCovers second (base+20) ((base+20)+(2+j.val)) := by
  have lim := j.isLt
  exact ⟨family_covers _ (by decide) _ _ first_primes (by omega) (by omega),
         family_covers _ (by decide) _ _ second_primes (by omega) (by omega)⟩

theorem exact_minimum_gap :
    (∀ (r s : Report), r∈reports → s∈reports → ∀ b c, b<c → Fits r b → Fits s c → 20≤c-b) ∧
    (∃ (r s : Report), r∈reports ∧ s∈reports ∧ Fits r base ∧ Fits s (base+20)) := by
  refine ⟨fun r s hr hs b c h hb hc => gap_at_least_twenty r s hr hs b c h hb hc, ?_⟩
  exact ⟨reports.get ⟨1,by decide⟩,reports.get ⟨2,by decide⟩,
    List.get_mem _ _,List.get_mem _ _,first_primes,second_primes⟩

#print axioms two_blocks
#print axioms exact_minimum_gap
end SunA154258.ConsecutiveShifts.SharpRunnerUpGap
