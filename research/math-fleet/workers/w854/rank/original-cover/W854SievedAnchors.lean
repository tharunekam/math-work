import W854SieveCover
import W854FiveAnchorCover

namespace W854.OriginalCover

def divisors30030 : List ℕ := [2,3,5,7,11,13]

def withSmallAnchor : Finset (ℕ × ℕ) := insert (13,6) fiveAnchors

theorem withSmallAnchorValues : ∀ a ∈ withSmallAnchor, Nat.primeCounting a.1 = a.2 := by
  intro a ha
  rcases Finset.mem_insert.mp ha with h | prev
  · subst a
    decide +kernel
  · exact fiveAnchorValues a prev

theorem period30030 (n j : ℕ) :
    sieveCount divisors30030 (n+30030*j) = sieveCount divisors30030 n +
      j * Nat.count (fun x => survives divisors30030 x = true) 30030 := by
  apply wheel_count
  intro d hd
  simp only [divisors30030,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem original_of_sieved_residual
    (forward_bound : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1)
    (remaining : SieveResidual withSmallAnchor milestone divisors30030 13) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  apply residual_suffices withSmallAnchor withSmallAnchorValues milestone (all_prefixes forward_bound)
  apply sieve_residual_suffices withSmallAnchorValues _ remaining
  intro d hd
  simp only [divisors30030,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end W854.OriginalCover

#print axioms W854.OriginalCover.withSmallAnchorValues
#print axioms W854.OriginalCover.period30030
#print axioms W854.OriginalCover.original_of_sieved_residual
