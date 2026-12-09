module
public import UniformBudget
import FourMillionBudget
import ShortLower

public section
namespace A154258.SegmentedPrimeCover
open A154258.Bits

theorem short_least_original {p s t : Nat} (prime : p.Prime) (hs : 1 < s) (ht : 1 < t)
    (eq : p + Nat.fib s + Nat.fib t ^ 2 = 3527890) :
    121397 ≤ Nat.fib s + Nat.fib t ^ 2 := by
  have ce : p + (Core.fibPair s).1 + (Core.fibPair t).1 ^ 2 = 3527890 := by
    simpa only [Core.fibPair_eq] using eq
  simpa only [Core.fibPair_eq] using Short.least_shift_at_3527890 p s t
    ((Core.prime_iff_unit_factors p).mp prime).2 hs ht ce

theorem bounded_original_four {n : Nat} (lo : 5 ≤ n) (hi : n ≤ 4004000) :
    OriginalBounded 121397 n := original_of_core (four_million_budget lo hi)

theorem exact_four_million_budget (cap : Nat) : UniformBudget cap 4004000 ↔ 121397 ≤ cap := by
  constructor
  · intro h
    obtain ⟨p,s,t,prime,_,hs,ht,_,bound,eq⟩ := h 3527890 (by decide) (by decide)
    exact Nat.le_trans (short_least_original prime hs ht eq) bound
  · intro hcap n lo hi
    obtain ⟨p,s,t,prime,odd,hs,ht,par,small,eq⟩ := bounded_original_four lo hi
    exact ⟨p,s,t,prime,odd,hs,ht,par,Nat.le_trans small hcap,eq⟩

#print axioms short_least_original
#print axioms bounded_original_four
#print axioms exact_four_million_budget
end A154258.SegmentedPrimeCover
