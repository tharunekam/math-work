module
public import CanonicalRestriction
public section
namespace Erdos132.Coverage.CanonicalBlocks
open CanonicalRestriction

/-- Split a checked enumeration after one site so the kernel evaluates at most
a bounded block of distinct orderings in a single closed decision. -/
theorem join (test : List (Fin 6) → Bool) (n : Nat) (seen : List (Fin 6))
    (h0 : (if (0 : Fin 6) ∈ seen then true else orders test n (0 :: seen)) = true)
    (h1 : (if (1 : Fin 6) ∈ seen then true else orders test n (1 :: seen)) = true)
    (h2 : (if (2 : Fin 6) ∈ seen then true else orders test n (2 :: seen)) = true)
    (h3 : (if (3 : Fin 6) ∈ seen then true else orders test n (3 :: seen)) = true)
    (h4 : (if (4 : Fin 6) ∈ seen then true else orders test n (4 :: seen)) = true)
    (h5 : (if (5 : Fin 6) ∈ seen then true else orders test n (5 :: seen)) = true) :
    orders test (n+1) seen = true := by
  change ((if (0 : Fin 6) ∈ seen then true else orders test n (0 :: seen)) && ((if (1 : Fin 6) ∈ seen then true else orders test n (1 :: seen)) && ((if (2 : Fin 6) ∈ seen then true else orders test n (2 :: seen)) && ((if (3 : Fin 6) ∈ seen then true else orders test n (3 :: seen)) && ((if (4 : Fin 6) ∈ seen then true else orders test n (4 :: seen)) && ((if (5 : Fin 6) ∈ seen then true else orders test n (5 :: seen)) && true)))))) = true
  simp only [h0, h1, h2, h3, h4, h5, Bool.true_and]

end Erdos132.Coverage.CanonicalBlocks
#print axioms Erdos132.Coverage.CanonicalBlocks.join
