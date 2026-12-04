module

public import Witness

@[expose] public section
namespace JSP801

/-- Fabian Arévalo's September 2026 example, Proposition 6.1.
https://fabianarevalo.com/dissociated-subsets -/
def arevalo24 : List ℕ := (List.range 21).map (·+1) ++ [24,25,27]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem arevalo24_check : excludes arevalo24 6 1 = true := by decide +kernel

#print axioms arevalo24_check
end JSP801
