import CappedFourMRows

set_option maxRecDepth 4500000
set_option maxHeartbeats 0
namespace A154258.Bits.Cert4004000.Basis.CappedBasis4155484Rank1
open Multiplicity Capped

private theorem cover :
    (((marks (primeBits P 4004000) (extendedRows.map Prod.fst)).one ||| (2^5-1)) &&&
      (2^(4155484+1)-1)) = 2^(4155484+1)-1 := by decide +kernel

/-- The original witnesses are distinct primes each bounded by 4004000. -/
theorem within_budget {n : ℕ} (hl : 5≤n) (hu : n≤4155484) : One n 4004000 := by
  have len := (marks_spec (primeBits P 4004000) n (extendedRows.map Prod.fst)).1.mp
    (interval_bits cover hl hu)
  exact one_of_successes len (fun _ h => capped_witness (by decide) h)

#print axioms within_budget
end A154258.Bits.Cert4004000.Basis.CappedBasis4155484Rank1
