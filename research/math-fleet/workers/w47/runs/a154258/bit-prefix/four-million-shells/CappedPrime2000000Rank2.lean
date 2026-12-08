import CappedFourMRows

set_option maxRecDepth 4500000
set_option maxHeartbeats 0
namespace A154258.Bits.Cert4004000.Basis.CappedPrime2000000Rank2
open Multiplicity Capped

private theorem cover :
    (((marks (primeBits P 1951489) (extendedRows.map Prod.fst)).two ||| (2^7-1)) &&&
      (2^(2000000+1)-1)) = 2^(2000000+1)-1 := by decide +kernel

/-- The original witnesses are distinct primes each bounded by 1951489. -/
theorem within_budget {n : ℕ} (hl : 7≤n) (hu : n≤2000000) : Two n 1951489 := by
  have len := (marks_spec (primeBits P 1951489) n (extendedRows.map Prod.fst)).2.1.mp
    (interval_bits cover hl hu)
  have nd : (successes (primeBits P 1951489) n (extendedRows.map Prod.fst)).Nodup := extended_distinct.filter _
  exact two_of_successes len nd (fun _ h => capped_witness (by decide) h)

#print axioms within_budget
end A154258.Bits.Cert4004000.Basis.CappedPrime2000000Rank2
