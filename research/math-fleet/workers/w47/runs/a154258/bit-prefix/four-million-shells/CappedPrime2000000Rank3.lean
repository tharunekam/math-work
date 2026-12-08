import CappedFourMRows

set_option maxRecDepth 4500000
set_option maxHeartbeats 0
namespace A154258.Bits.Cert4004000.Basis.CappedPrime2000000Rank3
open Multiplicity Capped

private theorem cover :
    (((marks (primeBits P 1977551) (extendedRows.map Prod.fst)).three ||| (2^12-1)) &&&
      (2^(2000000+1)-1)) = 2^(2000000+1)-1 := by decide +kernel

/-- The original witnesses are distinct primes each bounded by 1977551. -/
theorem within_budget {n : ℕ} (hl : 12≤n) (hu : n≤2000000) : Three n 1977551 := by
  have len := (marks_spec (primeBits P 1977551) n (extendedRows.map Prod.fst)).2.2.mp
    (interval_bits cover hl hu)
  have nd : (successes (primeBits P 1977551) n (extendedRows.map Prod.fst)).Nodup := extended_distinct.filter _
  exact three_of_successes len nd (fun _ h => capped_witness (by decide) h)

#print axioms within_budget
end A154258.Bits.Cert4004000.Basis.CappedPrime2000000Rank3
