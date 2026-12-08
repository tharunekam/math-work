import CappedFourMRows

set_option maxRecDepth 4500000
set_option maxHeartbeats 0
namespace A154258.Bits.Cert4004000.Basis.CappedPrime4004000Rank3
open Multiplicity Capped

private theorem cover :
    (((marks (primeBits P 3971141) (extendedRows.map Prod.fst)).three ||| (2^12-1)) &&&
      (2^(4004000+1)-1)) = 2^(4004000+1)-1 := by decide +kernel

/-- The original witnesses are distinct primes each bounded by 3971141. -/
theorem within_budget {n : ℕ} (hl : 12≤n) (hu : n≤4004000) : Three n 3971141 := by
  have len := (marks_spec (primeBits P 3971141) n (extendedRows.map Prod.fst)).2.2.mp
    (interval_bits cover hl hu)
  have nd : (successes (primeBits P 3971141) n (extendedRows.map Prod.fst)).Nodup := extended_distinct.filter _
  exact three_of_successes len nd (fun _ h => capped_witness (by decide) h)

#print axioms within_budget
end A154258.Bits.Cert4004000.Basis.CappedPrime4004000Rank3
