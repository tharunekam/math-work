import NextHundredComplete
import TwoMExact
namespace A154258.NextHundredThousand
theorem original_through_2100000 (n : ℕ) (lo : 5≤n) (hi : n≤2100000) : Original n := by
  by_cases lower : n≤2000000
  · exact A154258.Bits.Cert2000000.Basis.exact_two_million n lo lower
  · exact exact_next_hundred_thousand n (by omega) hi
#print axioms original_through_2100000
end A154258.NextHundredThousand
