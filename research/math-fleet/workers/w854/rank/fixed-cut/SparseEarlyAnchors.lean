import SparseWindowCore

namespace W854.SparseEarlyAnchors
open H2SegT W854.SparseWindows W854.SparseRanks

set_option maxRecDepth 250000
set_option maxHeartbeats 60000000

private def rows_small_0 : List (ℕ × ℕ) := [(524286, 80997)]

private theorem cert_small_0 : Valid 0 0 rows_small_0 :=
  segment (origin := 0) (start := 0) (S := 524286) (initial := 0)
    rows_small_0 (by decide) (by simp) (by decide +kernel)

private def rows_small_1 : List (ℕ × ℕ) := [(62301, 89964), (279880, 120706), (346725, 130012), (524286, 154584)]

private theorem cert_small_1 : Valid 0 524286 rows_small_1 :=
  segment (origin := 0) (start := 524286) (S := 524286) (initial := 80997)
    rows_small_1 (by decide) (cert_small_0 (524286, 80997) (by decide)) (by decide +kernel)

theorem prime_1173174 : Nat.primeCounting 1173174 = 90991 :=
  bootstrap (x := 1173174) (c := 89964) (by decide) (by decide)
    (cert_small_1 (62301, 89964) (by decide))

theorem prime_1608331 : Nat.primeCounting 1608331 = 121733 :=
  bootstrap (x := 1608331) (c := 120706) (by decide) (by decide)
    (cert_small_1 (279880, 120706) (by decide))

theorem prime_1742022 : Nat.primeCounting 1742022 = 131039 :=
  bootstrap (x := 1742022) (c := 130012) (by decide) (by decide)
    (cert_small_1 (346725, 130012) (by decide))

end W854.SparseEarlyAnchors

#print axioms W854.SparseEarlyAnchors.prime_1173174
#print axioms W854.SparseEarlyAnchors.prime_1608331
#print axioms W854.SparseEarlyAnchors.prime_1742022
