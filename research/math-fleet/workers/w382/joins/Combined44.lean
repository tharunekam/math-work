import Archive45Coverage
import Conditional44

namespace Erdos142Interval90.CertifiedContiguous
open FourTermInterval Erdos142Interval90.CatalogueCNF

theorem exact_density {s : Nat → Bool} (free : Free s 90) :
    (41 ≤ count s 0 90 → count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22) ∧
    count s 0 90 ≤ 44 :=
  of_original_coverage Erdos142Interval90.Archive45.GeometricCoverage.covered free

theorem upper44 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 44 :=
  (exact_density free).2

end Erdos142Interval90.CertifiedContiguous
