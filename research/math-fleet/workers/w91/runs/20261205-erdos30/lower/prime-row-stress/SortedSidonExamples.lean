import SortedSidonCertificate

namespace W91.SortedSidonExamples

open W91.SortedSidonCertificate

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def ruler8 : List ℕ := [1, 3, 9, 22, 23, 26, 33, 38]

theorem ruler8_bound :
    8 ≤ (Finset.Icc 1 38 : Finset ℕ).maxSidonSubsetCard :=
  interval_of_bitmap ruler8 38 (by decide) (by decide) (by decide +kernel)

private def ruler37 : List ℕ := [1, 5, 27, 54, 71, 104, 116, 162, 172, 292, 322, 377, 424, 448, 502, 511, 517, 531, 621, 623, 644, 655, 660, 695, 696, 703, 760, 791, 858, 877, 919, 937, 1060, 1085, 1088, 1169, 1182]

theorem ruler37_bound :
    37 ≤ (Finset.Icc 1 1182 : Finset ℕ).maxSidonSubsetCard :=
  interval_of_bitmap ruler37 1182 (by decide) (by decide) (by decide +kernel)

end W91.SortedSidonExamples
