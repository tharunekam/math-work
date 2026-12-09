module
public import TranslatedCore
import Checked10304001
import Checked3496444

public section
namespace A154258.SegmentedPrimeCover
theorem short_attainment_core : CoreBounded 121397 3527890 := by
  refine ⟨3406493,26,3,by decide,?_,?_⟩
  · exact unit_factors (origin := 3375040) (j := 31453) (by decide)
      (by decide) (by decide) B3496444.prime_bits (by decide +kernel)
  · decide +kernel

theorem middle_attainment_core : CoreBounded 188497 10364108 := by
  refine ⟨10175611,24,14,by decide,?_,?_⟩
  · exact unit_factors (origin := 10115504) (j := 60107) (by decide)
      (by decide) (by decide) B10304001.prime_bits (by decide +kernel)
  · decide +kernel

#print axioms short_attainment_core
#print axioms middle_attainment_core
end A154258.SegmentedPrimeCover
