import E19V3FixedCoverage

namespace E19V3FixedBanks

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem six_painted : Painted generalSix := six_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem seven_painted : Painted crossedSeven := seven_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem eight_painted : Painted tripleEight := eight_of (by decide +kernel)

set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem nine_painted : Painted nonmatchingNine := nine_of (by decide +kernel)

end E19V3FixedBanks
namespace E19V3FixedCoverage
set_option maxRecDepth 240000 in
set_option maxHeartbeats 0 in
theorem all_regular : regularity = true := by decide +kernel
theorem six_complete : E19PartialChild.RankComplete 6 :=
  six_original E19V3FixedBanks.six_painted all_regular
end E19V3FixedCoverage
#print axioms E19V3FixedBanks.six_painted
#print axioms E19V3FixedBanks.seven_painted
#print axioms E19V3FixedBanks.eight_painted
#print axioms E19V3FixedBanks.nine_painted
#print axioms E19V3FixedCoverage.all_regular
#print axioms E19V3FixedCoverage.six_complete
