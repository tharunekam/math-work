import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary16189
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[496]? = some 16189 ∧
    ordinaryCells[496]? = some 0x1ffdb6fffb6dbdedebef58fa00fb5d6fabf5d5f5758eb5df5adda00027809effa8fb5d5feb47501c07dab47febdaeb7d46d03ed5bddfef440dd476d7475bdf57bbb7af7aef7aeefeff7bfedbaf7defbbead1c7d1ff6afab6376d3ea3ad1beb6badebdf7db756beaed2b := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 16189 0x1ffdb6fffb6dbdedebef58fa00fb5d6fabf5d5f5758eb5df5adda00027809effa8fb5d5feb47501c07dab47febdaeb7d46d03ed5bddfef440dd476d7475bdf57bbb7af7aef7aeefeff7bfedbaf7defbbead1c7d1ff6afab6376d3ea3ad1beb6badebdf7db756beaed2b = true := by decide +kernel

theorem closed : (searchMode 16189 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary16189
