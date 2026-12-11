import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles4637
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[12]? = some 4637 ∧
    sixHolesCells[12]? = some 0x38df5d0746e80306f5efebfeffaa03eb507f6beafdfaaf7deaed7af5deb000013bad6dbaebabbb41f683d68ed75bbfd7fdfff5401d75fead7aeaef5f7f55dad1da0009e3aebd7bfea00306363bd5baff5ff6baf7bb5daea369eef7a3eafadf7adaf7aeeeb6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 4637 0x38df5d0746e80306f5efebfeffaa03eb507f6beafdfaaf7deaed7af5deb000013bad6dbaebabbb41f683d68ed75bbfd7fdfff5401d75fead7aeaef5f7f55dad1da0009e3aebd7bfea00306363bd5baff5ff6baf7bb5daea369eef7a3eafadf7adaf7aeeeb6bdfdef7fd8ff7dff6ffbd5a0f5fbbebab5b37 = true := by decide +kernel

theorem closed : (searchMode 4637 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles4637
