import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20353
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[662]? = some 20353 ∧
    ordinaryCells[662]? = some 0x3eed5da3abb5e80ee8ead6bb5f6af41fadbbdd7e3bbbeefbeeafda800ebdf560fab1af5fdabaddd01f7efdeb5da03ed75836df5d6b76af5d46baebefabeaed007d51d6ead1ff56bd83b076eec07d475b1bfebfeb44003beeafab7fd5dbeb7deb6f5fdaf7aeefbd77783db7def7bbdfead018df6fb6fab5b2d := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20353 0x3eed5da3abb5e80ee8ead6bb5f6af41fadbbdd7e3bbbeefbeeafda800ebdf560fab1af5fdabaddd01f7efdeb5da03ed75836df5d6b76af5d46baebefabeaed007d51d6ead1ff56bd83b076eec07d475b1bfebfeb44003beeafab7fd5dbeb7deb6f5fdaf7aeefbd77783db7def7bbdfead018df6fb6fab5b2d = true := by decide +kernel

theorem closed : (searchMode 20353 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20353
