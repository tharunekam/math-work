prelude
import SingletonSegment

namespace Rule30VerifiedRow
open Rule30Packed (packed)
open Rule30SingletonSegment (advance packed_add)

def row0 : Nat := 1
theorem at0 : packed 0=row0 := rfl

def row68 : Nat := 0x11302f85e04b5c56d4730f76f7442f1e713
set_option maxRecDepth 160000 in
set_option maxHeartbeats 24000000 in
theorem at68 : packed 68=row68 := calc
  packed 68 = advance 68 (packed 0) := packed_add 0 68
  _ = advance 68 row0 := congrArg (advance 68) at0
  _ = _ := rfl

def row512 : Nat := 0x1000000d9d5bacad1f4ed9f394be59e3b8aaa2a678a6493f8b76cd7016b3b9a384ad0068b9c1c80a50c02af16ad213296f3ec966fda62a04d37be3c0acbf29b9647d88c1d3b210d0037c157960e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713
set_option maxRecDepth 160000 in
set_option maxHeartbeats 24000000 in
theorem at512 : packed 512=row512 := calc
  packed 512 = advance 444 (packed 68) := packed_add 68 444
  _ = advance 444 row68 := congrArg (advance 444) at68
  _ = _ := rfl

def row666 : Nat := 0x1343064c6150aa67476ad907dc3b9be48dd2380295b1e142bfde6646240bb1006c84a4e7b41558631955038667966d5c3b5e901a8fdf20b40a698681bc0aba52c8dd118f66fb9af2bd20ac93533c20a294af16406712b3f1b848fa50b4fd8a6942c2992fa69efa8a97e21f6ba201fda2f415fb9d6b07119d482d3e8ec975d92b412ea590c25f121d716018482879d1e524659ac1aac6aac3c6c5074a4d4b3364d317614cad3a13
set_option maxRecDepth 160000 in
set_option maxHeartbeats 24000000 in
theorem at666 : packed 666=row666 := calc
  packed 666 = advance 154 (packed 512) := packed_add 512 154
  _ = advance 154 row512 := congrArg (advance 154) at512
  _ = _ := rfl

end Rule30VerifiedRow
#print axioms Rule30VerifiedRow.at666
