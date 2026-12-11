import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary24169
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[823]? = some 24169 ∧
    ordinaryCells[823]? = some 0x1f6bed603dea0f40001db680ed63d6d6d6c126d1d13d00000001dfd475aeb5fad1d5d75adb7aef57ef7f680fb7beafb756dea037d01bebed5ff7fd56d8f680eb68dbaf76ffb5f7df6ef7df7dfbefafafffbffeabaeedef5ef76ffb7d8f7ddefaba80fb5ff6dd5f56ed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 24169 0x1f6bed603dea0f40001db680ed63d6d6d6c126d1d13d00000001dfd475aeb5fad1d5d75adb7aef57ef7f680fb7beafb756dea037d01bebed5ff7fd56d8f680eb68dbaf76ffb5f7df6ef7df7dfbefafafffbffeabaeedef5ef76ffb7d8f7ddefaba80fb5ff6dd5f56ed2f = true := by decide +kernel

theorem closed : (searchMode 24169 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary24169
