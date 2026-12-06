import W160C925Part0

namespace W160Conic925
open W160TenPacket W160TenMeaning W160TenCover W160TenCones
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 0

private def complete : Cover 16 :=
  .split cond0 (.split cond1 (.split cond2 (.split cond3 (subtree0) (.split cond4 (subtree1) (subtree2))) (subtree3)) (subtree4)) (.split cond10 (subtree5) (subtree6))

private theorem checked : validate charts [] complete = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨checked0, Bool.and_eq_true_iff.mpr ⟨checked1, checked2⟩⟩, checked3⟩, checked4⟩, Bool.and_eq_true_iff.mpr ⟨checked5, checked6⟩⟩

end W160Conic925

namespace W160TenRoot925

/-- Every weighting in the original ten-class simplex has a real sparse half. -/
theorem sparse_root : W160TenCover.Good W160Conic925.rootWeights :=
  W160TenCones.transport _ _ W160Conic925.all_honest W160Conic925.complete W160Conic925.checked

end W160TenRoot925
