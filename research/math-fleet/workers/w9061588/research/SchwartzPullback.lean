import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

namespace YangMillsCountermodel

/-- Pull back a Schwartz test function by the inverse affine Poincaré transformation. -/
noncomputable def affinePullback (s : PoincareCoordinates) (f : TestFunction) : TestFunction :=
  SchwartzMap.compSubConstCLM ℂ s.2
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.ofUnit s.1.val⁻¹) f)

@[simp] theorem affinePullback_apply (s : PoincareCoordinates) (f : TestFunction) (x : Spacetime) :
    affinePullback s f x = f ((s.1.val⁻¹).val (x - s.2)) := rfl

end YangMillsCountermodel
