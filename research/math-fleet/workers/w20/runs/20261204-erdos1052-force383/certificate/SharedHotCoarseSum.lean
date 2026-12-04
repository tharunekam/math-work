import Mathlib

/- Append within the same combined Lean module as SharedPriceBands100, after
CertificateCachedCoarseSum/CachedCoarseSumSemantics. This uses the existing
private hotTable definition; no copy of its literal data is introduced. -/
namespace FleetCertificate.SharedPrice
open W20ShortFactorDispatch

def hotCoarseSumLeaf : State → Bool := cacheCoarseSumLeaf isComposite hotTable

theorem hotCoarseSumLeaf_sound (small : smallPureCheck isComposite = true)
    (s : State) (accepted : hotCoarseSumLeaf s = true) : ¬ Counterexample s :=
  cacheCoarseSumLeaf_sound isComposite (fun _ h => isComposite_sound h) small
    hotTable hotTable_valid s accepted

end FleetCertificate.SharedPrice
