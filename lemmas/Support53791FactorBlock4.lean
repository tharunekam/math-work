import Support53791FactorCore

namespace Erdos1052.Support53791.Instance.FactorCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rows256 : Covers 256 272 := checkedBlock 256 16 (by decide +kernel)
private theorem rows272 : Covers 272 288 := checkedBlock 272 16 (by decide +kernel)
private theorem rows288 : Covers 288 304 := checkedBlock 288 16 (by decide +kernel)
private theorem rows304 : Covers 304 305 := checkedBlock 304 1 (by decide +kernel)

theorem band4 : Covers 256 305 := (join rows256 (join rows272 (join rows288 rows304)))

end Erdos1052.Support53791.Instance.FactorCertificate
