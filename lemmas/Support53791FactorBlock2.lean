import Support53791FactorCore

namespace Erdos1052.Support53791.Instance.FactorCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rows128 : Covers 128 144 := checkedBlock 128 16 (by decide +kernel)
private theorem rows144 : Covers 144 160 := checkedBlock 144 16 (by decide +kernel)
private theorem rows160 : Covers 160 176 := checkedBlock 160 16 (by decide +kernel)
private theorem rows176 : Covers 176 192 := checkedBlock 176 16 (by decide +kernel)

theorem band2 : Covers 128 192 := (join rows128 (join rows144 (join rows160 rows176)))

end Erdos1052.Support53791.Instance.FactorCertificate
