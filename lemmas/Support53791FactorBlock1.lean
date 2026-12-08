import Support53791FactorCore

namespace Erdos1052.Support53791.Instance.FactorCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rows064 : Covers 64 80 := checkedBlock 64 16 (by decide +kernel)
private theorem rows080 : Covers 80 96 := checkedBlock 80 16 (by decide +kernel)
private theorem rows096 : Covers 96 112 := checkedBlock 96 16 (by decide +kernel)
private theorem rows112 : Covers 112 128 := checkedBlock 112 16 (by decide +kernel)

theorem band1 : Covers 64 128 := (join rows064 (join rows080 (join rows096 rows112)))

end Erdos1052.Support53791.Instance.FactorCertificate
