import Support53791FactorCore

namespace Erdos1052.Support53791.Instance.FactorCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rows000 : Covers 0 16 := checkedBlock 0 16 (by decide +kernel)
private theorem rows016 : Covers 16 32 := checkedBlock 16 16 (by decide +kernel)
private theorem rows032 : Covers 32 48 := checkedBlock 32 16 (by decide +kernel)
private theorem rows048 : Covers 48 64 := checkedBlock 48 16 (by decide +kernel)

theorem band0 : Covers 0 64 := (join rows000 (join rows016 (join rows032 rows048)))

end Erdos1052.Support53791.Instance.FactorCertificate
