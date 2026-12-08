import Support53791FactorCore

namespace Erdos1052.Support53791.Instance.FactorCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem rows192 : Covers 192 208 := checkedBlock 192 16 (by decide +kernel)
private theorem rows208 : Covers 208 224 := checkedBlock 208 16 (by decide +kernel)
private theorem rows224 : Covers 224 240 := checkedBlock 224 16 (by decide +kernel)
private theorem rows240 : Covers 240 256 := checkedBlock 240 16 (by decide +kernel)

theorem band3 : Covers 192 256 := (join rows192 (join rows208 (join rows224 rows240)))

end Erdos1052.Support53791.Instance.FactorCertificate
