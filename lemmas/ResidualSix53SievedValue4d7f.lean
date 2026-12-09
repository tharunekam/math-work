import ResidualSixSievedBand4d7f

namespace ResidualEffectiveBound

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000 in
theorem sieved_band_53_value_4d7f :
    sievedBandSix4d7f earlyPrimeTest4d7f (2^72) 6 32 53 3 = true := by decide +kernel

end ResidualEffectiveBound
#print axioms ResidualEffectiveBound.sieved_band_53_value_4d7f
