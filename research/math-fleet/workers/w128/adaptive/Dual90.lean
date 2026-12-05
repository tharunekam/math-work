import VerifiedBank

namespace FourTermInterval.AffineCover.Dual90

set_option maxHeartbeats 0
set_option maxRecDepth 16384

private def tree0 : Certificate :=
  (.dual 1 [⟨24,1,18,11,1⟩, ⟨0,1,24,14,1⟩, ⟨42,1,24,14,1⟩, ⟨66,1,24,14,1⟩])

private theorem passed0 : check 90 53 verifiedBank tree0 [] [] = true := by decide +kernel

theorem upperBound {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 53 :=
  upper verifiedBank_sound tree0 passed0 free

#print axioms upperBound

end FourTermInterval.AffineCover.Dual90
