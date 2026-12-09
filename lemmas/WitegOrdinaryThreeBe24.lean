import WitegRejectedCoverProgress
import WitegBoundRow14629
import WitegBoundRow18493
import WitegBoundRow24317

namespace WitegCertified

theorem ordinaryRows14629_18493_24317 :
    WitegRejectedCover.RowProofs .ordinary [14629, 18493, 24317] :=
  ⟨row14629, row18493, row24317, True.intro⟩

#print axioms ordinaryRows14629_18493_24317

theorem ordinaryRows_of_remaining14629_18493_24317 (xs : List Nat)
    (rest : WitegRejectedCover.RowProofs .ordinary
      (WitegRejectedCover.remaining xs [14629, 18493, 24317])) :
    WitegRejectedCover.RowProofs .ordinary xs :=
  WitegRejectedCover.merge_checked ordinaryRows14629_18493_24317 rest

#print axioms ordinaryRows_of_remaining14629_18493_24317

end WitegCertified
