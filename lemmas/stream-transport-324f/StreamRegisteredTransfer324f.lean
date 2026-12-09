import WitegRegisteredTableAlignment324f
import StreamTableApplications324f

namespace StreamRegisteredTransfer324f
open WitegForest WitegNumericInstructions WitegPrintableRows WitegRejectedCover
open StreamRelabel324f StreamTableApplications324f WitegRegisteredTableAlignment324f
open WitegDecodedTransport

theorem ordinary_alignment : PairwiseInputs unpack ordinaryCells ordinaryStreams :=
  pairwise_of_rows ordinary_table

theorem six_holes_alignment : PairwiseInputs unpack sixHolesCells sixHolesStreams :=
  pairwise_of_rows sixHoles_table

theorem ordinary_packed_of_guarded
    (ok : verifyWith (WitegGuardedStream.test .ordinary) ordinaryRows ordinaryStreams = true) :
    verify .ordinary ordinaryRows ordinaryCells = true :=
  verify_from_rows ordinary_table ok

theorem six_holes_packed_of_guarded
    (ok : verifyWith (WitegGuardedStream.test .sixHoles) sixHoleRows sixHolesStreams = true) :
    verify .sixHoles sixHoleRows sixHolesCells = true :=
  verify_from_rows sixHoles_table ok

theorem finish_from_registered_guarded
    (ordinary : verifyWith (WitegGuardedStream.test .ordinary) ordinaryRows ordinaryStreams = true)
    (six : verifyWith (WitegGuardedStream.test .sixHoles) sixHoleRows sixHolesStreams = true) :
    RowsClosed :=
  finish (ordinary_packed_of_guarded ordinary) (six_holes_packed_of_guarded six)

#print axioms ordinary_alignment
#print axioms six_holes_alignment
#print axioms ordinary_packed_of_guarded
#print axioms six_holes_packed_of_guarded
#print axioms finish_from_registered_guarded
end StreamRegisteredTransfer324f
