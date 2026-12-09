import WitegRejectedCoverProgress
import WitegRejectedRow13417
import WitegRejectedRow21701
import WitegRejectedRow23209
import WitegRejectedRow23549
import WitegRejectedRow15137
import WitegRejectedRow19489
import WitegRejectedRow24733
import WitegRejectedRow23909
import WitegRejectedRow17021
import WitegRejectedRow18617
import WitegRejectedRow17077
import WitegRejectedRow17977
import WitegRejectedRow18257
import WitegRejectedRow22013
import WitegRejectedRow22109
import WitegRejectedRow22961
import WitegRejectedRow23201
import WitegRejectedRow15773
import WitegRejectedRow6793
import WitegRejectedRow9941
import WitegRejectedRow14533
import WitegRejectedRow5693
import WitegRejectedRow7121
import WitegRejectedRow9781
import WitegRejectedRow7793
import WitegRejectedRow12413
import WitegRejectedRow17053
import WitegRejectedRow17881
import WitegRejectedRow19709
import WitegRejectedRow6133
import WitegRejectedRow8501
import WitegRejectedRow19237

namespace WitegOrdinaryBatch32
open WitegForest WitegRejectedCover WitegNumericInstructions

/-- The ordinary bases in the order of the original 32-case batch. -/
def bases : List Nat := [
  13417, 21701, 23209, 23549, 15137, 19489, 24733, 23909,
  17021, 18617, 17077, 17977, 18257, 22013, 22109, 22961,
  23201, 15773, 6793, 9941, 14533, 5693, 7121, 9781,
  7793, 12413, 17053, 17881, 19709, 6133, 8501, 19237]

/-- The corresponding cells from the registered numeric certificate table. -/
def cells : List Nat := [
  0x1e3e80fbeaeb6fd7fdab6dda3ada36f6f7aeef7defab476c6fb6d6beaed29,
  0x1e00ebbefb5d7d5bf5ff7fed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
  0xf01f7d5dadbd46ee8ddd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
  0xf007df5758c7b57affb51bebeaed075b475bdbdebbbddef7d5a37db6b5b2a,
  0xf01f6baddae36daeaed75aed063febbada35bdbdebbbddef7d5a37db6b5b2b,
  0x1e0003ed7ad83f5d58dff576d075d6836f6f7aeef77bdf57501bedb5f56ed2c,
  0xf01f7d5dadd71beb7ad7fdabaeb7683add1b7b7bd777bef7d5a37db6b5b2b,
  0x6e03ed75b75d6d7aeadbaf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b2e,
  0x3c07df575baebad7affb575d6ed01febadd1b7b7bd777bef7d5a37db6b5b2c,
  0x3c007df575b1faffb56eb6dff57683adae8dbdbdebbbddef7d5a37db6b5b29,
  0x7803efabac76b63f5ff6afab7d7d5da0eb68eb7b7bd777bef7d5a37db6b5b2a,
  0x1e00ebed5d5d7daebadfafb756df6bb68eb68dbdbdebbbddef7d5a37db6b5b34,
  0xf007df575dad8fabaf5f5d6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2b,
  0x3c07dbdf576b6fbd77ad7fdff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
  0x7803ed758c7eba8c6f6beaed075b41debed7b5bdbdebbbddef7d5a37db6b5b27,
  0x1e00efdaeb18ed1b5eba8ddeaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b29,
  0x3c07df576b6ed1bab5ebabd6bfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2a,
  0xf01ff7fd5f6b69f566ebfffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
  0xf0063d7dafb5ff6d6fd7fdff5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28,
  0x3c07df57db5b1d1d68dd1aebabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
  0x7803efabb58c7abebeb5ff6a37d7d5da0eb68eb7b7bd777bef7d5a37db6b5b29,
  0x3c01f7d5d631dac6ebad751beaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b2e,
  0xdc01f6bac63f5d46faedefabb683aed6d1d76aeedef5ddeef7bead1d7db6b5b28,
  0x1e003ed75da31fa3aeb7d751baf5f57683ada3b5bdbdebbbddef7d5a37db6b5b28,
  0x6e00fb5d6edac18deba8df5defabb683ada3aeaeedef5ddeef7bead1d7db6b5b2a,
  0x3c077fbfeaeb6fd7fffdffff55b6ed1d6d1b7b7bd777bef7d5a37db6b5b29,
  0x7803efabadd1eb5b1faeafab77afabb41d6d1f6b7b7bd777bef7d5a37db6b5b2b,
  0xf01f7d5f6d6c6301d5d75d7dabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
  0xf01dfbfabedad8c63746ebabffed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27,
  0x3c07df576b6eba3fd1febfeabfed5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2d,
  0x1e03efabb5b1d6375b475baeaf5eb5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b2f,
  0x1e00fbea3ad831baeb5ff6adb768ebfef7ddad1b7b7bd777bef7d5a37db6b5b27]

private theorem checked_cons {w c : Nat} {ws cs : List Nat}
    (head : test .ordinary w c = true) (tail : verify .ordinary ws cs = true) :
    verify .ordinary (w :: ws) (c :: cs) = true := by
  simp [verify, head, tail]

theorem checked_cells : verify .ordinary bases cells = true := by
  unfold bases cells
  refine checked_cons WitegRow13417.accepted ?_
  refine checked_cons WitegRow21701.accepted ?_
  refine checked_cons WitegRow23209.accepted ?_
  refine checked_cons WitegRow23549.accepted ?_
  refine checked_cons WitegRow15137.accepted ?_
  refine checked_cons WitegRow19489.accepted ?_
  refine checked_cons WitegRow24733.accepted ?_
  refine checked_cons WitegRow23909.accepted ?_
  refine checked_cons WitegRow17021.accepted ?_
  refine checked_cons WitegRow18617.accepted ?_
  refine checked_cons WitegRow17077.accepted ?_
  refine checked_cons WitegRow17977.accepted ?_
  refine checked_cons WitegRow18257.accepted ?_
  refine checked_cons WitegRow22013.accepted ?_
  refine checked_cons WitegRow22109.accepted ?_
  refine checked_cons WitegRow22961.accepted ?_
  refine checked_cons WitegRow23201.accepted ?_
  refine checked_cons WitegRow15773.accepted ?_
  refine checked_cons WitegRow6793.accepted ?_
  refine checked_cons WitegRow9941.accepted ?_
  refine checked_cons WitegRow14533.accepted ?_
  refine checked_cons WitegRow5693.accepted ?_
  refine checked_cons WitegRow7121.accepted ?_
  refine checked_cons WitegRow9781.accepted ?_
  refine checked_cons WitegRow7793.accepted ?_
  refine checked_cons WitegRow12413.accepted ?_
  refine checked_cons WitegRow17053.accepted ?_
  refine checked_cons WitegRow17881.accepted ?_
  refine checked_cons WitegRow19709.accepted ?_
  refine checked_cons WitegRow6133.accepted ?_
  refine checked_cons WitegRow8501.accepted ?_
  refine checked_cons WitegRow19237.accepted ?_
  rfl

theorem rows_closed : RowProofs .ordinary bases :=
  WitegNumericInstructions.rows .ordinary bases cells checked_cells

theorem restore (ws : List Nat) (rest : RowProofs .ordinary (remaining ws bases)) :
    RowProofs .ordinary ws :=
  merge_checked rows_closed rest

#print axioms checked_cells
#print axioms rows_closed
#print axioms restore

end WitegOrdinaryBatch32
