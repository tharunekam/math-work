import WitegFirstOrdinaryBlock
import WitegRejectedRow4993
import WitegRejectedRow5653
import WitegRejectedRow8681
import WitegRejectedRow15173
import WitegRejectedRow15809
import WitegRejectedRow19993
import WitegRejectedRow24109
import WitegRejectedRow24421
import WitegRejectedRow7309
import WitegRejectedRow9629
import WitegRejectedRow24133
import WitegRejectedRow8093
import WitegRejectedRow3389
import WitegRejectedRow16481
import WitegRejectedRow20533
import WitegRejectedRow3673
import WitegRejectedRow5881
import WitegRejectedRow10861
import WitegRejectedRow12973
import WitegRejectedRow16633
import WitegRejectedRow20249
import WitegRejectedRow20921
import WitegRejectedRow23957
import WitegRejectedRow14009
import WitegRejectedRow7193
import WitegRejectedRow11393
import WitegRejectedRow17957
import WitegRejectedRow18097
import WitegRejectedRow19717
import WitegRejectedRow22073
namespace WitegFortySixOrdinaryRows
open WitegForest WitegRejectedCover
def batch : List Nat := [4993, 5653, 8681, 15173, 15809, 19993, 24109, 24421, 7309, 9629, 24133, 8093, 3389, 16481, 20533, 3673, 5881, 10861, 12973, 16633, 20249, 20921, 23957, 14009, 7193, 11393, 17957, 18097, 19717, 22073]
theorem batch_closed : RowProofs .ordinary batch :=
  ⟨WitegRow4993.rejected, WitegRow5653.rejected, WitegRow8681.rejected, WitegRow15173.rejected, WitegRow15809.rejected, WitegRow19993.rejected, WitegRow24109.rejected, WitegRow24421.rejected, WitegRow7309.rejected, WitegRow9629.rejected, WitegRow24133.rejected, WitegRow8093.rejected, WitegRow3389.rejected, WitegRow16481.rejected, WitegRow20533.rejected, WitegRow3673.rejected, WitegRow5881.rejected, WitegRow10861.rejected, WitegRow12973.rejected, WitegRow16633.rejected, WitegRow20249.rejected, WitegRow20921.rejected, WitegRow23957.rejected, WitegRow14009.rejected, WitegRow7193.rejected, WitegRow11393.rejected, WitegRow17957.rejected, WitegRow18097.rejected, WitegRow19717.rejected, WitegRow22073.rejected, trivial⟩
def known : List Nat := (ordinaryRows.take 13 ++ [6397,18917,4513]) ++ batch
theorem known_closed : RowProofs .ordinary known :=
  splice (splice WitegFirstOrdinaryBlock.firstThirteen WitegFirstOrdinaryBlock.threeCompact) batch_closed

theorem each {mode : Mode} {ws : List Nat} (h : RowProofs mode ws) :
    ∀ w ∈ ws, (searchMode w 53 mode).unresolved = 0 := by
  induction ws with
  | nil => simp
  | cons a t ih =>
    intro w hw
    rcases List.mem_cons.mp hw with he | ht
    · subst w
      exact h.1
    · exact ih h.2 w ht

def remaining := ordinaryRows.filter fun w => !(known.contains w)

theorem remaining_count : remaining.length = 803 := by decide +kernel

theorem ordinary_closed (rest : RowProofs .ordinary remaining) :
    ∀ w ∈ ordinaryRows, (searchMode w 53 .ordinary).unresolved = 0 := by
  intro w hw
  by_cases h : w ∈ known
  · exact each known_closed w h
  · apply each rest w
    exact List.mem_filter.mpr ⟨hw, by simpa using h⟩

theorem finish (rest : RowProofs .ordinary remaining) (holes : RowProofs .sixHoles sixHoleRows) :
    RowsClosed := ⟨ordinary_closed rest, each holes⟩

#print axioms batch_closed
#print axioms known_closed
#print axioms remaining_count
#print axioms ordinary_closed
#print axioms finish

end WitegFortySixOrdinaryRows
