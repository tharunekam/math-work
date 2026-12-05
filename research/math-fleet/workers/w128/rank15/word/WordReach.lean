import WordExtract
import SweepCovers

namespace FourTermInterval.DensitySweep.Word

open Rank15

/-- Stop checking a cover when its accumulated capacity already reaches the need. -/
def enough (avail need : Nat) : List Chunk → Bool
  | [] => need == 0
  | c :: cs =>
    let value := rank (Rank15.Word.wordExtract avail c.start c.step c.width)
    if need ≤ value then true else enough avail (need-value) cs

/-- The branch remains viable only when each of the twelve cover bounds allows it. -/
def canReach (avail need : Nat) : Bool :=
  covers.all (enough avail need)

def capacities (avail : Nat) (cs : List Chunk) :=
  cs.map fun c => rank (Rank15.Word.wordExtract avail c.start c.step c.width)

theorem enough_of_le (avail need : Nat) (cs : List Chunk) (h : need ≤ (capacities avail cs).sum) :
    enough avail need cs = true := by
  induction cs generalizing need with
  | nil => simpa [capacities, enough] using h
  | cons c cs ih =>
    simp only [capacities, List.map_cons, List.sum_cons] at h
    simp only [enough]
    split
    · rfl
    · apply ih
      change need - _ ≤ (List.map _ cs).sum
      omega

end FourTermInterval.DensitySweep.Word
