import FiveColourEmbedding
import TenFromEightEmbeddings
import SignedFiveSmall

namespace Erdos132.FiveColourEmbedding.TenFromEight
open Erdos132.PatternRestriction Erdos132.ReflectedPattern Erdos132.ReflectedBank.SignedFive
set_option maxRecDepth 25000
set_option maxHeartbeats 0

theorem signed_words : table.all (fun r => bank5.any (fun s => s.word == r.small)) = true := by
  decide +kernel

theorem no_model {r : Entry} (member : r ∈ table) :
    ¬ Realizable (hue (n:=10) (k:=5) r.large) := by
  have maps := List.all_eq_true.mp verified r member
  obtain ⟨s,hs,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp signed_words r member)
  have same : s.word = r.small := by simpa only [beq_iff_eq] using eq
  have bad : ¬ Realizable (hue (n:=5) (k:=5) s.word) := no_model5 hs
  rw [same] at bad
  exact excludes maps bad

end Erdos132.FiveColourEmbedding.TenFromEight
#print axioms Erdos132.FiveColourEmbedding.TenFromEight.no_model
