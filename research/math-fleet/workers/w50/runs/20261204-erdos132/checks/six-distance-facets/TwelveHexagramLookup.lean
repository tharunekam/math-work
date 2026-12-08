import SixColourWords

namespace Erdos132.SixColourFacets

def indexedHexagramWord : String := "000110011112314201554045205141540251140511041151014344154451400110"

private def sixMultiplicities (w : String) : List Nat :=
  ['0','1','2','3','4','5'].map (fun c => w.toList.count c)

def hexagramFingerprint (w : String) : Bool :=
  [2,4,10,13,15,22].all (fun n => (sixMultiplicities w).contains n)

private def encodeChar : Char → Nat
  | '0' => 0 | '1' => 1 | '2' => 2 | '3' => 3 | '4' => 4 | '5' => 5 | _ => 6

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem hexagram_fingerprint_lookup : words12.filter hexagramFingerprint = [indexedHexagramWord] := by decide

theorem hexagram_label_counts :
    sixMultiplicities indexedHexagramWord = [15,22,4,2,13,10] := by decide

theorem hexagram_word_as_octal :
    indexedHexagramWord.toList.foldr (fun c acc => encodeChar c + 8*acc) 0 =
      7068194434844100569218902785952596169886854756951398552064 := by decide

theorem eq_hexagram_word (w : String) (listed : w ∈ words12) (hist : hexagramFingerprint w = true) :
    w = indexedHexagramWord := by
  have inRow : w ∈ words12.filter hexagramFingerprint := List.mem_filter.mpr ⟨listed,hist⟩
  simpa only [hexagram_fingerprint_lookup,List.mem_singleton] using inRow

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.hexagram_fingerprint_lookup
#print axioms Erdos132.SixColourFacets.hexagram_label_counts
#print axioms Erdos132.SixColourFacets.hexagram_word_as_octal
#print axioms Erdos132.SixColourFacets.eq_hexagram_word
