import ParentPart00
import ParentPart01
import ParentPart02
import ParentPart03
import ParentPart04
import ParentPart05
import ParentPart06
import ParentPart07
import ParentPart08
import HistoricalCover

namespace Green17Bridge.Historical.ParentCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedPrefixes : List (List (Literal Nat)) := Part00.guards ++ (Part01.guards ++ (Part02.guards ++ (Part03.guards ++ (Part04.guards ++ (Part05.guards ++ (Part06.guards ++ (Part07.guards ++ (Part08.guards))))))))
theorem certified_count : certifiedPrefixes.length = 34 := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedPrefixes) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedPrefixes, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact Part00.excludes cube h
  · exact Part01.excludes cube h
  · exact Part02.excludes cube h
  · exact Part03.excludes cube h
  · exact Part04.excludes cube h
  · exact Part05.excludes cube h
  · exact Part06.excludes cube h
  · exact Part07.excludes cube h
  · exact Part08.excludes cube h

theorem excludes_of_prefix (cube prefix : List (Literal Nat))
    (hp : prefix ∈ certifiedPrefixes) (sub : ∀ l ∈ prefix, l ∈ cube) :
    ExcludesCube counterexampleCNF cube := by
  intro f hs hm
  exact certified_excludes prefix hp f hs (fun l hl => hm l (sub l hl))

end Green17Bridge.Historical.ParentCover
#print axioms Green17Bridge.Historical.ParentCover.certified_count
#print axioms Green17Bridge.Historical.ParentCover.certified_excludes
#print axioms Green17Bridge.Historical.ParentCover.excludes_of_prefix
