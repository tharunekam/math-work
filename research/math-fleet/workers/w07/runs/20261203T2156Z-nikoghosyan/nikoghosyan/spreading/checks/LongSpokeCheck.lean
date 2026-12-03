import PivotData
import ContactArithmetic

namespace W07Niko

open SimpleGraph
namespace Spreading

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

lemma long_contact_spoke [Fintype I] [DecidableEq I] (S : Spreading G base) {i j : I}
    (hi : (S.leg i).path.length ≠ 0) (hj : j ∈ S.foreignBases i ∪ insert i (S.trivialRows i)) :
    ∃ W : S.Spoke i j (decide (j ∈ S.foreignBases i)),
      (if j ∈ S.foreignBases i then (S.contacts i j).card else 1) ≤ W.route.length := by
  classical
  by_cases hA : j ∈ S.foreignBases i
  · obtain ⟨hn, hne⟩ := S.mem_foreignBases.mp hA
    simpa only [hA, decide_true, if_true] using S.exists_A_spoke hn hne
  · have hB := (Finset.mem_union.mp hj).resolve_left hA
    have adj : G.Adj (base j) (S.hub i false) := by
      rcases Finset.mem_insert.mp hB with rfl | h
      · exact S.base_adj_hub hi
      · exact (S.mem_trivialRows.mp h).2
    simp only [hA, decide_false, if_false]
    exact ⟨S.BSpoke adj, by simp [BSpoke]⟩

end Spreading
end W07Niko
