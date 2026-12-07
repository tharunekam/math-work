import CircleSpokeRows00
import CircleSpokeRows01
import CircleSpokeRows02
import CircleSpokeRows03
import CircleSpokeRows04
import CircleSpokeRows05
import CircleSpokeRows06
import CircleSpokeRows07
import CircleSpokeRows08
import CircleSpokeRows09
import CircleSpokeRows10
import CircleSpokeRows11
import CircleSpokeRows12

namespace Erdos132.CircleSpokeTable

/-- The order cutoff covers the complete list of checked finite fields. -/
theorem row_for_each_order (t : ℕ) (small : 4≤t) (large : t≤51) :
    ∃ s : Row, s.order=t ∧ certified s=true := by
  interval_cases t
  · exact ⟨⟨4,5,2,3⟩,rfl,order4⟩
  · exact ⟨⟨5,11,4,2⟩,rfl,order5⟩
  · exact ⟨⟨6,7,3,4⟩,rfl,order6⟩
  · exact ⟨⟨7,43,21,2⟩,rfl,order7⟩
  · exact ⟨⟨8,17,9,4⟩,rfl,order8⟩
  · exact ⟨⟨9,19,4,4⟩,rfl,order9⟩
  · exact ⟨⟨10,31,27,5⟩,rfl,order10⟩
  · exact ⟨⟨11,67,64,4⟩,rfl,order11⟩
  · exact ⟨⟨12,13,2,6⟩,rfl,order12⟩
  · exact ⟨⟨13,53,16,6⟩,rfl,order13⟩
  · exact ⟨⟨14,43,8,7⟩,rfl,order14⟩
  · exact ⟨⟨15,31,9,6⟩,rfl,order15⟩
  · exact ⟨⟨16,97,8,8⟩,rfl,order16⟩
  · exact ⟨⟨17,103,64,8⟩,rfl,order17⟩
  · exact ⟨⟨18,37,4,9⟩,rfl,order18⟩
  · exact ⟨⟨19,191,69,8⟩,rfl,order19⟩
  · exact ⟨⟨20,41,36,10⟩,rfl,order20⟩
  · exact ⟨⟨21,43,9,10⟩,rfl,order21⟩
  · exact ⟨⟨22,67,8,11⟩,rfl,order22⟩
  · exact ⟨⟨23,47,4,10⟩,rfl,order23⟩
  · exact ⟨⟨24,73,52,12⟩,rfl,order24⟩
  · exact ⟨⟨25,101,16,12⟩,rfl,order25⟩
  · exact ⟨⟨26,53,4,13⟩,rfl,order26⟩
  · exact ⟨⟨27,109,81,12⟩,rfl,order27⟩
  · exact ⟨⟨28,113,81,14⟩,rfl,order28⟩
  · exact ⟨⟨29,59,4,14⟩,rfl,order29⟩
  · exact ⟨⟨30,61,4,15⟩,rfl,order30⟩
  · exact ⟨⟨31,311,91,14⟩,rfl,order31⟩
  · exact ⟨⟨32,97,28,16⟩,rfl,order32⟩
  · exact ⟨⟨33,67,4,16⟩,rfl,order33⟩
  · exact ⟨⟨34,103,27,17⟩,rfl,order34⟩
  · exact ⟨⟨35,71,4,16⟩,rfl,order35⟩
  · exact ⟨⟨36,73,25,18⟩,rfl,order36⟩
  · exact ⟨⟨37,149,16,18⟩,rfl,order37⟩
  · exact ⟨⟨38,191,38,19⟩,rfl,order38⟩
  · exact ⟨⟨39,157,81,18⟩,rfl,order39⟩
  · exact ⟨⟨40,241,41,20⟩,rfl,order40⟩
  · exact ⟨⟨41,83,4,20⟩,rfl,order41⟩
  · exact ⟨⟨42,127,27,21⟩,rfl,order42⟩
  · exact ⟨⟨43,173,16,20⟩,rfl,order43⟩
  · exact ⟨⟨44,89,9,22⟩,rfl,order44⟩
  · exact ⟨⟨45,181,16,21⟩,rfl,order45⟩
  · exact ⟨⟨46,139,8,22⟩,rfl,order46⟩
  · exact ⟨⟨47,283,64,22⟩,rfl,order47⟩
  · exact ⟨⟨48,97,25,23⟩,rfl,order48⟩
  · exact ⟨⟨49,197,16,23⟩,rfl,order49⟩
  · exact ⟨⟨50,151,27,24⟩,rfl,order50⟩
  · exact ⟨⟨51,103,4,24⟩,rfl,order51⟩

#print axioms row_for_each_order

end Erdos132.CircleSpokeTable
