import CircleSpokeOrders
import CircleSpokeBank

namespace Erdos132.CircleSpokeOrders

open Erdos132.CircleSpokeTable

theorem certified_and_primitive (t : ℕ) (small : 4≤t) (large : t≤51) :
    ∃ s : Row, s.order=t ∧ certified s=true ∧ s.prime.Prime ∧ 3<s.prime ∧
      0<s.order ∧ IsPrimitiveRoot (s.generator : ZMod s.prime) s.order := by
  interval_cases t
  · exact ⟨⟨4,5,2,3⟩,rfl,order4,row_properties (by decide +kernel)⟩
  · exact ⟨⟨5,11,4,2⟩,rfl,order5,row_properties (by decide +kernel)⟩
  · exact ⟨⟨6,7,3,4⟩,rfl,order6,row_properties (by decide +kernel)⟩
  · exact ⟨⟨7,43,21,2⟩,rfl,order7,row_properties (by decide +kernel)⟩
  · exact ⟨⟨8,17,9,4⟩,rfl,order8,row_properties (by decide +kernel)⟩
  · exact ⟨⟨9,19,4,4⟩,rfl,order9,row_properties (by decide +kernel)⟩
  · exact ⟨⟨10,31,27,5⟩,rfl,order10,row_properties (by decide +kernel)⟩
  · exact ⟨⟨11,67,64,4⟩,rfl,order11,row_properties (by decide +kernel)⟩
  · exact ⟨⟨12,13,2,6⟩,rfl,order12,row_properties (by decide +kernel)⟩
  · exact ⟨⟨13,53,16,6⟩,rfl,order13,row_properties (by decide +kernel)⟩
  · exact ⟨⟨14,43,8,7⟩,rfl,order14,row_properties (by decide +kernel)⟩
  · exact ⟨⟨15,31,9,6⟩,rfl,order15,row_properties (by decide +kernel)⟩
  · exact ⟨⟨16,97,8,8⟩,rfl,order16,row_properties (by decide +kernel)⟩
  · exact ⟨⟨17,103,64,8⟩,rfl,order17,row_properties (by decide +kernel)⟩
  · exact ⟨⟨18,37,4,9⟩,rfl,order18,row_properties (by decide +kernel)⟩
  · exact ⟨⟨19,191,69,8⟩,rfl,order19,row_properties (by decide +kernel)⟩
  · exact ⟨⟨20,41,36,10⟩,rfl,order20,row_properties (by decide +kernel)⟩
  · exact ⟨⟨21,43,9,10⟩,rfl,order21,row_properties (by decide +kernel)⟩
  · exact ⟨⟨22,67,8,11⟩,rfl,order22,row_properties (by decide +kernel)⟩
  · exact ⟨⟨23,47,4,10⟩,rfl,order23,row_properties (by decide +kernel)⟩
  · exact ⟨⟨24,73,52,12⟩,rfl,order24,row_properties (by decide +kernel)⟩
  · exact ⟨⟨25,101,16,12⟩,rfl,order25,row_properties (by decide +kernel)⟩
  · exact ⟨⟨26,53,4,13⟩,rfl,order26,row_properties (by decide +kernel)⟩
  · exact ⟨⟨27,109,81,12⟩,rfl,order27,row_properties (by decide +kernel)⟩
  · exact ⟨⟨28,113,81,14⟩,rfl,order28,row_properties (by decide +kernel)⟩
  · exact ⟨⟨29,59,4,14⟩,rfl,order29,row_properties (by decide +kernel)⟩
  · exact ⟨⟨30,61,4,15⟩,rfl,order30,row_properties (by decide +kernel)⟩
  · exact ⟨⟨31,311,91,14⟩,rfl,order31,row_properties (by decide +kernel)⟩
  · exact ⟨⟨32,97,28,16⟩,rfl,order32,row_properties (by decide +kernel)⟩
  · exact ⟨⟨33,67,4,16⟩,rfl,order33,row_properties (by decide +kernel)⟩
  · exact ⟨⟨34,103,27,17⟩,rfl,order34,row_properties (by decide +kernel)⟩
  · exact ⟨⟨35,71,4,16⟩,rfl,order35,row_properties (by decide +kernel)⟩
  · exact ⟨⟨36,73,25,18⟩,rfl,order36,row_properties (by decide +kernel)⟩
  · exact ⟨⟨37,149,16,18⟩,rfl,order37,row_properties (by decide +kernel)⟩
  · exact ⟨⟨38,191,38,19⟩,rfl,order38,row_properties (by decide +kernel)⟩
  · exact ⟨⟨39,157,81,18⟩,rfl,order39,row_properties (by decide +kernel)⟩
  · exact ⟨⟨40,241,41,20⟩,rfl,order40,row_properties (by decide +kernel)⟩
  · exact ⟨⟨41,83,4,20⟩,rfl,order41,row_properties (by decide +kernel)⟩
  · exact ⟨⟨42,127,27,21⟩,rfl,order42,row_properties (by decide +kernel)⟩
  · exact ⟨⟨43,173,16,20⟩,rfl,order43,row_properties (by decide +kernel)⟩
  · exact ⟨⟨44,89,9,22⟩,rfl,order44,row_properties (by decide +kernel)⟩
  · exact ⟨⟨45,181,16,21⟩,rfl,order45,row_properties (by decide +kernel)⟩
  · exact ⟨⟨46,139,8,22⟩,rfl,order46,row_properties (by decide +kernel)⟩
  · exact ⟨⟨47,283,64,22⟩,rfl,order47,row_properties (by decide +kernel)⟩
  · exact ⟨⟨48,97,25,23⟩,rfl,order48,row_properties (by decide +kernel)⟩
  · exact ⟨⟨49,197,16,23⟩,rfl,order49,row_properties (by decide +kernel)⟩
  · exact ⟨⟨50,151,27,24⟩,rfl,order50,row_properties (by decide +kernel)⟩
  · exact ⟨⟨51,103,4,24⟩,rfl,order51,row_properties (by decide +kernel)⟩

#print axioms Erdos132.CircleSpokeOrders.certified_and_primitive

end Erdos132.CircleSpokeOrders
