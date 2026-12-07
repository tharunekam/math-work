module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness13 : Chart := ⟨38,18127147296,0,2,7,140854032,0,false⟩
theorem covers13 : Covers 13 witness13 := by decide +kernel

@[expose] def witness14 : Chart := ⟨38,18127147536,0,2,7,140854032,0,false⟩
theorem covers14 : Covers 14 witness14 := by decide +kernel

@[expose] def witness15 : Chart := ⟨39,18127147536,0,3,5,105411088,1,true⟩
theorem covers15 : Covers 15 witness15 := by decide +kernel

@[expose] def witness16 : Chart := ⟨55,36309455376,1,3,5,105411088,1,true⟩
theorem covers16 : Covers 16 witness16 := by decide +kernel

@[expose] def witness17 : Chart := ⟨54,36309455376,1,0,3,75982113,1,false⟩
theorem covers17 : Covers 17 witness17 := by decide +kernel

@[expose] def witness18 : Chart := ⟨54,36309455136,1,0,3,75982113,1,false⟩
theorem covers18 : Covers 18 witness18 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers13
#print axioms Erdos132.ExceptionalMarkCover.covers14
#print axioms Erdos132.ExceptionalMarkCover.covers15
#print axioms Erdos132.ExceptionalMarkCover.covers16
#print axioms Erdos132.ExceptionalMarkCover.covers17
#print axioms Erdos132.ExceptionalMarkCover.covers18
