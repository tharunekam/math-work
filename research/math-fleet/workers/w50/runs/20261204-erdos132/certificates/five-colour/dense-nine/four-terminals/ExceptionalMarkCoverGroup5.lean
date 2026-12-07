module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness31 : Chart := ⟨55,27182789136,0,3,5,105411088,1,true⟩
theorem covers31 : Covers 31 witness31 := by decide +kernel

@[expose] def witness32 : Chart := ⟨55,27182789136,1,3,5,105411088,1,true⟩
theorem covers32 : Covers 32 witness32 := by decide +kernel

@[expose] def witness33 : Chart := ⟨54,27182789136,1,0,3,75982113,1,false⟩
theorem covers33 : Covers 33 witness33 := by decide +kernel

@[expose] def witness34 : Chart := ⟨54,27182788896,1,0,3,75982113,1,false⟩
theorem covers34 : Covers 34 witness34 := by decide +kernel

@[expose] def witness35 : Chart := ⟨38,36344967201,0,2,7,140854032,0,false⟩
theorem covers35 : Covers 35 witness35 := by decide +kernel

@[expose] def witness36 : Chart := ⟨54,27182788641,1,0,3,75982113,1,false⟩
theorem covers36 : Covers 36 witness36 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers31
#print axioms Erdos132.ExceptionalMarkCover.covers32
#print axioms Erdos132.ExceptionalMarkCover.covers33
#print axioms Erdos132.ExceptionalMarkCover.covers34
#print axioms Erdos132.ExceptionalMarkCover.covers35
#print axioms Erdos132.ExceptionalMarkCover.covers36
