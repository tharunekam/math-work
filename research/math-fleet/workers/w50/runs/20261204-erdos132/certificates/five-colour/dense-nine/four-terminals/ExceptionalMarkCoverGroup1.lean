module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness7 : Chart := ⟨7,36344967696,0,0,1,42427715,0,false⟩
theorem covers7 : Covers 7 witness7 := by decide +kernel

@[expose] def witness8 : Chart := ⟨55,36344967696,1,3,5,105411088,1,true⟩
theorem covers8 : Covers 8 witness8 := by decide +kernel

@[expose] def witness9 : Chart := ⟨54,36344967696,1,0,3,75982113,1,false⟩
theorem covers9 : Covers 9 witness9 := by decide +kernel

@[expose] def witness10 : Chart := ⟨54,36344967456,1,0,3,75982113,1,false⟩
theorem covers10 : Covers 10 witness10 := by decide +kernel

@[expose] def witness11 : Chart := ⟨38,18127147041,0,2,7,140854032,0,false⟩
theorem covers11 : Covers 11 witness11 := by decide +kernel

@[expose] def witness12 : Chart := ⟨54,36344967201,1,0,3,75982113,1,false⟩
theorem covers12 : Covers 12 witness12 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers7
#print axioms Erdos132.ExceptionalMarkCover.covers8
#print axioms Erdos132.ExceptionalMarkCover.covers9
#print axioms Erdos132.ExceptionalMarkCover.covers10
#print axioms Erdos132.ExceptionalMarkCover.covers11
#print axioms Erdos132.ExceptionalMarkCover.covers12
