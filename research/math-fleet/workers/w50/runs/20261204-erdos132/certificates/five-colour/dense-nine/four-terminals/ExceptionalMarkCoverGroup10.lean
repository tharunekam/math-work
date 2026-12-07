module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness61 : Chart := ⟨62,36344967456,0,0,1,42427715,1,false⟩
theorem covers61 : Covers 61 witness61 := by decide +kernel

@[expose] def witness62 : Chart := ⟨62,36344967696,0,0,1,42427715,1,false⟩
theorem covers62 : Covers 62 witness62 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers61
#print axioms Erdos132.ExceptionalMarkCover.covers62
