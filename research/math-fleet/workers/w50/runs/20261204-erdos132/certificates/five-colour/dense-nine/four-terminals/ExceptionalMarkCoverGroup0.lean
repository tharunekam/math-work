module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness1 : Chart := ⟨62,36344967696,1,0,1,42427715,1,false⟩
theorem covers1 : Covers 1 witness1 := by decide +kernel

@[expose] def witness2 : Chart := ⟨62,36344967456,1,0,1,42427715,1,false⟩
theorem covers2 : Covers 2 witness2 := by decide +kernel

@[expose] def witness3 : Chart := ⟨6,36344967201,0,0,1,42427715,0,false⟩
theorem covers3 : Covers 3 witness3 := by decide +kernel

@[expose] def witness4 : Chart := ⟨62,36344967201,1,0,1,42427715,1,false⟩
theorem covers4 : Covers 4 witness4 := by decide +kernel

@[expose] def witness5 : Chart := ⟨6,36344967456,0,0,1,42427715,0,false⟩
theorem covers5 : Covers 5 witness5 := by decide +kernel

@[expose] def witness6 : Chart := ⟨6,36344967696,0,0,1,42427715,0,false⟩
theorem covers6 : Covers 6 witness6 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers1
#print axioms Erdos132.ExceptionalMarkCover.covers2
#print axioms Erdos132.ExceptionalMarkCover.covers3
#print axioms Erdos132.ExceptionalMarkCover.covers4
#print axioms Erdos132.ExceptionalMarkCover.covers5
#print axioms Erdos132.ExceptionalMarkCover.covers6
