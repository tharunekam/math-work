module
prelude
public import ExceptionalMarkCover
public section
namespace Erdos132.ExceptionalMarkCover
set_option maxHeartbeats 0
set_option maxRecDepth 10000
@[expose] def witness55 : Chart := ⟨55,36344967696,0,3,5,105411088,1,true⟩
theorem covers55 : Covers 55 witness55 := by decide +kernel

@[expose] def witness56 : Chart := ⟨7,36344967696,1,0,1,42427715,0,false⟩
theorem covers56 : Covers 56 witness56 := by decide +kernel

@[expose] def witness57 : Chart := ⟨6,36344967696,1,0,1,42427715,0,false⟩
theorem covers57 : Covers 57 witness57 := by decide +kernel

@[expose] def witness58 : Chart := ⟨6,36344967456,1,0,1,42427715,0,false⟩
theorem covers58 : Covers 58 witness58 := by decide +kernel

@[expose] def witness59 : Chart := ⟨62,36344967201,0,0,1,42427715,1,false⟩
theorem covers59 : Covers 59 witness59 := by decide +kernel

@[expose] def witness60 : Chart := ⟨6,36344967201,1,0,1,42427715,0,false⟩
theorem covers60 : Covers 60 witness60 := by decide +kernel

end Erdos132.ExceptionalMarkCover
#print axioms Erdos132.ExceptionalMarkCover.covers55
#print axioms Erdos132.ExceptionalMarkCover.covers56
#print axioms Erdos132.ExceptionalMarkCover.covers57
#print axioms Erdos132.ExceptionalMarkCover.covers58
#print axioms Erdos132.ExceptionalMarkCover.covers59
#print axioms Erdos132.ExceptionalMarkCover.covers60
