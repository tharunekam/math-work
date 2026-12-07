module
prelude
public import DoubleMatchingJoin
public section
namespace Erdos132.DoubleMatchingJoin
set_option maxHeartbeats 0
set_option maxRecDepth 30000
@[expose] def model5467h0 : Model := ⟨137004691,[⟨1826,6730,2⟩,⟨1826,7356,2⟩,⟨4956,6730,2⟩]⟩
theorem model5467h0_checked : check model5467h0=true := by decide +kernel

@[expose] def model5468h0 : Model := ⟨405440147,[⟨1826,6730,2⟩]⟩
theorem model5468h0_checked : check model5468h0=true := by decide +kernel

end Erdos132.DoubleMatchingJoin
#print axioms Erdos132.DoubleMatchingJoin.model5467h0_checked
#print axioms Erdos132.DoubleMatchingJoin.model5468h0_checked
