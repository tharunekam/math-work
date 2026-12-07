module
prelude
public import DoubleMatchingJoin
public section
namespace Erdos132.DoubleMatchingJoin
set_option maxHeartbeats 0
set_option maxRecDepth 30000
@[expose] def model5377h2 : Model := ⟨354552848,[⟨2071,9611,2⟩,⟨2106,9546,2⟩,⟨8236,10696,1⟩]⟩
theorem model5377h2_checked : check model5377h2=true := by decide +kernel

@[expose] def model5378h3 : Model := ⟨366544400,[⟨1976,13153,2⟩,⟨1976,13265,2⟩]⟩
theorem model5378h3_checked : check model5378h3=true := by decide +kernel

@[expose] def model5391h3 : Model := ⟨379727440,[]⟩
theorem model5391h3_checked : check model5391h3=true := by decide +kernel

@[expose] def model5392h3 : Model := ⟨681995856,[]⟩
theorem model5392h3_checked : check model5392h3=true := by decide +kernel

end Erdos132.DoubleMatchingJoin
#print axioms Erdos132.DoubleMatchingJoin.model5377h2_checked
#print axioms Erdos132.DoubleMatchingJoin.model5378h3_checked
#print axioms Erdos132.DoubleMatchingJoin.model5391h3_checked
#print axioms Erdos132.DoubleMatchingJoin.model5392h3_checked
