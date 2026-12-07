module
prelude
public import DoubleMatchingJoin
public section
namespace Erdos132.DoubleMatchingJoin
set_option maxHeartbeats 0
set_option maxRecDepth 30000
@[expose] def model5407h2 : Model := ⟨722736196,[⟨511,9016,1⟩,⟨2507,8008,1⟩,⟨3701,13433,0⟩,⟨5705,13941,0⟩,⟨9877,12783,2⟩,⟨11885,13791,2⟩]⟩
theorem model5407h2_checked : check model5407h2=true := by decide +kernel

@[expose] def model5420h3 : Model := ⟨426246804,[]⟩
theorem model5420h3_checked : check model5420h3=true := by decide +kernel

@[expose] def model5425h0 : Model := ⟨694687043,[]⟩
theorem model5425h0_checked : check model5425h0=true := by decide +kernel

@[expose] def model5432h0 : Model := ⟨647326019,[⟨1200,4852,1⟩,⟨1200,9509,0⟩,⟨1909,3600,0⟩,⟨1909,12900,0⟩,⟨2700,4852,1⟩,⟨2700,9509,0⟩,⟨2700,10771,2⟩,⟨3600,7452,1⟩,⟨4852,7452,1⟩,⟨7452,12900,1⟩,⟨8171,12900,2⟩]⟩
theorem model5432h0_checked : check model5432h0=true := by decide +kernel

end Erdos132.DoubleMatchingJoin
#print axioms Erdos132.DoubleMatchingJoin.model5407h2_checked
#print axioms Erdos132.DoubleMatchingJoin.model5420h3_checked
#print axioms Erdos132.DoubleMatchingJoin.model5425h0_checked
#print axioms Erdos132.DoubleMatchingJoin.model5432h0_checked
