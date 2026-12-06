# One residue class per initial black run

Suppose the periodic driving word starts with d+1 black times followed by white. The only western starting seeds that can avoid a witness in that block have the form 2^(d+1)q+B(d), q≥0. The least possible seed satisfies B(0)=1, B(1)=0, and B(d+2)=4B(d)+2. Equivalently, 3B(d)+2 equals 5·2^d for even d, and 2^d for odd d. The first few residue classes are 1 mod 2, 0 mod 4, 6 mod 8, and 2 mod 16.

The R2 conjunction is equivalent to finding a witness strictly *after* that first black block for every positive period, every nonzero encoded word with this leading run and every seed in its displayed class. To go from an arbitrary hypothetical exception to the normalized family, advance to a black phase, keep its entire finite western state, and re-encode the rotated periodic word. The valuation law determines a finite next white tick. Thus even a permanently black driving word cannot give an exception. The initial phase need not have been white at the preceding cyclic tick.

The finite replay checked the residue identities through depth 256, all 2,752,512 stated depth/seed equivalences for seeds below 131,072, and 4,052 normalized physical starts. Each concrete normalized trajectory in that sample first hit strictly after its prescribed leading black run. The universal existence of a later witness remains the open obligation.
