# Prescribed prehistories of a true singleton register

Let S be the entire 87,868-bit moving prefix of the singleton Rule 30 orbit at time 117,324. For every binary word v of length **8,005**, there are at least **2^8005 distinct finite initial seeds** with a black first cell and a white left tail such that

1. The temporal trace at moving column 87,868 during times 0 through 8,004 is exactly v.
2. At time 8,005 the entire 87,868-bit moving prefix equals S. Consequently this prefix agrees with the singleton for all later aligned times, with a lag of 109,319.

Across all words v, at least 4^8005 distinct seeds satisfy the terminal state requirement. The initial row is zero outside the displayed prefix.

The inverse synchronization argument from INVERSE-COUPLING.md works with *both* rightmost predecessor bits free. Use the first to select the prescribed trace value, and the second as the independent control. For an output row whose low R cells agree with the known temporal template, all four possible inverse boundary pairs are already included in the four-state loss calculation. After synchronization its low R′ cells agree with the previous stationary phase. The two left boundary equations are therefore satisfied. Reversing d steps constructs an initial row for any two length-d boundary words; distinct pairs of words give distinct seeds because the deterministic forward orbit recovers both observed boundary columns.

At width 87,868 the earlier single-seed computation records that the preceding temporal column is zero and the top 32-bit temporal word, with bit zero at time 117,324, is 217,903,875. The branch-01 stationary seed has top temporal word 204,731,340. Rotation by 26 gives the recorded singleton phase. The equality of the complete templates follows by recovering every earlier temporal column via A = rotateRight(C) XOR (B OR C) from these last two columns. Running the four-state inverse synchronization on the 32-phase template gives depth 8,005 at phase 26. The complete per-phase table is in singleton-87868-inverse.json.

The code in singleton-prehistory.cjs computes the phase table. With two optional binary strings of equal length at most 8,005, it reconstructs a concrete finite seed realizing the first at the top column and the second at its left neighbor, then prints the seed in hexadecimal. Without arguments it prints the checked certificate metadata. This result fixes a large finite portion of the actual singleton orbit *as endpoint*, while the input seed ranges. It places no corresponding statistical requirement on the stationary center trace of the singleton itself.
