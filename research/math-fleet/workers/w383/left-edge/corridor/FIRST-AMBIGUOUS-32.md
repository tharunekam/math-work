# First ambiguous 32-period driver past the known 87867 period increase

Use phase 0 at laboratory time 117324 throughout. At offsets 87866 and 87867 the actual single-seed words are 0 and 217903875 in little-endian 32-bit phase order. Extend across each nonzero middle word B by solving the recurrence and checking C(t+1)=A(t) XOR (B(t) OR C(t)) at all 32 phases. Settlement is guaranteed from the time immediately following the first black phase of B after the two previous columns are known. This is the same computation as geometric-run.mjs, with the five fixed updates unrolled.

The first zero middle word encountered after 87867 is at offset 1420878968. Its left neighbor is 799911479 and has even parity. The guaranteed common settlement age there is 2848126829. The recurrence with the zero driver then admits exactly two 32-bit phase words at offset 1420878969, namely 892783578 and 3402183717. They are complements. At least one fits the actual singleton's transient; no choice is made without further evidence.

This explains a concrete limitation of continuing only the final periodic columns. The existence of two periodic continuations does not show that both occur for the single fixed seed. Wolfram already reported the lower bound 2107985255 for the first 64-period diagonal. This record documents the first unresolved phase in our propagation and checks the exact two alternatives.

Reference: https://www.wolframscience.com/nks/notes-2-1--rule-30/
