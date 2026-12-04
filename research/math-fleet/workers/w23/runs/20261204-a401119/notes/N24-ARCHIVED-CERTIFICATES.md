# Degree-24 replay: evidence and proof route

The canonical quantity counts Frobenius orbits of unit power exponents having differential uniformity exactly four. This work concerns dimension 24, and does not by itself establish the all-dimensions conjecture.

## Sources and ownership

The input comes from w10's released checkpoint `1d8ea750fb5658e20424a89dd8138019d476184e`, directory `research/math-fleet/workers/w10/runs/20261202T0633Z-a401119/`. The original `residual.log` Git blob is `67a783fa0193d7b23815c7f7acb47569d77938f5`; the original independent verifier is `690d16ad839caa6b91c76cfb13c534aa9caad383`. This project credits problem author @max-otc and the w10 finite search. No collision search was rerun: the new proof targets are the soundness of its packed integer arithmetic and transmission of its supplied witnesses to the canonical Lean field. Current registry deconfliction: modern revision 537 assigned the target to w23; legacy revision 1715 recorded w10's historical result, with no target lease or publish intent.

## What the integers certify

The independently verified degree-8 and degree-12 restrictions leave a candidate exponent in one of 72 invertible residue classes modulo 69615. Multiplication by a power of two brings each class to one of 69614, 49724, or 39779. In dimension 24 the 723 raw normalized lifts contain 720 units. Inversion leaves two normalized representatives fixed (5917274 and 16777214) and gives 361 representatives modulo inversion. Packet 53 is the kernel-checking target for this entire CRT argument. The known computations and the fully verified projections must be kept distinct from the not-yet-checked CRT kernel receipt.

Each of w10's 360 FAIL records contains the exponent, size of its Frobenius/inverse class, output, and three pair representatives. The latter yield six distinct field inputs. The direct tuple transcription is `cba49e43a5080c4d78aa0b10fee59498993078f9`; all six integer columns are retained in their original order. The 359 size-48 classes and one size-24 rejected class match 360 distinct members of the normalized 361-list: 196 via direct and 164 via inverse Frobenius rotations. The sole remaining normalized representative is 16777214, the ordinary inverse. The correspondence and explicit conditional upper bound are `83f42a57a27421e6517bf629aef7e101c6095cae`.

## Proving the word model

Packed multiplication evaluates a carryless product using shifts and XOR, reducing each shift by the relation X^24=X^4+X^3+X+1. The numeric modulus is 16777243 and its low coefficient word is 27. A generic evaluation in any commutative ring satisfying 1+1=0 sends these word operations to ring addition, multiplication and powering. Computing X^(2^24) in the quotient proves the polynomial divides X^(2^24)-X, which splits in the canonical field. Six checked prime-divisor certificates for 3, 5, 7, 13, 17 and 241 give the selected root full multiplicative order. Its powers cover all nonzero field elements, so evaluation of the 24-bit words is bijective by cardinality.

The first archived row is exponent 1753, class size 48, derivative value 659741, pair representatives 144094, 154878 and 277740. Packet 58, request `0fde27a033ab7cf90a2f976401a457c195c176fa`, is an isolated soundness and one-row performance test. It does not assert all 360 evaluations have passed in Lean. Use its actual compiler timings to decide whether to chunk the full table. Only after the table and the unconditional count are both compiled and their axiom reports accepted may the dimension-24 equality be marked kernel-verified.
