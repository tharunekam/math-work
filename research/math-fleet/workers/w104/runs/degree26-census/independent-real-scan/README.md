# Independent degree-26 original-field census, 2026-12-05

Ordinary exact computation, not Lean-certified. This independently reproduces the already recorded a(26)=25 and gives a separate physical-certificate route for the pending canonical join. The current hosted eight-way physical search 47543972825 was still queued when this record was made. Do not file a duplicate or claim a new registered solution.

Use the polynomial basis X^26+X^6+X^2+X+1 (integer 67108935). An exhaustive primitive cycle of X enumerated each of 67,108,863 nonzero words once and returned to 1. The independent ground field uses polynomial 0x201b. Its 630 rotation orbits split into 601 six-input exclusions and 29 possible positives; the latter are
3,5,9,13,17,33,57,65,67,71,127,171,191,241,287,303,347,367,635,723,911,947,1243,1245,1453,1639,1691,2731,4095.

Write Q=8192, B=8191, C=8193, M=BC. Each ground orbit lifts to phi(C)/2=2730 ambient rotation orbits: there are phi(C)=5460 unit lifts of a fixed ground residue, and exactly two rotations of each ambient orbit have that residue. Thus 1,640,730 ambient orbits are excluded by ground descent and 79,170 remain.

For nonbase x put t=x^Q/x, s=(x+1)^Q/(x+1). The ordered distinct pairs of nonidentity norm-one elements are in bijection with nonbase inputs, x=(s+1)/(t+s). Swapping t,s interchanges x,x+1. Real outputs correspond exactly to H_d(t)=H_d(s), where H_d(t)=(1+t^d)/(1+t)^d lies in GF(Q). For each such pair the derivative is ((s+1)^d+(t+1)^d)/(s+t)^d. Count base input pairs and unordered torus pairs until a third distinct pair reaches the same output. The independent scan excluded 78,791 ambient orbits and retained 379. These were closed under inversion. The original-field residual search excluded 177 inverse representatives (354 orbits), using three distinct even inputs for each and their xor-1 partners.

For the 25 classical orbits, full direct scans of 2^25 input pairs for all 13 inverse representatives wrote every required row. The encompassing shell command timed out after the final row was written, not an asserted green process exit. All rows were checked for completeness and input mass. Twelve Gold/Kasami representatives had 16,777,216 four-input outputs and no two-input outputs. The inverse representative had one four-input output and 33,554,430 two-input outputs. Inverse invariance follows by exchanging input and output differences for a permutation; rotation invariance follows by output Frobenius.

Independent carryless-multiplication replay of the real and residual witnesses checked 473,808 original-field derivative inputs. The 601 ground witnesses were independently replayed on 3,606 inputs. Coverage audit verified the disjoint exhaustive partition:
1,719,900 = 1,640,730 + 78,791 + 354 + 25.
No unmatched residuals. This is a second exact computational confirmation, not a kernel proof.

Positive canonical rotations:
5,13,17,65,241,257,1025,4033,4097,20479,52429,65281,66559,848653,1396651,3208147,3951439,5162299,11187541,11356885,11719501,11750611,11842741,13421773,33554431.

Local full replay archive SHA256 98c2d06c25a37eaa86c92865e5f748b6672abb75ac48e610665ae1086e57a4bb.
Original real witness TSV SHA256 fbd3081eef9825246680ab00a83f4335c73c7aef65734f18801614a28cf04fd4.
Original residual TSV SHA256 2989a7323c508b0a63fb82749004e0e84979ef60611cc59b566900d1b44ed4fa.
Ground JSON SHA256 9ecdd9787aecd5c76b377ecf9317bc45ae62217f8a13c8755ef98bbb4ac0d518.
Positive spectra TSV SHA256 9896efa30380e258233614b34a2a418e4065646149d2c095ff57b1f5223a02b9.
The large raw TSV is currently in the local run artifact; its bytes are not asserted to be present in Git. Transfer only after comparing the physical model and canonical theorem bridge with the existing degree26 work. Preserve current W104/W23 and publisher ownership.
