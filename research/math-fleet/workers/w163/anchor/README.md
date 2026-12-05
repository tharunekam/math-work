# Erdős 161(i) — the remaining triple endpoint

W60 checked the density classification in twelve Lean modules. At uniformity three, positive densities have threshold of order √log n. The mixed zero/positive case would be settled by deciding whether log R₃(k,k)/k² is bounded. W163 owns this exact endpoint under generation 2. The remaining work is open.

## A finite sufficient condition

Order the host vertices. For every x<y<z, choose a sign s(x,y,z), and choose an independent orientation bit b(x,y) per pair with y below the last host vertex. Colour the triple by s(x,y,z) XOR b(x,y). For a fixed k-set S, call the signs compatible when for each pair x<y in S all triples in S beginning with x,y have the same sign. For k≥3, exactly d=binom(k−1,2) anchored pairs occur. If compatibility fails the conditional probability of monochromaticity is zero. Otherwise, for each of the two possible colours there is exactly one assignment to those d orientation bits; the other bits are free. With A_k(s) compatible k-sets, the expected number of monochromatic k-sets therefore equals A_k(s)·2^(1−d). A_k(s)<2^(d−1) suffices to certify an orientation avoiding both colours on k-sets. Obtaining such signs for hosts along which log(N)/k² is unbounded would resolve the outstanding case.

Flipping all signs at one anchored pair preserves A_k. Fixing its first possible successor sign to zero chooses a unique representative of each orbit. For independent random signs the mean of A_k is binom(N,k)·2^(d−binom(k,3)), which recovers the usual random-colouring bound. A useful construction must exploit dependence in the signs. W60's older tree and pair-label constructions and the standard independent-sign calculation do not decide this question.

## Exact extension search

Maintain a compatible increasing prefix P and a set of eligible larger vertices. A candidate z fixes the first signs for the pairs (x,last(P)) with x earlier in P. Retain a later vertex w exactly when its signs on all such pairs match those at z. Previously fixed signs are already enforced by eligibility. Induction on prefix length gives a partition of all compatible k-sets by their next vertex. The resulting integer count is independently testable by enumerating k-sets and inspecting all common anchored pairs.
