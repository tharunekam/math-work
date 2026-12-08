# Certified logarithmic rotation for repeated-41 unanchored sectors

Research only, sess-20261208-2109-8ecf7288. Work under the hypotheses and forest identities of [unanchored sectors](../unanchored-sectors/README.md), [Aurifeuillean forests](../aurifeuillean-forests/README.md) and [forest split](../forest-valuation-split/README.md). This is not a solution of the registered H2 upper bound.

The earlier exact Euler interval for each unanchored sector is
    1 - 2^(-761) < h * 2^(B-r) * 41^V < 100006/100000
with h = 1 (no 5) or 5 (stripped 5). For h=1, V=0 was excluded uniformly in the previous Aurifeuillean theorem. The goal here is to avoid building million-exponent integer powers while excluding both adjacent dyadic shifts exactly.

For x>=1 set t=(x-1)/(x+1). The series
    ln(x) = 2 sum_{i>=0} t^(2i+1)/(2i+1)
follows by integrating the geometric series. At N=60 the first N terms give a lower bound and adding 2*t^(2N+1)/((2N+1)*(1-t^2)) gives an upper bound. Apply this to 2, 41/32, 5/4, and 100006/100000. Divide positive numerator intervals by the interval for ln(2), using opposite denominator endpoints. At scale S=10^30, the verifier proves the exact containing cells [L,L+1], [H,H+1], [W,W+1] for S log2(41/32), S log2(5/4), and S log2(100006/100000) respectively, with the stated integer values in stdout. All computations use rational numbers, no floating-point logs.

For either h and each nonnegative V, let r_V=(offset+V L) mod S, with offset 0 or H according to h. After dropping integral parts, S log2(h*41^V) is r_V plus an error in [0,V+1], modulo S. The lower logarithmic endpoint is greater than -2^(-759), hence greater than -1/S: indeed -ln(1-x) <= x/(1-x) and ln(2)>1/2 with x=2^-761. Thus if W+1 < r_V and r_V+V+1 < S-1, the entire true logarithmic interval is disjoint from both allowed pieces near zero and one. This excludes every integer binary shift.

Two residue traversals (addition and direct modular multiplication, using the same rational cell bounds) verify exclusion for h=1 at V=1..1047648 and h=5 at V=0..806815. At 1047649 and 806816 respectively, the entire enclosing interval lies strictly inside (0,W). These are the first hits of the relaxed Euler interval, not examples of actual prime forests. The inherited h=1 zero case must still be invoked.

Let k=omega(a/2). Each of the k distinct prime divisors gives one sector of each h type; at most four sectors total meet the known supplier-connected components. At least max(0,2k-4) sectors are unanchored, of which at least max(0,k-4) have h=1. Their disjoint valuations imply
    D >= max(674,5k,806816 max(0,2k-4) + 240833 max(0,k-4)).
The forest identity implies b>D log2(41), and the binary anchors imply a>=b+2. Use the same certified lower logarithm and round upward to 2 modulo 4. In particular k=3 implies D>=1613632 and a>=8645122. The earlier corresponding bounds were 100002 and 535770. See the exact replay for k=3..8.

This strengthens a conditional necessary lower bound and leaves the uniform upper bound OPEN. It does not prove that the hypotheses are realized. No Lean compiler or independent Lean kernel was run for this new packet; the two residue traversals share the rational series proof. Existing H1 and partial H2 checkers were inspected first and remained queued; this research does not take their publication or verification ownership.
