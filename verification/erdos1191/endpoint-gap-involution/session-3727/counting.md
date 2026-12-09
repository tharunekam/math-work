# Counting nonfixed pairs of nearby represented gaps

Let b be a consistent endpoint code in the sense of the registered Erdős 1191(i) reduction. Let S be a finite set of positive labels d ≤ H with b(d) ≤ B. Fix K ≥ 0 and suppose all b(d) for d in S exceed max{b(0),…,b(K)}. Write M(B) for the number of actual endpoint marks through B. Count ordered pairs d < e in S with e−d ≤ K for which the fixed-offset involution at h = e−d sends d to a different gap. Denote their count by N.

The finite bound is

    |S| ≤ floor(H/(K+1)) + 1 + 2 K M(B) + N.

Partition labels into consecutive bins of width K+1. Every label except the last occupied label of each bin starts a pair counted by the distance condition. In a fixed configuration, the offset, the orientation and the middle mark determine the starting label. The middle mark is one of the two lower endpoints and hence is at most B. This bounds all fixed pairs by 2 K M(B).

Every pair of distinct marks through B has a different positive difference through B. Thus binom(M(B),2) ≤ B, in particular M(B) ≤ 1 + floor(sqrt(2B)). If |S| exceeds the sum of the bin bound and 2 K (1 + floor(sqrt(2B))), there is a nonfixed two-element orbit. The Lean existence theorem produces original labels d,e in S, the other gap u, the cutoff condition on u, and the reverse identity that exchanges u back to d.

One consequence concerns a fixed exponent interval with upper endpoint β < 2. If a positive lower fraction of d ≤ H belongs to the interval and b(d) grows faster than d there, then some fixed finite K gives a number of nonfixed pairs at least a positive constant times H at every sufficiently large cutoff. Indeed, discard the finitely many d below the cutoff for K, take B at most H^β, and choose K large enough that the bin error consumes less than half the density. The mark error is O(K H^(β/2)), which is sublinear. Among the finitely many offsets there is therefore one with positive upper density along a sequence of cutoffs. This asymptotic deduction uses the finite bound; the Lean module formalizes the finite inequalities and the orbit witness.
