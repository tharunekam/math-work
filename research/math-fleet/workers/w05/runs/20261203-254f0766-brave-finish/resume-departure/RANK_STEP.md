# A failed single binary step propagates a whole low-rank ray

Paper proof. Write R(x) for the unique shortest multiset and f(x) for its cardinality. Let Q be a positive integer, q=f(x)≥1, and suppose each of Q, 2Q, …, 2^q Q is a coin. Suppose x≥2^q Q, Q does not belong to R(x), and f(x+Q)≤q. Then

    f(x+Q+tQ)≤q for every integer t≥0.

Put N=x+Q. At a first failure t>0 the rank is q+1 by appending Q to an optimum at index t−1. For every i≤q with 2^i≤t, appending 2^i Q to the earlier optimum uniquely forces that coin into R(N+tQ). If t≥2^q all q+1 grid coins are forced. They sum to (2^{q+1}−1)Q<N+tQ by the bound on x. This is impossible.

If 1≤t<2^q, put j=bit_length(t) and z=2^j−1−t. Then 0≤z<2^{j−1}. Delete the j forced coins to get an optimum of rank q+1−j at N−zQ. If z≥1, adding the Q-scaled binary digits of z−1 yields a representation of N−Q=x. There are at most j−2 such digits because z−1<2^{j−1}−1. Hence f(x)≤q−1, a contradiction. If z=0, then R(x) together with 2^j Q is a representation of N+tQ of length q+1. It excludes Q although Q is forced into the unique optimum. This finishes the proof.

Consequently, whenever there is no full Q-progression of rank ≤q, the hypotheses on x and the coin list give

    Q outside R(x)  implies   R(x+Q)=R(x) together with Q.

In the stabilized-gcd-one branch all sufficiently large portions of each fixed Q-progression meet rank H, so this applies at every q<H if the necessary powers are present. It applies for Q=1 to all sufficiently large x of rank strictly below H whose optimum omits 1. An arbitrary optimal multiset is permitted. There is also a weaker adequate lower bound x+Q>(2^q−1)Q in place of x≥2^q Q.

## Initial disjoint binary subsets

Let a≥B be an actual coin, and let E be a set of q≥1 distinct powers of two strictly less than B. Write Q=min E and x=a+sum(E outside Q). Then 2^q Q≤B≤x by counting the q powers starting at Q. If R(x) is a together with E outside Q, it excludes Q. If the claim that R(a+sum E) is a together with E fails, its rank must be at most q. The general theorem supplies a full Q-progression of ranks ≤q.

By induction on q, if every fixed progression meets arbitrarily large ranks at least H, then for every 0≤q<H and every such E, R(a+sum E) is exactly a together with E. This includes the previously studied stabilized-gcd-one branch at height H and, more generally, applies with the minimum typical class height H₀. The independent transport argument of the bounded-basis worker also gives this mask consequence. It does not require any assumption of binary behavior for an arbitrary large total x in the more general single-step result above.

Thus for two actual large coins X,Y, the number d=Y−X cannot be the signed sum of distinct binary powers <B with fewer than H positive and fewer than H negative terms, since X+sum(positive terms) and Y+sum(negative terms) would be distinct prescribed optima of the same sum. If X or Y equals B, all these small terms are still strictly below the large denominations, ensuring the two multisets differ.

## Every first failure is an ordinary binary carry in the predecessor optimum

In the general single-step theorem remove the assumption that Q is absent from U=R(x), while keeping m=f(x)≥1, x≥2^m Q, the full coin chain Q,…,2^m Q, N=x+Q and f(N)≤m. If f(N+tQ)>m has a first solution, then t=2^j−1 with 1≤j≤m. Moreover U contains all powers Q,…,2^{j−1}Q and

    R(N) = U minus one of each Q,…,2^{j−1}Q plus one 2^jQ.

Indeed the preceding first-failure proof through the contradiction for z>0 is identical, leaving z=0 and t=2^j−1. The rank at the failing point is m+1. The candidate U with an extra 2^jQ also has length m+1 and exactly that sum. Therefore it equals the unique optimum there, and the forced lower j powers belong to U (the appended coin is different). Deleting them gives an optimal representation of N, proving the displayed equality by uniqueness. All operations are multiset operations.

Consequently any coin in R(N) absent from U and outside the list of higher grid powers 2Q,…,2^mQ prevents a failure at every t. For example, if a new denomination O appears in R(N) while N−Q<O and O>B≥2^mQ, the whole grid beginning at N has rank at most f(N−Q). This version applies whether or not the predecessor optimum contains Q. If N strictly shortens the old optimum using only earlier denominations, then f(N)≤f(N−Q) follows by appending Q to the previous old optimum, provided that previous optimum only uses old denominations.
