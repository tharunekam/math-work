# General bounded-class switching barrier (stronger than the multiplicity-two lower bound)

This is an independent simplification and substantial extension of RESEARCH.md. The proof requires no affine geometry, just a partition of all unordered triples into classes. It covers classes of growing size, even arbitrarily close to linear size from below.

## Theorem

For every n let the triples of an n-set be partitioned in any way into classes of maximum size B=B_n, where B=o(n). Assign an independent fair bit to each class. For every fixed 0<epsilon<1 put

    R=n/B,  k=floor((1-epsilon)*sqrt(6 log_2 R)).

With probability tending to one, simultaneously for every pair switch chosen after the random class bits and each color, there is a monochromatic k-set. More precisely for any fixed triple-offset function and prescribed color the failure probability is at most

    exp(-c n^3/(B k^6))

for an absolute c>0 and sufficiently large n (depending on epsilon and the sequence R). Hence the same simultaneous conclusion holds for ANY predetermined family of offsets with log cardinality o(n^3/(B k^6)). This excludes adaptive corrections with that amount of entropy. In particular if B<=n^beta for fixed beta<1, the monochromatic threshold after any pair switch is at least (1-epsilon)*sqrt(6(1-beta) log_2 n).

## Proof

Call a k-set good if all C=binom(k,3) of its triples have distinct class labels. There are at most (B-1)*binom(n,3)/2 unordered pairs of distinct triples with equal class label. Their unions have size at least four, so the probability a uniform k-set is bad is at most O(B n^3 (k/n)^4)=O(k^4/R)=o(1). Let M=(1-o(1))*binom(n,k) count good sets.

For a fixed good S, let U(S) be the union of all vertices of all triples whose class occurs on S. There are at most BC such triples, hence |U|<=3BC. For good T sharing a label with S, let v=|T intersect U|. Then v>=3 and the number h of shared labels is at most binom(v,3): each shared label has a unique representing triple in T, which lies entirely in U. For any integer v>=3, the probability over uniform k-sets T that they share at least one label and have |T intersect U|>=v is at most

    BC*(k/n)^3*(|U| k/n)^(v-3).

Indeed first choose one representing triple from the at most BC possibilities, then choose v-3 further distinct vertices of U outside that triple; a specified set of v vertices is contained with probability <=(k/n)^v. Conditioning T to be good multiplies by at most 1+o(1). This witness-triple factor is essential: bounding v vertices in U without the witness would cost B^3 instead of B at v=3.

For a fixed arbitrary offset and target color define I_S as before, with p=2^(-C), mu=M p, dependency graph adjacency iff class sets meet, Delta=(1/2) sum_{S~T} E[I_S I_T] over ordered nonidentical pairs, d=max_S sum_{T~S}p. Joint probability is at most p^2*2^h regardless of conflicting prescribed bits. Thus

    d/mu <= (1+o(1))*BC*(k/n)^3,
    2Delta/mu^2 <= (1+o(1))*BC*(k/n)^3
       * sum_{v=3}^k (|U| k/n)^(v-3)*2^binom(v,3),

where the sum bound is uniform in S using |U|<=3BC. Exact polynomial division gives

    binom(v,3)=1+(v-3)(v^2+2)/6 <= 1+(v-3)(k^2+2)/6.

So the sum is at most 2*sum_{i>=0} q^i, with

    q=(3BC k/n)*2^((k^2+2)/6)
      = O(k^4 R^(-eta)),   eta=1-(1-epsilon)^2>0.

Since R tends to infinity and k=O(sqrt(log R)), q tends to zero; in particular eventually q<=1/2. Hence both normalized dependency terms are O(B k^6/n^3), with absolute constants. Also mu >= (1-o(1))*(n/k)^k*2^(-k^3/6) grows faster than any fixed power of n, because k tends to infinity and k^2/6 <= (1-eta)log_2 R <= (1-eta)log_2 n. Apply the general dependency-graph Suen inequality (Janson, Luczak, Rucinski, Random Graphs, Theorem 2.22(ii), https://lib.ysu.am/open_books/417802.pdf):

    P(sum I_S=0) <= exp(-min(mu^2/(8Delta),mu/2,mu/(6d)))
                 <= exp(-c n^3/(B k^6)).

All bounds are uniform in the prescribed offset. The ratio of the exponent to n^2 is c R/k^6, which tends to infinity. Union over all 2^binom(n,2) switches and two colors. More generally union over any fixed family of the claimed size. Adaptivity is legitimate because we proved a single simultaneous event.

## Consequences for the binary direction-plane problem

If every direction of X has unordered multiplicity at most m, then every plane class has at most 2m triangles: fix any one nonzero direction in the plane; every triangle of that plane has exactly one edge of that direction, and each such edge can be completed into a triangle of the plane with at most two choices of third vertex. Hence the theorem applies whenever m=o(n), with B<=2m. For m bounded it gives exactly the usual random lower scale sqrt(6 log_2 n); for m<=n^(1-alpha), fixed alpha>0, it gives the lower constant sqrt(6 alpha) on sqrt(log_2 n), asymptotically (or choose any smaller constant). In the multiplicity-two case the original note's matching upper bound still applies. This extends the barrier well beyond the sharp-defect examples, to all sublinear direction multiplicities. A random independent template with adaptive pair switches cannot suppress monochromatic sets below this scale by manipulating overlap correlations. Heavy near-linear direction multiplicities or correlated signs remain available. This is not an unconditional bound on R_3 and does not decide Erdős 161(i).

The analytic proof uses classical probability; no external originality asserted. The accompanying finite audit checks witness counts and exact label overlap on arbitrary partitions, not Suen or the asymptotic argument. No stock root checker or submission.
