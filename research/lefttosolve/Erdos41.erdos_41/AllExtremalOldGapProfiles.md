# All large extremizers of the initial positive-gap bound

Let H=2N+δ≥5000 with δ=0 or 1, and let m≥1. For an ordinary B₃ row A put G={1≤d≤H : md∈A−A}. By AllHeightOldGapExtremum.md its maximum cardinality is ⌈H/2⌉. Up to equality of the gap sets themselves, there are exactly five maximizers at even H and three at odd H.

In both parities one maximizer is the set of all odd numbers in [1,H]. To specify every other maximizer start with the upper half U=[N+1,H]. For every s in the indicated set S, add N−s and remove 2N−2s.

| Parity | Allowed S |
|---|---|
| H even | ∅, {0}, {1}, {0,1} |
| H odd | ∅, {0} |

Every listed pattern has an ordinary finite integer witness for every m. The classification below uses no finite search; verify_extremal_old_gap_profiles.js independently audits the short final list.

## A small minimum forces all odd sites

Suppose |G|=⌈H/2⌉ and g=min G. Use the definitions T and R_d in AllHeightOldGapExtremum.md. Coarse padding gives T≤9. The ordered-anchor improvement there gives
$$
 T|G|\le 2H+T(T-1)+2\binom T3 .
$$
For T=5,…,9 the ratios of the error to T/2−2 are 80,70,224/3,84,96. Hence T≤4 for H≥5000. Each d∈G has R_d≤4 and at most four ordered Schur decompositions.

Suppose 4g≤H. On [g,H+g] the zero-extended indicator f satisfies f(x)+f(x−g)=1 except for at most four double hits and five holes, by inclusion-exclusion. The first g-block misses at most five values; the third misses at most nine. For g≥10, there is an old w∈[3g,3g+9] with at least g−10−10 ordered decompositions from the first block. As this is at most four, g≤24, including the small cases.

Removing the ≤9 defects from [g,H] leaves one interval of length ≥(H−g+1−9)/10≥490. Its membership agrees with a period-2g pattern C containing g residues, with C+g its complement. Let X=245. For each old d≤X the interval length after subtracting d is at least 245≥5·2g. If C and C+d intersected, the interval would supply at least five pairs with shift d. Thus C+d is the complement of C. The complementary shifts form g+K where K is the stabilizer of C; |K| divides g. If |K|<g then |G∩[1,X]|≤X/4+g/2. But summing the alternating rule through X gives |G∩[1,X]|≥(X−g−4)/2, contradicting X=245 and g≤24. Hence the stabilizer is the even-residue subgroup of Z/(2g), and all old d≤X are odd.

If G is all odd through Y≥245 then that same summation gives at most 15 missing odds through Y. Any even w with Y<w≤min(H,2Y−72) has at least 36 ordered decompositions into positive odds ≤Y. At most 30 are spoiled by missing values, greater than four remain, and w cannot be old. Iteration reaches H. The cardinality assumption then forces G to contain every odd site.

## Confining the upper-half changes

It remains to consider g>H/4. Every old low d≤N excludes the distinct upper-half value 2d. By equality of cardinalities, these are exactly all the missing upper values. All upper odd numbers are present. Write S={N−d:d∈G,d≤N}.

For an even low d=N−s, the upper odd sites u∈[N+1,H−d] and u+d are both present. Thus floor((s+δ)/2)≤R_d≤4, so s≤9. In particular all even c≤N−10 are absent. Now take an odd low d=N−s. If s≥39, the interval [N−floor((s−1)/2), N−10] contains at least ten consecutive integers, at least five even c. For each such c, its double 2c is in the upper half and is present since c is absent. Also u=2c−d is an upper odd number. All five pairs u,u+d violate R_d≤4. Thus s≤38 for all low elements.

All missing upper sites are now at least 2N−76. For any old d=N−s and 1≤k≤s+δ the site N+k is old. Its sum with d is 2N+k−s, old whenever s−k is odd. This gives floor(s/2)+δ≤R_d≤4. Thus S⊆[0,9] for δ=0 and S⊆[0,7] for δ=1.

## Distinct Schur triples cannot share a gap

In any relation u+v=w inside G, both summands lie in [N−9,N+10] and its output lies in [2N−18,2N+1]. The old gap 2u is absent for every u∈G, so the summands differ. Represent u,v,w by their actual positive arcs in A and use the triangle fact.

If two unordered relations share the output w, distinct intermediate vertices would be separated by at most 19 quotient units, which would put a positive number ≤19 in G. If they share a summand d, its actual ordered arc is fixed. Two distinct third vertices on the same side likewise differ by at most 19 quotient units. If they are on opposite sides, the distance between them is mW with 3N−27≤W≤3N+30, obtained by adding three small arcs. This W is an old quotient gap, possibly beyond H. Every integer in [N+20,2N−20] belongs to G. For each u∈[N+50,2N−50], both u and W−u lie in that fully occupied interval. Thus W has at least N−99 ordered decompositions into positive old gaps. Its own endpoint span is at most 2mH, which contains at most 2T vertices of its residue. The triangle fact allows at most 2(2T−2)≤12 ordered decompositions. This is a contradiction. An output cannot equal another relation's summand by the disjoint ranges. Therefore the unordered Schur triples in G form a matching.

Conversely a finite set of positive candidate gaps with no doubles and with disjoint unordered Schur triples can be realized exactly through H. Use one block {0,u,u+v} for each relation and one two-point block for each remaining gap. Internal positive gaps are distinct and every internal Schur relation is the actual corresponding path, so the high-radix separation argument of InverseGapRealizability.md gives a B₃ row.

## The remaining offsets

A single low d=N−s belongs to at most one unordered Schur triple. Using its sums with the upper sites N+k again yields floor(s/2)+δ≤1. Thus s≤3 for even H and s≤1 for odd H.

For δ=0, if s=2 its sum with N+1 is the old odd output 2N−1. Its sum with N+2 must therefore be absent, which forces 0∈S. Its sum with N is 2N−2, which must also be absent, forcing 1∈S. But its sum with N−1 is 2N−3, another old odd output, impossible. If s=3, its sum with N+2 is 2N−1. Its sum with N+3 forces 0∈S by the same matching condition, whereupon its sum with N produces the second old odd output 2N−3. Hence S⊆{0,1}. These four possible subsets all work: ∅ and {0} are sum-free, {1} has just (N−1)+(N+1)=2N, and {0,1} has just (N−1)+N=2N−1.

For δ=1, if s=1 the sum (N−1)+(N+2)=2N+1 is present. Its sum with N+1 forces 0∈S, for otherwise 2N would also be present. But then N+(N+1)=2N+1 gives a second representation of that same output. Thus S is ∅ or {0}. The former is sum-free and the latter has just N+(N+1)=2N+1. All odd gap patterns are also sum-free. This proves the stated classification and realization.
