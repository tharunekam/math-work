# First N gaps in a finite Sidon extension

There are absolute constants C,D with the following property. Fix B≥0 and a Sidon set F⊆[0,B] of integers. For every sufficiently large integer N, depending on (F,B), there is a finite integer Sidon set T such that
```
T∩[0,B]=F,       |T|≤D N^(2/3),       max T≤C N²,
[1,N]⊆{y−x : x,y∈T, x<y}.
```
Here Sidon means that all unordered two-term sums, including doubles, are distinct. Equivalently, positive differences have unique representations. The elementary counting lower bound for any such T is |T|(|T|−1)/2≥N.

## A sparse set realizing most required gaps

Choose an odd prime p with N^(2/3)≤p≤3N^(2/3) by Bertrand's postulate. Put M=p(p−1)>N and take the cyclic Ruzsa set given in Chinese-remainder coordinates by (i,gⁱ), for a primitive root g modulo p. Each difference whose two coordinates are nonzero has a unique ordered representation: fixing the first coordinate a, the second determines gʲ times the nonzero factor gᵃ−1. The set has p−1 elements. [Ruzsa, *Solving a linear equation in a set of integers I*](https://doi.org/10.4064/aa-65-3-259-282)

Translate uniformly modulo M and take least nonnegative representatives. For each integer 1≤d≤N with p∤d and (p−1)∤d, the cyclic pair has a uniformly distributed larger-oriented residue. Its ordinary difference equals d with probability 1−d/M. Consequently some cut misses at most
```
⌊N/p⌋ + ⌊N/(p−1)⌋ + N(N+1)/(2M) = O(N^(2/3))
```
gaps. Its integer set R is Sidon by cyclic uniqueness.

Delete the upper endpoint in R of every realized positive difference of F. This deletes at most K=|F|(|F|−1)/2 marks. Each deleted point loses at most 4√N+4 representations with gap ≤N: an interval of span N contains at most 2√N+2 marks since its positive differences are distinct integers ≤N; use both adjacent intervals. The loss O(K√N) is at most N^(2/3) once N is sufficiently large relative to F. Translate the retained part by U=M+2B+1 and unite it with F. The old, mixed, and new unordered sums occupy disjoint ranges. A mixed-sum collision between distinct pairs would give an old positive difference among the retained marks. This union is therefore Sidon, and the original prefix through B is preserved. It lies below 2M+2B+1.

## Completing the missing gaps

If a finite Sidon set S has m marks and does not realize d>0, put P=m(m+1)/2. Consider adding the two distinct marks x,x+d. At most
```
2m + 2mP + 3P + 6m
```
integer translations x are forbidden. Mark overlaps exclude ≤2m. An old sum equal to a mixed sum determines x once the old summands, the single old mark, and the choice of x or x+d are specified (≤2mP). A new-new sum equal to an old sum determines 2x (≤3P). A new-new sum equal to a mixed sum determines x (≤6m). Mixed sums are pairwise distinct because d is missing, and the three new-new sums are pairwise distinct because d>0. Each type of equality is accounted for, including repeated summands.

Starting with the union just constructed, select any still missing d≤N. Some x>B lies among the next 2mP+3P+8m+1 integers and safely supplies its representation. It is important that the lower cutoff stays at B. The finite set may already contain much larger marks. Adding the new pair never spoils an earlier representation, so O(N^(2/3)) repairs suffice. At every step m≤D N^(2/3) with an absolute D, by the bound on the starting cardinality and the number of holes. Thus x+d≤B+O((m+1)³)+N≤C N². All implicit constants apart from the starting threshold for N are absolute.

## A single infinite witness and the quantifiers

For any exact prefix and any lower threshold j, the construction gives an N≥j, a complete set of witnesses for d≤N and a bound on the number of occupied coordinates through ⌈CN²⌉. Freeze that entire interval. The resulting nonempty open cylinder satisfies the same two conclusions for this N. The union of such cylinders over N≥j is open dense in the space of nonnegative Sidon sets. Intersect over j. Every resulting set A is already perfect, since every positive d occurs at some finite horizon and Sidonicity guarantees uniqueness. On each such A, writing a_d for the larger endpoint of gap d, infinitely many N satisfy simultaneously
```
max_{1≤d≤N} a_d ≤ C N²,         |A∩[0,⌈CN²⌉]|≤D N^(2/3).
```
Other established open dense demands, including the simultaneous gap-frequency properties, may be imposed on the same A. The subsequence of successful horizons may be sparse. A bound at each individual index d remains a different question. [Companion frequency estimates](PERFECT-GAP-FREQUENCY.md)

The qualitative finite-to-infinite extension is classical (Hall, 1947). Lev's greedy construction bounds individual endpoints cubically, while explicit lower bounds on individual endpoints along subsequences are recorded in the Erdős discussion. The finite argument above combines Ruzsa's cyclic construction, a cut average, finite deletion, and a count of forbidden translations. Directly taking p>N+1 with M sufficiently larger than N² in the cut argument also gives a starting ruler of diameter O(N²) with O(N) marks and no missing gaps if no initial prefix is imposed. The present construction addresses the additional cardinality bound and exact prefix simultaneously. This is a mathematical derivation with a finite computational replay. Priority for this simultaneous tradeoff has not been established. [Hall attribution](https://arxiv.org/pdf/2510.19804) · [Erdős 1194](https://www.erdosproblems.com/1194) · [Formalized endpoint lower bound](https://github.com/lechmazur/erdos_1194)

## Finite check

The verifier enumerates every cyclic cut for each of eight horizons, checks all unordered sums of the final set, and checks the explicit forbidden-translation criterion against direct detection at 50 candidate positions per repair. With F={0,1,4,10} and cutoff B=12, at N=128 it used p=29, deleted six marks, saw 48 initial holes and made 45 repairs, ending with 116 marks through 59874. Some repairs supply another gap incidentally. [Exact integer replay](verify_gap_horizon.py)
