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

## Simultaneous sharp-order reciprocal growth

In every finite prefix one can choose a single perfect set A with the preceding two horizon bounds and also
```
liminf_{X→∞} (Σ_{d≤X} 1/a_d)/log log X ≥ (1−log 2)/log 2.
```
The matching universal order O(log log X) for every perfect ruler is proved in the [companion note](PERFECT-GAP-FREQUENCY.md). This additional conclusion uses an explicit scale schedule.

Start with a sufficiently large prime. Write M_j=p_j(p_j−1). At stages j that are positive powers of two, choose a prime between p_(j−1)^9 and twice that value. Call these the special stages. At other stages choose a prime between j²p_(j−1)² and twice that value. Bertrand's postulate supplies all choices. At an ordinary stage attach a cyclic ruler whose reciprocal contribution on gaps [⌈√M_j⌉, M_j] is at least its cut average prior to old-gap deletion. The positive-difference computation in the companion note gives 1−log 2−o(1) after the far translation. Only the fixed finite initial stages depend on the prefix.

At a special stage put N_j=⌊p_j^(3/2)⌋ and use this p_j in the finite construction above. If the preceding stage has O(p_(j−1)) marks, then K=O(p_(j−1)²) and K√N_j=o(p_j). The cut leaves O(p_j) holes including deletion losses, and O(p_j) further points suffice for the repairs. Freeze through ⌈C N_j²⌉. At an ordinary stage the starting set has O(p_(j−1)) marks and at most p_j−1 are added. These bounds hold inductively with one absolute constant for all sufficiently large j: the unperturbed cut misses at most a fixed multiple of p_j; the smaller terms from previous marks and their deletions are absorbed as the primes grow. The cutoff after every stage is O(p_j³). In particular the old cutoff is o(M_j) even immediately after a special stage. Thus the far translation can still have ratio 1+o(1) to M_j. An ordinary cut loses O(p_(j−1)²p_j/M_j)=O(j⁻²) reciprocal weight through discarded pairs. Later stages preserve every existing pair. Perfectness follows because the special horizons tend to infinity.

The displayed reciprocal gap windows are disjoint. Put L_j=log p_j. At an ordinary stage L_j=2L_(j−1)+2log j+O(1); at a special one L_j=9L_(j−1)+O(1). The errors in the corresponding log L_j increments are summable since L_j grows at least geometrically. There are O(log j) special stages up to j, whence log log M_j=j log 2+O(log j). Summing the contributions of j−O(log j) ordinary stages proves the liminf first at M_j and then between checkpoints by monotonicity and the bounded one-step increase of log log M_j. The special stages give the prescribed size and simultaneous endpoint bounds. In this construction perfectness, the sparse horizons and the global reciprocal rate hold on the same ruler.

## Finite check

The verifier enumerates every cyclic cut for each of eight horizons, checks all unordered sums of the final set, and checks the explicit forbidden-translation criterion against direct detection at 50 candidate positions per repair. With F={0,1,4,10} and cutoff B=12, at N=128 it used p=29, deleted six marks, saw 48 initial holes and made 45 repairs, ending with 116 marks through 59874. Some repairs supply another gap incidentally. [Exact integer replay](verify_gap_horizon.py)
