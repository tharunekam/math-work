# Sharp uncolored fixed-shift intersection bound for integer B₃ triple sums

Let A be a finite integer B₃ set of size t, with repetitions permitted. Let S(h) count s∈3A such that s+h∈3A and the unique unordered triples at s and s+h share at least one vertex. Let r(h) count ordered pairs of unordered pair sums in 2A whose difference is h. Write D=A−A and assume h≠0.

* If h∈D, then S(h)=t(t+1)/2.
* If h∉D, then S(h)=t r(h), where 3r(h)≤2t+1.

The universal leading constant in S(h)≤(2/3)t²+O(t) is sharp for ordinary positive integers, already at h=1. The count permits repeated entries both within a pair and within a triple. This differs from the distinct-color upper bound in SharpSharedVertexBound.md.

## Classification and upper bound

The B₂ condition follows by padding, so a nonzero h in D has unique ordered endpoints a,b with a−b=h. If two triples at that shift share v, remove v, leaving two unordered pairs P,Q with sum(P)−sum(Q)=h. B₃ gives P+{b}=Q+{a} as multisets. Thus P contains a, Q contains b, and their residual singleton is the same. The triple pair consists of a,b added to a common arbitrary unordered pair. These t(t+1)/2 possibilities produce distinct translations by B₃ and cancellation.

For h∉D, the two unordered pairs of any record (P,Q) have disjoint supports. Distinct records have disjoint positive supports, and likewise disjoint negative supports. Indeed, if two positive pairs share v, write them {v,x} and {v,y}. Eliminating h and v gives {x}+Q′={y}+Q by B₃. Since x lies outside Q, x=y. Then Q=Q′ by B₂. Negating the shift gives the other side. A pair record extends by adding an arbitrary common v∈A to both pairs. The new triples have multiset intersection consisting of exactly v, including when v already occurs in a residual pair. This gives the bijection S(h)=t r(h).

Count distinct positive and negative endpoints separately across the r records. Their combined number is ≤2t. A record with one loop (repeated pair vertex) uses three slots across the two supports, one without loops uses four, and one with two loops uses two. At most one record has two loops, since it would express h/2 as an ordered nonzero gap. Thus total slots ≥3r−1.

## Sharpness construction

In the free integer lattice on h,u,e₀,…,e_L take L≥2 and the following t=3L+1 sites:

    A_i = e_i                                  (0≤i≤L)
    B_j = −2e_j + (2j−1)h − u                  (1≤j≤L)
    C_i = 2(e_i+e_(i+1)) − 2i h + u            (0≤i<L).

The u-coordinate separates the three classes and the h-coordinates within a class have the same parity, so h is not a site difference. We have L relations B_(i+1)+C_i=2A_i+h and L−1 relations B_(i+1)+C_(i+1)=2A_(i+2)−h. The first group has a negative loop and the second a positive loop. They supply 2L−1 different records at oriented shift h. Hence S(h)≥(3L+1)(2L−1).

To prove B₃, compare two triples. The u-coordinate identifies the difference between the numbers of C and B vertices. The h-coordinate modulo two identifies the parity of the number of B vertices. The class count differences therefore have the form (−2k,k,k) for an even integer k. Since there are only three terms on each side, k=0. Cancel all common atoms. Every remaining A-index occurs with even multiplicity because every B or C coordinate at every e_i is even. If any A remains, there are two copies of a single A-index on each side. At most one B or C remains per side; if present it belongs to the same class on both sides. Its h-coordinate determines its index, contradicting the cancellation of common atoms. Equality of the two residual A-pairs is also impossible after cancellation.

It remains to compare words consisting of B,C alone, after removal of all common atoms. Let β_i and γ_i be left-minus-right multiplicity differences in B_i and C_i, extended by zero. They have sums zero. At coordinate e_i and at h we get

    β_i=γ_i+γ_(i−1),       ∑ i β_i = ∑ i γ_i.

The second formula uses ∑β_i=0. The first gives ∑iβ_i=2∑iγ_i, so both first moments vanish. One of the B and C classes has at most one term per side. Equality of its counts and first moments forces its difference vector to vanish. If γ=0 the first formula gives β=0. If β=0, the recursion and finite support give γ=0. Every triple is therefore unique with multiplicities.

To obtain ordinary positive integers and shift exactly 1, send h to 1, e_i to K^(i+1), u to K^(L+3), with K=1000L, and translate all sites by K^(L+5). All differences of two triple sums have each nontranslation coefficient of absolute value <K. Repeated reduction modulo K reflects equality of the free-lattice sums. It also reflects whether a single site difference equals 1. Translation preserves both properties. Letting L grow proves the claimed leading constant.

The validator checks both exact formulas on 46,988 nonzero lag records from 1,097 small B₃ sets. It additionally checks 185,002 triple labels on seven explicit extremizing integer sets through t=91. At t=91 there are 59 pair records and 5,369 shared triple pairs at shift 1.
