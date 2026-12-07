# Simultaneous prime-scale guards in one cubic-sized ordinary B₃ block

For every finite ordinary integer B₃ seed F, let D=|{a−b:a,b∈F, a≠b}|. For all sufficiently large primes p there is a block E of (p−1)/2 to p sites in [60000p³,70000p³] such that F∪E is B₃. For *every* missing positive gap v≤p/16, E simultaneously contains at least p/[1536(D+1)²] vertex-disjoint four-site witnesses for v: their two strict pair sums differ by exactly v. Disjointness here holds among witnesses for each fixed v; witnesses for different v may share sites. In particular deletion of at most p/[4096(D+1)²] sites leaves a witness for every missing v in that entire range. The range grows linearly with the prime and the block cardinality.

## A single independent set of pair-sum labels

Represent the residues modulo p by 0,…,p−1. Put V={2t² mod p: t≠0}. On V connect two distinct residues when their difference modulo p is a nonzero old signed gap. The maximum degree is ≤D. Take p larger than twice the old diameter and larger than any fixed constant used below. For 1≤v≤floor(p/16) absent from the native positive gap set of F, v is unoccupied modulo p in both signs among the signed old gaps.

There are at least p/8 *unwrapped* pairs r,r+v belonging to V, with 0≤r<p−v. To check this, write χ for the quadratic character, χ(0)=0. For v≠0 the sum of χ(r(r+v)) over the field is −1: the equation z²=r(r+v) becomes (2r+v−2z)(2r+v+2z)=v², which has p−1 solutions. Expand (1+χ(r/2))(1+χ((r+v)/2))/4 over all r. Its sum is (p−1)/4. Removing the two inputs with a zero factor argument costs at most 1, leaving at least (p−5)/4 cyclic label pairs. At most v of them cross the chosen residue boundary; the stated bound follows for large p.

Sample vertices independently with probability q=1/[4(D+1)], then keep exactly those sampled vertices having no sampled neighbor. The resulting W⊂V is independent. Two candidate endpoints r,r+v are nonadjacent, so after both are sampled the conditional probability that any other neighborhood vertex is sampled is at most 2Dq≤1/2, by the union bound. Thus the expected number X_v of surviving unwrapped label pairs of difference v is at least p q²/16 = p/[256(D+1)²].

Changing one sampling bit can change W at at most D+1 vertices. Each such vertex participates in at most two unwrapped pairs of one specified shift v, so changing one bit alters X_v by at most 2(D+1). The bounded differences inequality gives

    Pr[X_v < p/(512(D+1)²)] ≤ exp(−p/(524288(D+1)⁶)).

Taking a union bound over at most p tested shifts gives a simultaneous W once p is sufficiently large depending on F. The concentration inequality used here is stated in Daniel Hsu, *McDiarmid's Inequality*, Theorem 1. [Lecture notes](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf)

For each fixed v the surviving pairs form a graph of maximum degree two on W; its edges are the available unwrapped pairs {r,r+v}. A greedy maximal matching keeps at least a third of the edges since a selected edge removes itself and at most two more. This proves the stated disjoint-witness count once the labels have been lifted to site pairs.

## Lifting all labels without a three-sum collision

Use the dense moment-curve extension in DenseWholePairSumPatterns.md, with B=64p and L=65536p³. For each integer 1≤t≤(p−1)/2 include the core site

    L+B² cent_p(t)+B cent_p(t³)+y,      y=t² mod p in [1,p−1].

Each r∈W is represented uniquely by r=2t² mod p using a core parameter from this interval. Include its negative-parameter partner, using opposite signed upper coordinates and the low digit 4p+r−y. All low digits are between zero and 6p and reduce modulo p to the intended square t². The two sites at label r have exact ordinary sum 2L+4p+r. Distinct labels use disjoint site pairs. Thus an unwrapped label pair r,r+v gives exactly the desired four-site witness, with no residue ambiguity.

For completeness, L separates the number of new summands in any equality of triples, and B separates the three coordinates after that count matches (p also exceeds the old height). With three new sites the first three power sums of the finite-field parameters agree, giving identical triples by Newton's identities. With one new site the first moment determines it. With two new sites their first and third moments determine the unordered pair unless their field sum is zero. In that case each is one of the selected antipodal pairs and its integer sum is 2L+4p+r. Equating two such outputs up to an old-site gap is excluded by independence of W unless the pairs and the old sites are the same. With no new sites use the old B₃ property. The previously derived cubic location and >4000p² internal spacing bounds apply to the same coordinate widths.

## A matching order-of-growth obstruction for this lift

The first missing integer p itself can never be guarded by these new sites, even using pairs outside the selected antipodal family. More generally no two distinct unordered pairs of E, repeats allowed, have pair-sum difference v with

    p divides v,   0<|v|<B²−2Bp−12p.

If the high-digit integer sums differ, their contribution to the difference has magnitude ≥B², whereas the middle-digit disagreement has magnitude <2Bp and the low disagreement <12p. The stipulated bound forces equality of the high-digit sums and hence of the first parameter moments over the field. Reducing the difference v modulo p gives equality of the second parameter moments from the low digits. For odd p these two moments recover both the sum and product of the two parameters, hence their unordered pair; there is just one site per included parameter. This is impossible for nonzero v. In particular p>diam F is a genuinely missing old gap, but no four-site witness for p can lie in E. The all-missing-gap interval through p/16 is optimal in growth order for the stated lifting scheme.

## Consequences for folding

At each stage of PersistentGuardsAndAffineCutCongestion.md take a prime p_i sufficiently large that the preceding assertions hold, p_i/(1+|F_(i−1)|)^4→∞, and the prescribed deletion envelope satisfies ε(n)<1/[4096(D_i+1)²] whenever n≥(p_i−1)/2. Impose all desired lacunarity and moving-radius conditions as before. The new test range can be taken as G_i=floor(p_i/16). A single retained block therefore forces, for every interval of length d_i G_i in any genuine affine-fold target Y,

    Σ_(r mod d_i) binom(|{y∈Y∩I : y≡r mod d_i}|,2) ≤ binom(|F_(i−1)|,2).

Here d_i is its positive slope magnitude; reflections and the block translation do not change this bound. If Y(H)≥c H^(1/3) eventually, the finite modular count in the preceding paper implies

    liminf_i d_i/sqrt(p_i) ≥ c^(3/2)/4.

Since |E_i|≤p_i, the same lower bound holds after replacing p_i by the actual number of sites of the raw or retained block. The retained span is at least a fixed multiple of p_i³ by three-sum counting, so its image span is at least a positive c-dependent multiple of p_i^(7/2) for all sufficiently large i. This is a growth requirement relative to the actual new block, in addition to the preceding arbitrary-envelope and all-horizon crossing conclusions.

The checker counts every tested unwrapped shift for fixed finite samples, verifies the old-gap graph condition and the exact integer lifts, and exhausts unordered triple sums for two smaller seeds. Its finite examples have 6,782 tested shifts and 1,006,863 explicitly distinct ordinary triple sums. Large-prime examples check all label differences and integer tag lifts; ordinary B₃ there follows from the proof.
