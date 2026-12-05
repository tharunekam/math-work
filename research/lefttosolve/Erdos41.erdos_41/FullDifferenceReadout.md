# Exact four-term correlations of the full difference set

Let A be a B₃ set of nonnegative integers, D=A−A its full signed difference set, and C(Y)=#(A∩[0,Y]). Endpoints producing a difference may be arbitrarily large. The dichotomy for a fixed nonzero integer shift t has two sides.

## When t is an old difference

For distinct a,b∈A one has the exact identities

    (a+D)∩(b+D) = A ∪ (a+b−A),
    (a+D)∩(b+D)∩(c+D) = A        (a,b,c∈A distinct).

The second is valid on all of ℤ, including negative integers. It follows from the two-slot bound for the signed representation at an output outside A. The first follows also from the common-neighbor identity in [DenseDifferencePatterns.md](DenseDifferencePatterns.md). Consequently for each fixed t=a−b and every sufficiently large x, the two simultaneous bits x∈D, x−t∈D encode exactly the single bit x+b∈A. There is an exact additive-constant relation between their counting functions on positive integer prefixes. More generally, for any old set X⊂A∩[0,H] of size m≥2 and integer z>2H, the number r(z)=# {x∈X : z−x∈D} equals m if z∈A and is otherwise at most one. Every factorial moment (r(z))_k at k≥2 is precisely (m)_k times the indicator of A. These conclusions concern exact integer correlation.

## When t is outside D

A representation t=a+b−c−d, with each pair internally unordered and repetitions allowed, is called one record. Its positive pair is disjoint from its negative pair, since cancellation would make t a single difference. The positive supports of different records are disjoint, and their negative supports are likewise disjoint. Indeed, cancellation of one common positive occurrence leaves an equality of two three-term sums, and B₃ recovers both remaining pairs. Negating t gives the negative-side assertion. This extends the role calculation of [SharpSharedVertexBound.md](SharpSharedVertexBound.md) without color constraints and allows repeated entries within one side.

Fix any finite integer interval I⊂(max(0,t),∞) and put r=# {x∈I : x,x−t∈D}. Each such x supplies a record by taking the unique ordered A-pairs for the two differences; both differences are nonzero. A fixed record accounts for at most two such x. There are at most four pairings of one positive endpoint with one negative endpoint; complementary pairings sum to t, so at most one of each complementary pair can exceed max(0,t). There are therefore at least ceil(r/2) distinct records, each retaining at least one witness x in I.

For any Y≥0, remove the records meeting [0,Y]. At most 2C(Y) records disappear, by the disjointness within each role. The remaining records contain a pairwise vertex-disjoint family of size at least

    ceil(max(0,ceil(r/2)−2C(Y))/4).

All its vertices exceed Y, and each selected record retains its two witnessed gaps x,x−t. To obtain the factor 4 form the conflict graph of records with edges for shared vertices across roles. Each vertex has degree at most four. A finite nonempty induced subgraph cannot have minimum degree four: this would use four distinct shared endpoints at every record, match every positive occurrence to a negative occurrence inside the same subgraph, and hence make the sum of the left sides t over all records zero. Since t≠0 this is impossible. The graph admits a greedy four-coloring by repeatedly removing a vertex of degree at most three and reinserting in reverse order. A largest color class has the claimed size. These bounds permit zero available records.

## Arbitrarily slow decay despite prescribed forbidden shifts

Fix a nonempty finite S⊂ℤ and any ω(N)→∞. Take a finite nonempty positive integer B₃ prefix F such that (F−F) contains no nonzero member of S−S. There is an infinite B₃ extension A with the same exclusion, with

    liminf C(N)/N^(1/3)=0,       limsup C(N)/N^(1/3)=1/3,

and infinitely many N satisfying

    # {1≤x≤N : x+S⊂A−A} ≥ N/ω(N).

The exclusion makes every nonzero relative offset of the planted pattern fall into the off-difference case. For S={0,t} this produces essentially linear-sized off-difference *four-term* correlation along selected scales at an arbitrarily slow rate, even though the individual shift t is never realized by two A-points. In conjunction with the zero upper Banach density from [FullPairWindows.md](FullPairWindows.md), there is no universal decay rate for these normalized pattern counts. The example has zero lower cubic density.

Translate S first so that its minimum is zero; at the end shift the counted starts back by this fixed constant, enlarging N by the same bounded constant if necessary. The estimates below have room for this change. Write K=max S. Given the current prefix F, choose an integer q>10(max F+K+1). For a large integer L form the set of desired pair gaps

    Δ={q(2L+i)+s : 0≤i<L, s∈S}.

These are distinct positive integers between 2qL and 3qL+K, with the maximum strictly smaller than twice the minimum. Pair each d_j∈Δ with its own anchor M_j=B 10^j by adding M_j and M_j+d_j. Choose B>10(max Δ+max F+1), and increase B arbitrarily to delay every new element. In any equality of triple sums the low parts total less than B, so decimal digits identify how many endpoints came from each pair, as well as the number of old terms.

For all three terms new, the remaining signed relation has length at most three among distinct gaps in Δ. No such nonzero relation exists because max Δ<2min Δ. With just one new term its gap exceeds every possible difference of two old two-term sums. With two new terms the only potentially small nonzero low difference is the difference of two distinct gaps. If they have different i it has magnitude at least q−K>max F; if they have the same i it is a nonzero element of S−S, which cannot equal an old one-term difference. The equality therefore fixes every multiplicity and B₃ for the old prefix finishes the proof. All fresh differences other than the prescribed ±Δ have magnitude greater than K, as do the prescribed gaps, so the exclusion persists.

Each of the L integers x=q(2L+i) supplies x+S⊂D. Since q has already been chosen, L can be taken so large that ω(3qL+K+|min S_original|+1)>5q, giving the asserted count, including any translation of S. Make B large enough at stage j that the counting quotient is <1/j throughout this new pair block and just before it. The block is finite and B is freely adjustable even after L is fixed.

Between pair stages insert the explicit separated p-element B₃ block of Wang and Yang ([arXiv:2611.01871](https://arxiv.org/abs/2611.01871), Proposition 2.3 and Lemma 3.1). Choose prime p>max(3,3 max F,K). Its internal distinct one- and two-term sums are more than p apart. Its translation 18p³+p places it more than K beyond the prefix, so the forbidden single differences remain absent. At the cutoff 27p³+p its p new elements give a ratio with lower limit 1/3. The upper calculation in their Proposition 3.2 is blockwise and uses only |F|/p→0, which holds by the B₃ prefix bound and p>3 max F. Thus the ratio is at most 1/3+o(1) throughout each inserted dense block. In the gaps the ratio decreases. This proves the exact upper limit despite the interspersed sparse pair stages, and the delayed pair stages give the zero lower limit. Every triple equality in the union is contained in a finite stage.

[FourTermShiftMatching.lean](FourTermShiftMatching.lean) formalizes the ordinary old-shift readout and same-sign matching identities. [verify_four_term_readout.py](verify_four_term_readout.py) checks the exact readouts, row disjointness, conflict-graph degeneracy and small-prefix removal in 34,968 finite shift/window cases. Its nine finite pattern grafts preserve B₃ and all prior planted patterns and forbidden differences. The limiting construction and conflict-graph count are deductions on paper, and no proof of the unrestricted root follows from them.
