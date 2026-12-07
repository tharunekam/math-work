# Folding a bounded number of moving centres into one origin

Let A⊂ℤ be an ordinary B₃ set and let c₁,…,c_k be distinct centres. They can depend on the entire finite witness. There is an injective map from A to an ordinary B₃ set in ℕ such that every site within distance H of any centre maps below M H + T, where M and T depend only on k. The same map works for every H simultaneously. One may take M=O(k³). For one centre one can take M=4 and T=1.

This gives an exact finite multi-centre formulation of the original Erdős question. Fix any k≥1. Failure of the original assertion is equivalent to the existence of constants c>0 and H₀ such that for arbitrarily large final budgets L one finite ordinary B₃ row A_L and at most k centres satisfy, simultaneously for every integer H₀≤H≤L,

    #{a∈A_L : min_i |a−c_i|≤H} ≥ c H^(1/3).

The rows and centres may vary with L. Counts in overlapping intervals count each site once. This is an equivalence for the original positive lower cubic density, with no logarithmic loss. The unbounded-centre construction in MovingWindowDigitCompression.md has a different premise.

## Signed folding with colour information

Assign each a a nearest centre, breaking ties by the smallest index. Give a the colour (i,+) if a≥c_i and (i,−) if a<c_i. Set d_a=|a−c_i|. Choose 2k distinct integer tags t_colour in [0,T] forming B₃ and put M=3T+1. The codeword is M d_a+t_colour. Its quotient and residue determine a, since the colour specifies both origin and orientation.

In an equality between two sums of three codewords, reduction modulo M gives equal ordinary sums of tags because both tag sums lie in [0,3T]. Hence the two triples have identical multisets of colours. Cancelling their tag sums gives equal sums of distances. Call the two multisets of sites X and Y and split them by their assigned signs. Equality of the distance sums and equality of the colour counts imply

    sum(X⁺) + sum(Y⁻) = sum(Y⁺) + sum(X⁻).

All centre offsets cancel separately by colour. Each side still has exactly three summands since |X⁻|=|Y⁻|. Applying B₃ in the original row recovers the equality of the two mixed multisets. Every original site has one assigned sign. Restriction of the mixed equality to the positively assigned sites recovers X⁺=Y⁺, and restriction to the negatively assigned sites recovers X⁻=Y⁻. Thus X=Y, including repeated sites. This argument permits different centres for different sites and arbitrary interlacing of their numerical order.

For k=1 choose positive tag zero and negative tag one. Their triple sums record the number of negative terms. The map is simply

    x ↦ 4 |x−c| + 1_{x<c}.

The radix 4 is optimal among maps of this displayed form with the same tags that preserve B₃ for every input. For c=7 and radices 1,2,3 respectively, take original rows {0,7,23}, {0,7,22}, {0,7,29}. They are all B₃. The respective encoded triples of sites are {0,8,16}, {0,15,30}, {0,22,66}, each giving distinct unordered equal three-sums.

For general k take a prime p>3 with 2k≤p=O(k) and use the first 2k moment-curve points indexed by 0≤j<2k. Store j, j² mod p, j³ mod p in three base-3p fields. Each coordinate sum of three sites is strictly below 3p. Equality of tag sums therefore gives equal first three power sums modulo p. Newton's identities determine the monic cubic with the three sites as roots with multiplicity, since 2 and 3 are invertible. The residues j distinguish all the selected indices. These integer tags are B₃ and T=O(k³).

## Why the finite formulation recovers the unrestricted root

A counterexample at the origin supplies the finite witnesses by taking a long prefix and the single centre 0. Conversely fold each finite witness. For every large fixed X use H=floor((X−T)/M). As soon as L≥H, the image has at least cH^(1/3) points in [0,X]. Extract a subsequence of witnesses whose membership indicators converge pointwise on ℕ by the usual diagonal argument. Membership on every finite initial interval eventually stabilizes. The limiting row inherits all its counting lower bounds and is infinite. Any collision of triples would already be a collision in the stabilized finite part of one witness, hence the limiting row is B₃. This gives a genuine counterexample to the original assertion. Finite feasibility at budget L can equally be searched in the bounded output interval [0,ML+T], after removing irrelevant source sites.

In particular an affirmative proof of Erdős 41 must rule out such finite witnesses for each fixed number of centres. The centres can tend to infinity, cross each other, or have separations much larger than L. A countable system of unrelated centre locations without a bounded covering number is not covered by this exact implication.

## A lower bound on the price of a universal colour decoder

Consider any code on all pairs (x,j), 0≤x≤H and 1≤j≤m. Suppose every encoded triple sum determines both the original scalar sum and the unordered triple of indices, for all inputs with repetition. If its largest nonnegative codeword is Y, then

    3Y+1 ≥ (3H+1) binom(m+2,3).

Every colour multiset can be used with every integer data sum from 0 through 3H, simply by assigning three bounded nonnegative scalar values with that total. Distinct decoded pairs must occupy distinct encoded sums. This proves the inequality and shows why a universal decoder pays a cubic price in the number of colours. With m of order log H it gives H(log H)³ as a lower bound on the full rectangular input. It does not rule out cheaper encodings that use the actual sparse parent row or need less colour information.

The companion regression exhausts 8,370 one- and two-centre fold tests on small B₃ parents, with 83,700 ordered-by-index triples including repetitions. It separately tests 8,211 triples on larger three-centre parents and verifies the three radix failures. The construction, equivalence and universal-decoder lower bound above are written proofs.
