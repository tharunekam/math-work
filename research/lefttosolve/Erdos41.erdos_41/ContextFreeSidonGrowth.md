# Sharp growth of context-free weak B₃ digit sets

Fix an integer radix b≥2. Write A(X)=|A∩[0,X]| for A⊆ℕ. Assume that A contains no six distinct integers x₁,x₂,x₃,y₁,y₂,y₃ with ∑xᵢ=∑yᵢ. If the canonical base-b expansions of A form a context-free language, then

    A(X) = O_A,b((1+log X)²).

The exponent two is attained by an ordinary B₃ set, where all equal triple sums agree as multisets even with repeated summands. For regular digit languages the sharp exponent is one. In particular, neither a pushdown automaton nor a finite automaton in any fixed base recognizes a counterexample to unrestricted Erdős 41. Arbitrary integer sets need not admit either description.

## A finite grammar bound

A 3×3 grid of pairwise distinct integers Uᵢ+Vⱼ would violate the hypothesis: the triples in the diagonal and in the cyclically shifted diagonal use six distinct grid cells and have the same sum.

Fix a total padded word length n≥1 and a grammar in Chomsky normal form, with B binary productions and D terminal productions. For a nonterminal V at span [i,j), take all length-(j−i) inside words derivable from V, and all outside pairs (u,v) for which the grammar can derive uVv with |u|=i, |v|=n−j. Every combination of an inside word t and outside context is accepted. The value of utv equals

    b^(n−i) val(u) + val(v) + b^(n−j) val(t).

All the padded words formed are distinct. The grid obstruction implies that if there are at least three possible inside words then there are at most two possible outside contexts.

If the root has at most two possible words we are done. Otherwise choose a parse of each accepted word, start at the root, and descend into any child having at least three possible inside words until no such child exists. For a terminal production, the anchored digit is fixed, with at most two outside contexts. For a binary anchor V→YZ and a fixed split i<k<j, each child has at most two choices and the outside has at most two choices. There are therefore at most

    2 + 2Dn + 8B·binom(n+1,3)

accepted words at length n. Ambiguous grammars are allowed. For cumulative counts either prefix canonical expansions by arbitrary leading zeros (context-free languages are closed under concatenation with a regular language), or sum this bound over lengths. Both give polynomial language growth, the only consequence needed in the next section. Padding gives the displayed bound directly on A(bⁿ−1) for a fixed grammar of the padded language. If a different grammar is allowed at every length n, then exact recognition of a row with at least c·b^(n/3) sites still requires B+D of order at least b^(n/3)/(n+1)³.

The grammar argument works for any positional numeration system in which digit contributions add and accepted length-n codes represent distinct integers. It uses only the independence of digits inside and outside a fixed span. If all canonical representations up to X can be padded to the same length O(log X) with this uniqueness, the same cubic logarithmic bound applies even with unequal positional weights, for example Zeckendorf representations.

For a deterministic layered branching program reading a digit per level with at most W states per level, the number of reachable prefixes at the states on any accepting path never decreases. If it first crosses from at most two to at least three on an edge, the grid bound gives at most two possible suffixes beyond that edge. Thus there are at most four accepted words per crossing edge; paths without a crossing give at most two per final state. This proves A(bⁿ−1)≤4bWn+2W for exact padded recognition. The same argument applies to NFAs if the edge count is used directly. Powers of a base b≥4 give a regular ordinary B₃ set attaining logarithmic growth. In radix 2 or 3 one can use powers of b². In particular, if a weak row has superlogarithmic growth along a subsequence, then its base-field generating series ∑ₐ∈A zᵃ is transcendental over 𝔽ₚ(z) for every prime p. Indeed Christol’s theorem would otherwise make its indicator p-automatic. See the statement in Rowland, Stipulanti and Yassawi, *Algebraic power series and their automatic complexity I*, https://arxiv.org/abs/2308.10977 .

The regular case has a structural refinement. Trim a deterministic automaton for canonical expansions. If a cyclic strongly connected component has two edges from one vertex staying in the component, extend each to a return word and repeat to obtain two equal-length return words with different initial labels. Concatenating these gives exponentially many accepted words at a sequence of lengths, contrary to the preceding bound. Thus each cyclic component is a simple directed cycle. Fixing entries, exits, and connecting paths leaves finitely many templates x₀y₁^t₁x₁⋯yₖ^tₖxₖ with independent nonnegative tᵢ. On each one the numerical value telescopes as below. Its distinct nonconstant suffix exponent forms are drawn from ∑ⱼ≥ᵢ |yⱼ|tⱼ and are linearly independent. At most one can be active. Indeed, if two are active, choose two independent parameter columns. The resulting suffix directions in those two coordinates lie on just two lines: before both selected blocks, or between them (and zero after both). Take nonzero integer displacements d,e perpendicular to the respective lines. Every exponential summand at t+id+je depends only on i or only on j, for i,j∈{0,1,2}. By the large-basepoint argument in the rank-three proof below, the nine resulting numerical values are distinct, since the active directions detect every nonzero displacement in the two coordinates. They form a forbidden 3×3 grid. The exponent of the single remaining term ranges over a finitely generated additive subsemigroup of ℕ, hence over all sufficiently large multiples of its gcd, plus a finite exception set. Every regular weak B₃ set is therefore a finite union of finite sets and tails of sequences C+D b^(hm) with fixed rational C,D and positive integer h; the assertion is a necessary form and does not assert that every union is weak.

## Stratified period components and numerical values

Use two classical language theorems. First, a context-free language of polynomial growth is bounded, so there exist fixed nonempty words w₁,…,wₘ with the canonical language L⊆w₁*⋯wₘ*. Second, the exponent tuples (e₁,…,eₘ) with w₁^e₁⋯wₘ^eₘ∈L are a finite union of stratified linear sets. To see why the letter-bounded version of the second theorem suffices, take the inverse image under the homomorphism sending a distinct letter aᵢ to wᵢ, intersect with a₁*⋯aₘ*, then apply the letter-bounded theorem. This requires no uniqueness of a word's decomposition into blocks.

References: M. Bridson and R. Gilman, *Context-free languages of sub-exponential growth*, Theorem 1, https://citeseerx.ist.psu.edu/document?doi=5e6253976c2ea094799028b33ae4ebc918841388&repid=rep1&type=pdf ; S. Ginsburg and E. Spanier, *Semigroups, Presburger formulas, and languages*, Lemma 2.1, https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf .

Fix one component e=e⁰+∑ₛ tₛpₛ (tₛ∈ℕ). A period pₛ has at most two nonzero positions. Two such pairs never interleave strictly. Write ℓᵢ=|wᵢ|, cᵢ=val(wᵢ)/(b^ℓᵢ−1), and Tᵢ=∑ⱼ≥ᵢ ℓⱼ eⱼ with Tₘ₊₁=0. The exact value of the component word telescopes:

    F(t)=∑ᵢ cᵢ(b^Tᵢ−b^Tᵢ₊₁)=∑ᵣ Cᵣ b^(r·t).

Here r ranges over the distinct suffix vectors rₛ=∑ⱼ≥ᵢ ℓⱼ pₛ,ⱼ, including possibly zero. The fixed component e⁰ has been absorbed in rational coefficients Cᵣ. Combine duplicate vectors and remove zero coefficients. Call the remaining vectors active. If their linear span has dimension at most two, two basis exponent values determine every active exponent value. For words of at most n digits, each such integer value is between 0 and n. The component has at most (n+1)² distinct numerical values of that length or shorter, regardless of the number of representations.

## Three noncrossing periods force a six-site trade in rank three

Suppose the active vectors have rank at least three. Take three parameter coordinates for which the restricted active vectors have rank three. On these coordinates every suffix vector comes from walking through at most six events, changing a single parameter's remaining weight at each event. Each label A,B,C occurs at most twice and the pairs are disjoint or nested. When several events occupy the same position, refine their ordering: close existing pairs from innermost to outermost, put singletons there as adjacent pairs, and open new pairs from outermost to innermost. For coincident intervals use opposite tie-breaking orders at their two endpoints. Old suffixes occur before or after the entire group. A missing second event of a singleton may be taken to have weight zero.

Up to renaming in first-appearance order the five patterns are tabulated below. Let v₀,…,v₅ be the remaining-weight vectors just before the six events; the final vector is 0. The table gives two subsets each spanning a space of dimension at most two and at most one remaining vector. Indices refer to these six vectors.

| Event word | First subset | Second subset | Remaining |
|---|---|---|---|
| AABBCC | 0,1 | 2,3,4,5 | none |
| AABCCB | 0,1 | 2,3,4,5 | none |
| ABBACC | 1,2,3 | 0,4,5 | none |
| ABBCCA | 0,1,5 | 3,4,5 | 2 |
| ABCCBA | 0,1,5 | 2,3,4 | none |

For the first two patterns the second subset has A-coordinate zero. For ABBACC the first subset has fixed A,C coordinates, while v₄,v₅ lie along the C-axis. In the last two rows v₀−v₁ is along the A-axis, as is v₅. In ABBCCA its second subset has B-coordinate zero. In ABCCBA the second subset has fixed A,B coordinates. These observations also allow zero weights.

Extend the two spans to rational planes H₁,H₂ in ℚ³. If necessary choose distinct planes: if both spans already force the same plane, use that plane, any second plane through a remaining vector, and a third plane as below. Through the intersection line of two distinct planes and the remaining vector there is a rational third plane H₃. When the remaining vector is already covered (or is absent), choose any third distinct plane through the line. All three may therefore be chosen distinct, sharing a line, and covering all vectors in the table. Their rational normal vectors are pairwise nonparallel in a space of dimension two. Rescale them to nonzero integer vectors d₁,d₂,d₃ with sum zero; no two are parallel. Extend them by zeros in the other parameter coordinates.

For each exponent r, at least one of r·d₁,r·d₂,r·d₃ vanishes; the two others are negatives. Consequently their three-element multiset is invariant under negation, and

    F(t+d₁)+F(t+d₂)+F(t+d₃)=F(t−d₁)+F(t−d₂)+F(t−d₃)

whenever the six parameter tuples are nonnegative. They can be chosen to give six distinct integer values. Indeed, choose a positive integer vector w on which all distinct active exponent vectors have different dot products (avoid finitely many proper rational hyperplanes). For any different z,z′ among ±d₁,±d₂,±d₃, some active r has r·(z−z′)≠0 by the rank-three restriction. In F(Tw+z)−F(Tw+z′), the differing term of largest r·w therefore dominates all the others for sufficiently large integer T; its coefficient is a nonzero rational number. A single sufficiently large T works for all fifteen pairs and makes every parameter nonnegative. This contradicts weak B₃, proves that each component has rank at most two, and gives the claimed cumulative bound after summing over the finite union.

## A context-free ordinary B₃ set of maximal growth

In base b≥4 take all canonical words

    1 0^(8i) 1 0^(12j) 1 0^(4j) 1 0^(4i),     i,j≥0.

A grammar is S→1T, T→0⁸T0⁴ | 1U1, U→0¹²U0⁴ | 1. Its numerical values have ones at exponents 4(3i+4j)+3, 4(i+4j)+2, 4(i+j)+1, 4i. The residue modulo four distinguishes the four positions, including when i=0 or j=0. Their length is 12i+16j+4, so there are Θ(n²) distinct integers of length at most n.

Three such numbers add without carries. Equal triple sums match the multisets of each of the four linear measurements of (i,j), along the four projectively distinct directions (3,4),(1,4),(1,1),(1,0). To recover the multiset of three pairs, form ∏ₖ(T−iₖX−jₖY). Its coefficient at T^(3−s) is a binary homogeneous form of degree s≤3. Equality of each of the four projected multisets forces equality of that coefficient at four projectively distinct rational points, hence identically. Uniqueness of the monic linear factors recovers the parameter multiset with multiplicity. This proves ordinary B₃. For radix 2 or 3, encode each digit in radix b² by two radix-b digits and strip the one fixed initial leading zero; the language stays context-free, the integer values stay the same and the matching exponent two holds.

## Effective recognition of the Sidon property

Given a context-free grammar of canonical radix-b words, one can decide whether the represented set is six-distinct weak B₃, and also whether it is ordinary B₃. Decide boundedness first and obtain bounding words in the bounded case by the Ginsburg–Spanier algorithm (Theorem 3 of Bridson–Gilman above). An unbounded language already fails weak B₃ by the finite grammar count and boundedness theorem. For the bounded case, the exponent set E of the inverse letter coding intersected with the ordered-letter expression is effectively semilinear by the effective Parikh theorem. The possible six tuples of exponents realizing a forbidden equality are also effectively semilinear *before* the six restrictions E are imposed. To compute them, run six finite automata that generate the bounding expressions, with separately marked transitions for every completed repeated block on each tape. Include any number of padding zeros on each tape before its canonical word. Synchronize the symbols with a finite automaton testing three-sum equality and the required distinctness condition. Such an automaton uses finite carries read in the low-digit direction and language reversal in the other direction; ordinary B₃ asks that the two triples differ under every permutation, while weak B₃ asks that all six words be pairwise different in numerical value. A synchronized tuple has equal padded lengths, so comparison of padded words suffices for equality. The transition language of this finite product is regular. Its effective Parikh image, mapped linearly to the six exponent tuples by the block-completion marks, is precisely the desired semilinear relation. Intersect with E in each of the six exponent slots and decide emptiness in Presburger arithmetic. Ambiguous block decompositions may be retained because E is the complete inverse image. If the property fails, ordinary enumeration of finite grammar derivations eventually outputs a collision. This procedure includes no test on arbitrary integer sequences.

This is an exact conditional result for families recognized by context-free grammars. The unrestricted upstream statement remains open here.
