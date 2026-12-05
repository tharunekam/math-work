# The sharp growth of context-free B₃ digit sets

Let b≥2 be fixed and let A⊆ℕ have a context-free language of canonical base-b expansions. If A is B₃, then

    |A∩[0,X]| = O_A((1+log X)²).

The earlier [sumset-circuit work](SumsetCircuits.md) obtained exponent three as an upper bound and constructed an example attaining exponent two. The five noncrossing cases below close that gap. The exponent two is optimal: the [explicit base-four grammar](DecomposableDigitCircuits.md) gives a B₃ set with (log₄ X)²/192+O(1+log X) elements. The sharpness holds in every fixed base b≥2 by using the same pattern first in base b²≥4 and expanding each base-b² digit to two base-b digits, trimming the single leading zero when needed. All arithmetic collisions below are equalities in the ordinary integers, with repeated summands permitted. The proof uses properties of a fixed grammar. The separate [finite chart bound](DecomposableDigitCircuits.md) is uniform in the grammar size.

## 1. An injective periodic description

The circuit argument gives polynomial growth in word length for the canonical language L. By Bridson–Gilman's boundedness theorem L is contained in a regular language R=w₁*⋯wₙ* with fixed, nonempty words wⱼ. R itself has polynomial word growth. A trim deterministic automaton for R has only simple directed cycles as its cyclic strongly connected components: two different internal outgoing digit edges at a state would give two distinct equal-length loop words and exponential growth.

Split the accepting paths of this automaton into finitely many templates by fixing the visited components, their entrance and exit states, all transitions between components, and the bounded partial traversals of their cycles. Each template reads a word

    u₀ v₁^(e₁) u₁ ⋯ vₖ^(eₖ) uₖ,

where only the nonnegative numbers of complete cycles eᵢ vary. Within a given template the exponent vector determines the digit word injectively: the word determines its unique deterministic path, which gives the complete cycle counts in the distinct components it visits. This avoids any issue from ambiguous bounded expressions.

For one template, the exponent vectors of words belonging to L form a finite union of linear sets with stratified periods. To see this, take the inverse image of L under the finite-state transduction that sends the letter-bounded string a₁^e₁⋯aₖ^eₖ to the displayed template word, inserting its fixed separators. Context-free languages are closed under this inverse rational transduction. Apply the Ginsburg–Spanier theorem to the resulting letter-bounded context-free language. Within each linear set every period has at most two nonzero entries, and two supports do not interlace in a strict order i<j<k<l.

These are the only language-structure results used here. [M. Bridson and R. Gilman, *Context-Free Languages of Sub-Exponential Growth*](https://people.maths.ox.ac.uk/bridson/papers/CFpoly/). [S. Ginsburg and E. Spanier, *Semigroups, Presburger formulas, and languages*, Lemma 2.1](https://doi.org/10.2140/pjm.1966.16.285).

## 2. Three independent periods would give a collision

Suppose a linear component has three linearly independent period vectors. Freeze all its other period parameters at zero. Write x,y,z≥0 for these three free parameters. The associated digit words are different for different (x,y,z), by independence and the injectivity of the template.

The value of each word is a fixed rational linear combination of terms b^(ℓ(x,y,z)), including constants. The linear parts of these affine forms are precisely among the cumulative vectors obtained by traversing the repeated blocks from right to left, adding the three period entries in that block multiplied by the length of its repeated word. To verify this representation, a fixed digit block v followed by s digits contributes val(v)bˢ; a repeated block vᵉ contributes val(v)(b^(|v|e)−1)bˢ/(b^|v|−1). Fixed pieces of the template affect only constant coefficients and affine offsets.

Each coordinate of the cumulative vector rises at most twice. If it has one nonzero increment, split that increment into two positive rational halves at the same position. Split simultaneous increments at shared endpoints to give three noncrossing matched pairs. Explicitly, at one position first close nondegenerate intervals from innermost to outermost, then place the doubled singleton intervals, then open new intervals from outermost to innermost. Identical nondegenerate supports can be opened in any fixed order and closed in reverse. Strict non-interlacing guarantees no crossings between distinct positions. This refinement may introduce additional intermediate directions. The actual directions form a subset of the refined ones, so matching all six refined projections suffices. Up to relabeling the following five itineraries are exhaustive.

| Itinerary | Positions in the first plane | Positions in the second plane |
|---|---|---|
| AABBCC | 1,2,3 | 4,5,6 |
| AABCCB | 3,4,5 | 1,2,6 |
| ABBACC | 1,2,3 | 4,5,6 |
| ABCCBA | 2,3,4 | 1,5,6 |

The vectors are the successive cumulative vectors *after* the six positive steps. In every listed triple they span a vector space of dimension at most two, for arbitrary positive step lengths. For example, in ABCCBA the middle three have fixed first and second coordinates and vary only in C. The complementary vectors comprise a multiple of the A axis and two vectors differing only in A. The other cases follow directly by reading their indicated triples.

Choose nonzero rational vectors u,v orthogonal to the first and second planes, respectively. The true directions span dimension three because the three independent period vectors remain independent after weighting each block coordinate by its nonzero length and taking successive differences. The normals may therefore be chosen nonparallel. The two distinct parameter pairs {0,u+v} and {u,v} have equal projection multisets in every indicated direction. Scale to make all parameters integral, then translate both pairs by one common vector so that all parameters are nonnegative. The template-value formula gives equal sums of two distinct unordered pairs of word values. This contradicts Sidon, which follows from B₃.

The fifth itinerary, ABBCCA, uses the third summand. Write its six successive projections of (x,y,z) as

    ax, ax+b₁y, ax+By, ax+By+c₁z, ax+By+Tz, ax+By+Tz+αx,

where all steps are positive and B=b₁+b₂, T=c₁+c₂. Choose three distinct rational z₀,z₁,z₂ with indices modulo three. Put xᵢ=(T/α)z_(i+1), and choose yᵢ so that axᵢ+Byᵢ=0. Compare these triples of parameter points:

    Xᵢ=(xᵢ,yᵢ,zᵢ),       Yᵢ=(xᵢ,yᵢ,z_(i−1)).

The first three projection multisets agree termwise. The fourth and fifth just permute the z coordinates. The last projections on X are T(z_(i+1)+zᵢ), and on Y they are T(z_(i+1)+z_(i−1)); both lists run over the three pair sums with distinct indices. The parameter triples are different because x₀,x₁,x₂ are distinct. As before, a common scaling and translation gives valid nonnegative integer parameters and preserves all the projection-multiset equalities. The resulting unequal triples of digit words have equal sums. This contradicts B₃.

Every linear component thus has rational period rank at most two. In a template of total length at most L, every exponent eᵢ is at most L. Choose at most two coordinate projections injective on the affine period span of each component. It contributes O((1+L)²) tuples. The finite union over all components and templates proves the claimed theorem.

## 3. The contrast with ordinary Sidon sets is sharp

The cubic-log chart bound for Sidon languages is attained. In base three use six unit digits. Their exponents are 6 times the following six linear forms, plus the residues 0,1,2,3,4,5 respectively:

    x, x+y, x+2y, x+2y+z, x+2y+2z, 2x+2y+2z.

The resulting canonical words have an outer pair of zero runs of length 6x, and within it two successive pairs of equal zero runs of lengths 6z and 6y. A context-free grammar matches the outside x pair and generates the z pair and y pair separately. The length equals 6+12(x+y+z), giving Θ((log X)³) words.

On adding two such numbers there is no carry, so all six projection-pair multisets are recovered. If one input point differs from both points of a competing pair, each one of the six projection direction vectors must be orthogonal to one of the two nonzero differences. The six vectors cannot lie in two planes through zero. Their only linearly dependent triples have index sets {1,2,3}, {1,5,6}, {3,4,5}, as direct 3×3 determinants show. No two are disjoint and no four lie in one plane. Thus the competing pair must contain the first point. Cancel it and use the spanning projections to identify the other. This gives a Sidon language attaining cubic-log growth. The exceptional ABBCCA triple construction above explains its failure to be B₃.

The [finite algebra verifier](verify_context_free_b3.js) confirms both projection switches for all 3,645 choices of a noncrossing template and endpoint weights in {1,2,3}. It independently checks all 171,700 triples on a 10×10 box of the quadratic-log B₃ example. The general arguments on this page apply to arbitrary positive rational endpoint weights. [Finite verification receipt](receipts/context-free-b3-projections.json).

## Counting the possible growth rates

The same finite stratified decomposition shows that an infinite context-free B₃ set has growth order either Θ(log X) or Θ((log X)²). Indeed if a component has period rank r, choose r independent nonzero periods. Varying each of their parameters between 0 and a sufficiently small constant times the digit-length cutoff gives Ω(Lʳ) distinct template words of length at most L. The matching O(Lʳ) count follows from the injective projection to r exponent coordinates. Taking the maximum component rank gives the asserted dichotomy. Finite languages have rank zero. For fixed context-free Sidon sets the same reasoning and the cubic-log bound allow ranks one, two and three; the one-parameter power example and the two constructions above realize all three.
