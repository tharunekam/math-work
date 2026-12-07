# Sharp quadratic digit growth for context-free ordinary B₃ sets

Let a fixed context-free language consist of canonical positive base-k numerals, k≥2. Suppose its represented integers form an ordinary B₃ set, with repetitions allowed in a sum. Up to J digits, the language contains O_L((J+1)²) words. There is a fixed context-free language with Θ(J²) words and the ordinary B₃ property. Thus the exponent 2 is sharp. For ordinary B_h, h≥6, the corresponding sharp exponent is 1. The constants in these structural bounds may depend on the entire fixed grammar. The earlier explicit finite-horizon bounds in ContextFreeDigitBounds.md have a different uniformity.

## Reduction to exponential functions on nonnegative integer parameters

The elementary substitution proof in ContextFreeDigitBounds.md gives polynomial growth even for Sidon sets. The Bridson–Gilman boundedness theorem now places the language inside w₁*⋯wₛ* for fixed nonempty words. Introduce distinct letters a_i, take the inverse homomorphism a_i↦w_i, and intersect with a₁*⋯aₛ*. This is a context-free language. Ginsburg–Spanier Theorem 2.1 expresses its exponent set as a finite union of sets e⁰+Σ_j z_j p_j, z_j nonnegative integers, whose periods p_j in each component are stratified. Each period has at most two nonzero coordinates. Two periods with support at two coordinates do not have strictly interlacing endpoints. The parameterization can be highly redundant.

Fix one component with d period parameters. The numerical value of the corresponding numeral equals

    f(z)=Σ_{v∈V} c_v k^{v·z}

with rational nonzero c_v and distinct nonnegative integer vectors v. To see this, the contribution of block w_i^{e_i} is its repeated value times k raised to the suffix length following that block. The repeated value is val(w_i)(k^{|w_i|e_i}−1)/(k^{|w_i|}−1), including exponent zero. Absorb constant factors from e⁰, merge equal exponent vectors and discard zero coefficients. The possible directions v are thus selected from the variable parts of all suffix lengths at block boundaries. List them in order from least to most significant; they are successive cumulative sums of coordinate increments (|w_i|(p_j)_i)_j, starting at zero.

Write R for their rational linear rank. A represented word of length at most J has v·z between 0 and J for each retained v. Select R independent v's. Their values determine all v·z and hence f(z), so this component supplies at most (J+1)^R distinct represented integers of length at most J. This step requires no injectivity of either exponent vectors or parameter values.

## Producing actual collisions from projected multisets

Select r parameter coordinates on which the active directions have rank r. For two finite, disjoint, equally sized collections of shifts H⁺,H⁻ in Z^r, suppose for every active restricted v the multisets of v·h on the two sides agree. Extend the shifts by zeros on the remaining coordinates. For every sufficiently positive z this gives an exact same-size integer sum equality between f(z+h) over the two collections.

We must ensure the numeric sites are distinct. For distinct shifts h,h', rank r gives an active v with v·h≠v·h'. Then f(z+h)−f(z+h') is an exponential sum with at least one nonzero coefficient at a retained full vector v. Choose a positive integer vector D for which v·D are distinct over all full V; the finitely many proper hyperplanes to avoid cannot cover the positive integer lattice. For example use (1,M,…,M^{d−1}) for sufficiently large M. At z=tD as t grows, the nonzero term with largest v·D dominates. Simultaneously all f(tD+h) are distinct for large t, with every input coordinate nonnegative. Distinct completions are in the original component. A trade of size at most h contradicts B_h, by padding both sides with the same site when necessary.

## Three parameters admit a trade of size at most three

If R≥3, choose three period coordinates of full rank. View their contributions to suffix lengths in the order in which blocks are read from the right. They give three noncrossing pairs of steps along the three coordinate axes, of arbitrary positive rational sizes. When endpoints coincide, close earlier intervals before opening later ones, closing inner intervals first and opening outer intervals first. Reverse the opening order when closing intervals with identical endpoints. Insert a singleton period as two adjacent positive half-steps. This produces a noncrossing refinement containing all original boundary directions. A zero period is irrelevant and cannot be among three full-rank coordinates. Gaps between endpoints make no change. Thus the directions to test are a subset of the six nonzero cumulative vectors v₁,…,v₆ in one of five orders, upon renaming the axes by their first appearance.

| Step order | Two groups of cumulative vectors or a common projection |
| --- | --- |
| AABBCC | v₁ through v₄ lie in span(A,B). The final two span at most a plane. |
| ABBACC | The same first-four and final-two grouping applies. |
| AABCCB | v₃,v₄,v₅ lie in span(v₃,C). The remaining v₁,v₂,v₆ span at most a plane since v₁,v₂ are proportional. |
| ABCCBA | v₂,v₃,v₄ lie in span(v₂,C). The remaining v₁,v₅,v₆ lie in span(A,v₅). |
| ABBCCA | Restrict the parameter shifts to v₃ perpendicular. The restrictions of v₁,v₂ are proportional, as are those of v₄,v₅. The restriction of v₃ vanishes and v₆ contributes at most one more direction. |

In each of the first four cases the active directions are covered by two rational planes. Choose independent nonzero integral shifts u,w respectively perpendicular to the two planes. Independence is possible since the full restricted rank is three. The two pairs {0,u+w} and {u,w} have the same projection multiset on every direction in the cover. This supplies a genuine two-sum collision.

In the last case the shift plane W=v₃ perpendicular has dimension two. There are at most three nonzero lines of restricted linear forms on W, and their span has dimension two. For two lines use the preceding rectangle in W. For three, choose independent integral u,w in the kernels of the first two restricted forms so that u+w is in the kernel of the third. This is possible by rational rescaling since all three lines are distinct. The two triples

    {0, 2u+w, u+2w}    and    {u, w, 2u+2w}

are disjoint, and have equal projection multisets on every one of the three lines. Indeed the signed formal sum is (1−X^u)(1−X^w)(1−X^{u+w}); each projection annihilates one factor. The site separation argument gives a genuine ordinary three-sum collision. This excludes R≥3 in every component for a B₃ language.

The base-256 nested two-parameter example of ContextFreeDigitBounds.md has Θ(J²) distinct values and is B₃ by its four independently tagged projections. This proves sharpness. The same order of growth is attainable in **every fixed base k≥2**: replace each of the 256 symbols by a fixed t-digit block in base k, with k^t≥256 and symbol d represented by d's padded t-digit base-k expansion. Equivalently evaluate the tagged word in base k^t; the no-carry argument needs only k^t≥256. Remove the same fixed number of initial zeros in the encoding of its leading digit 1. Context-free languages are closed under homomorphism and fixed left quotient, and lengths change by a fixed factor plus a constant.

## Two parameters admit a trade of size at most six

If R≥2 select two period coordinates. There are at most four cumulative nonzero restricted directions, because each period has at most two steps. All rational forms on these coordinates span two dimensions. With up to three distinct nonzero lines use the rectangle or the displayed hexagon. For four lines start with the three-versus-three signed formal sum above and multiply it by (1−X^s), with nonzero s in the kernel of the fourth. Choose s to be a sufficiently large integer multiple of a fixed generator so its translate of the first six sites is disjoint from the original support. This gives disjoint six-point collections with the same projections on all four lines. It follows that B₆ or any higher B_h forces rank at most one. For sharpness in a specified base k choose the powers k^{mn}, n≥0, with k^m>h. Their base-k representations are regular, their sums of h terms are unique by base-k^m arithmetic, and there are Θ(J) such powers through J digits.

These are asymptotic restrictions on fixed context-free descriptions. The unrestricted problem includes sets whose digit languages do not have such descriptions. None of the class results establishes the original conjecture without this assumption.

## Literature

- Martin R. Bridson and Robert H. Gilman, *Context-free languages of sub-exponential growth*, Theorem 1 (boundedness consequence). https://citeseerx.ist.psu.edu/document?doi=5e6253976c2ea094799028b33ae4ebc918841388&repid=rep1&type=pdf
- Seymour Ginsburg and Edwin H. Spanier, *Semigroups, Presburger formulas, and languages*, Pacific J. Math. 16 (1966), 285–296, Theorem 2.1 (stratified periods, including coincident support endpoints). https://www.csa.iisc.ac.in/~deepakd/atc-common/ginsburg-spanier-PJM-1966.pdf
