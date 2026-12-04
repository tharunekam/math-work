# Scope of the freedom lemma in the archived Schipperus TeX

**Source reviewed.** The freely accessible TeX manuscript of *Countable partition ordinals* at [the Jech archive](https://users.math.cas.cz/~jech/library/schipperus/countable.tex), SHA-256 `04d1b69bede6ef90371b007fa476e47da6c2e09a71b00639e2694a499ce7843f`, section “Negative Results.” Its definition and lemma are at lines 2172–2192; the argument about a largest prefix depth and the ordinal sum is at lines 2194–2214. The published article is [DOI 10.1016/j.apal.2009.12.007](https://doi.org/10.1016/j.apal.2009.12.007). This audit concerns the specified archived text. I have not compared the corresponding statement in the final journal version or any later correction.

The archived definition says that a family of finite strictly increasing words has one degree of freedom if at some common prefix its possible next symbols contain a subset of the full alphabet order type. Two degrees require, at one such split, a full order type of next symbols each of whose suffix families has one degree. The archived lemma assumes only that the word family, in lexicographic order, has order type at least the alphabet order type to the power of the requested finite degree.

## Fixed word length: the ordinal sum can attain the purported strict upper bound

Take the countable ordinal α = ω^ω. Because ω·α = α, every first coordinate g < α has a unique representation g = ω·i + n, with i < α and n < ω. In the increasing two-letter words over α, take exactly the pairs (g,t) satisfying

\[
 g+1\;\le t\;<\;(g+1)+\omega^n.
\]

Both endpoints stay below α by additive principality, so these are legitimate increasing words. The fiber at g has order type ω^n, strictly below α. Nevertheless the lexicographic type of the whole family is exactly

\[
  \sum_{i<\alpha}\sum_{n<\omega}\omega^n
  = \sum_{i<\alpha}\omega^\omega
  = \alpha\cdot\alpha
  = \alpha^2.
\]

Here the inner ordinal sum is the supremum of its finite partial sums. It equals ω^ω because those sums are cofinal in ω^ω and all are below it. Thus an α-indexed ordinal sum of terms strictly smaller than α can equal α². In particular the finite-multiple estimate invoked in the archived proof need not hold: for degree two, it would require each ω^n to be bounded by a natural number.

There cannot be two degrees of freedom for this word family. All words have length exactly two, so the only possible first splitting prefix is the empty word. Above each first symbol, the possible next symbols have order type strictly below α. An increasing image of a full α could not lie there. This argument does not depend on how a lexicographic convention orders words when one is a proper prefix of the other.

## Variable lengths: the proposed largest prefix depth need not exist

There is an even simpler issue unrelated to transfinite sums. Set α = ω and request one degree of freedom. For each n ≥ 0 take the word consisting of 2,4,…,2n followed by 2n+1. At n=0 this is the one-letter word (1). All words are strictly increasing. They form a prefix-free family. At the first differing letter the word with smaller n has the smaller odd terminal symbol, so the family in lexicographic order has type ω. Every node of its prefix tree has at most two possible next symbols. No prefix has a full ω of immediate possibilities. Moreover the prefix (2,4,…,2k) has a tail of type ω for every k; a largest qualifying prefix depth does not exist.

## No ordinal threshold can repair the unrestricted statement

One can replace the comb by a single prefix-free family of strictly increasing natural-number sequences whose lexicographic order contains a copy of every countable linear order, while every node still has at most three possible next symbols. For each finite binary word w, encode its bit at depth d by 3d for a left bit and 3d+2 for a right bit, and append the terminator 3|w|+1. Distinct codes are prefix-free: at the first possible termination, the middle digit differs from either continuation. All digits used at a later depth exceed every digit used at the preceding depth.

Associate w to the midpoint of its standard binary dyadic subinterval of (0,1). The left descendants of w have smaller midpoints and the right descendants larger ones, matching the order of the left digit, terminator, and right digit. At a first unequal bit the same left/right comparison applies. Conversely every dyadic rational strictly between 0 and 1 is the midpoint of a unique binary subinterval (write it with odd numerator and minimal power-of-two denominator). The code family is therefore order-isomorphic to these dyadic rationals, a countable dense order without endpoints.

To embed any countable linear order, enumerate its elements and insert each next image into the dyadic interval between its greatest already placed predecessor and least already placed successor, using 0 or 1 when the respective finite set is empty. The dyadic density supplies a new midpoint at each stage. The resulting subfamily is order-isomorphic to the original order. In particular, **for every countable ordinal θ** there is a well-ordered subfamily of `U(ω)` of order type θ, with no 1-freedom: restricting the code family cannot increase any prefix's number of legal immediate symbols beyond three. This excludes every repair that changes only the required total lexicographic order type, for unrestricted variable-length increasing words. The previous two-letter example additionally tests the manuscript's ordinal sum estimate with uniformly bounded length; the dense-code counterexample uses unbounded lengths.

## Consequence for formalization

Neither example contradicts the ordinal partition theorem or shows that the relevant tree representations from full copies lack freedom. They show that the unrestricted auxiliary statement in this particular TeX cannot be imported in that generality. A proof of the negative-region theorem needs a replacement extraction lemma for the actual image of the full tree-order copy, together with a proof that the image meets its extra hypotheses. Constructing a clique-free finite pattern is a separate obligation. Until that extraction and its application have been proved, this audit is not a proof or a refutation of Class E.
