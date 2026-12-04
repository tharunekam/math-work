# Global restrictions for the coin characterization

These are paper deductions, without a Lean certificate for the new results.
The checked earlier conditional classification says that a first nonbinary coin above
the largest initial binary denomination B=2^k implies f(n)≤k for every n.
The earlier periodic-rank, stabilization, and difference results credited below
are the December 3 w05 paper frontier. None of the assertions here exclude all
hypothetical bounded-rank, unbounded-gap systems.

## Density-one squarefree optima and balanced geodesic witnesses in every tail

Assume the bounded-rank branch and the w05 paper conclusions in
`archive/fresh/BOUNDED_RANK.md` and `RESIDUE_CONSTRAINTS.md`.
Let p be the stabilized tail gcd and h the typical rank on multiples of p.
There is a set B of ordinary asymptotic density one in the normalized
nonnegative integers such that, for n∈B, the unique optimum at pn consists
of exactly h distinct multiples of p. After specifying any finite cutoff,
the same property with every coin above the cutoff still has density one.
The following direct proof uses neither restricted-addition theorems nor
invariant means beyond the archived periodic-rank result.

Fix a cutoff M. The archived result supplies a normalized Banach-density-one
set of n for which the rank of pn is h and its optimum contains only
multiples of p. It can also be required to avoid all denominations ≤M.
Indeed deleting a specified small multiple from an optimum decreases rank
by exactly one, whereas the ranks at pn and its fixed shift by that
multiple are both h outside a Banach-zero set. Take the union of finitely
many exceptions.

Suppose a remaining optimum for pn has a repeated denomination a. Delete
exactly one occurrence. Write pw=pn−a. The other copy of a remains in
the multiset, which must be the unique optimum at pw and has length h−1.
For a given w there are at most h−1 choices of a, since a is a member
of that unique optimum. Each such choice specifies n=w+a/p. Thus the
number of repeated-optimum exceptions up to X is at most

    (h−1) |{0≤w≤X : f(pw)=h−1}| = o(X).

The rank-(h−1) set in this expression has upper Banach density zero by the
archived periodicity. This particular argument yields ordinary density
one for squarefreeness. Because w may be far to the left of n, a uniform
upper Banach estimate for the images does not follow.

Consequently for every integer d divisible by p and every threshold M
there are disjoint finite subsets U,V of S∩(M,∞) with

    |U|=|V|≤h,     sum U − sum V = d,

and U and V are both their respective sums' unique shortest multisets.
Indeed choose n and n+d/p simultaneously in the density-one set just
proved. Subtract the two distinct-coin optima and cancel their common
members. Equal cardinalities survive cancellation, and every submultiset
of an optimum is optimal. For d≠0 they are nonempty. This simultaneous
construction works on a density-one set of starting n for any prescribed
finite list of shifts. Conversely, when p does not divide d, sufficiently
distant tails cannot represent it. Ordinary multiset subtraction without
squarefreeness already followed from the archived typical-rank result.
The new point is that the full original h-term optima can simultaneously
be chosen squarefree; there is no need to shorten the two resulting sides
independently or to allow an unknown larger constant.

More generally, if X is a fixed finite list of rules, each assigning at
most K integers to a given multiset of at most h−1 coins, almost all these
normalized top optima are free of self-dependence in the following precise
sense: none of their coins a belongs to the output of any rule applied to
the remaining multiset. For any exceptional n delete that a. The value pw
of the remainder determines its unique optimum, hence all at most K|X|
possibilities for a. The same o(X) counting argument applies to normalized
multiples. Repetition is the rule that returns the support of the remainder.
This generalization concerns relations within a single optimal multiset;
the two distinct optima at n and n+d need not obey any comparable
cross-multiset counting bound.

The balanced geodesic witnesses do not force either side below h:
when the two optima are disjoint, there is nothing to cancel. A separate
argument would need to force lower-rank witnesses or a genuine rank
contradiction.

## Two-coin matching and uniform local sparsity

The earlier unbounded-gap difference lemma gives at most one pair
(x,x+a) of denominations for each denomination a.
Consequently, for a given a, there is at most one partner b∈S with a+b∈S.
Thus all unordered pairs whose sum is a denomination form a matching with
possible loops. Pairs whose sum is not a denomination are necessarily
their sum's unique two-coin optimum.

In an interval I=[x,x+L] with m denominations there are m(m+1)/2
unordered pairs with repetition. At most m of these belong to the
matching. All remaining pairs have different sums, each lying in
[2x,2x+2L]∩{n:f(n)≤2}. The previous periodicity and h≥3 results
give upper Banach density zero to this last rank layer, over all
residues. It follows uniformly in x that

    sup_x |S∩[x,x+L]| = o(sqrt L).

One can also partition S into two Sidon sets: assign different colors to
the two endpoints of each nonloop matched edge, and assign the remaining
coins arbitrarily. A same-color pair with unequal entries cannot sum to a
denomination. All collisions involving a non-denomination would be
equal-length shortest ties. Two same-color pairs of the other type must
both be loops, and equality 2a=2b already gives a=b. Repetitions are
included in this Sidon conclusion.

## A finite exchange counterexample even with the local Sidon restrictions

Through amount 14 use denominations {1,2,4,8,13}. Every positive difference
between members is distinct. Through 12 the usual binary optimum applies;
13 is a denomination and 14 has the sole shortest representation 13+1.
Growth holds through each displayed successor.
The squarefree geodesics I={4,8} and J={1,2,4} have |J|=|I|+1,
while I∪{1} and I∪{2} both fail to be shortest: their sums are 13
and 14. Thus the hereditary family of geodesics need not satisfy the
matroid augmentation axiom even with all finite difference constraints.
The extension S={1,2,4,8,13}∪[15,∞) has global growth and global unique
shortest representations. Its gaps are bounded and it has repeated
differences in the tail. This leaves any exchange argument using the
entire unbounded-gap hypothesis unresolved.

## Sharp gap bound through global rank two

Assume growth and global unique shortest representations with f≤2,
without any gap assumption. Then every next gap is at most three.
Positivity and existence of payment for 1 give the coin 1; growth forces
2. If 3 is a coin then 1+3=2+2 forces 4, and the two decompositions
using consecutive lower coins and 1,2 force the full consecutive tail.
If 3 is absent, growth forces 4. To pay 7 with at most two coins, some
coin must fall in [5,7]. Write A for the first such coin.

* A=5 gives 6=1+5=2+4 and then 7=1+6=2+5. Consecutive denominations
  continue by induction using 1 and 2.
* A=6 gives 8=2+6=4+4 and 10=2+8=4+6. Even denominations continue
  by induction using 2 and 4.
* A=7 gives 8=1+7=4+4 and 9=1+8=2+7, and then consecutive
  denominations continue.

Any two distinct two-coin representations force their sum to be a coin
by global uniqueness. This justifies each forcing step.
The example {1,2,4}∪[7,∞) has maximum gap three and maximum rank two.
It attains the bound. No general sharp bound for higher ranks follows.

## Bilateral completion and disjoint supports on generic additive cubes

Normalize target values by p as above and denote by F(n) the h-coin optimal
set of multiples at a typical pn, recording denominations in normalized
units. Choose n,m independently from {1,...,X}. For all but o(X²)
pairs, the following statements hold simultaneously.

* F(n), F(m), and F(n+m) exist, are squarefree, and are pairwise disjoint.
* Every U⊆F(n) is contained in a shortest h-coin set of the form
  U∪J with J⊆F(m) and |J|=h−|U|. The reverse statement holds for
  every subset of F(m) using elements of F(n).

For the first assertion, density one gives the rank and squarefreeness
requirements: every fiber of n+m has at most X pairs. For a fixed n
there are at most h coins a to consider in F(n). If a also belongs
to F(m), deletion forces f(p(m−a))=h−1. As m varies over its interval
this gives at most |{w≤2X:f(pw)=h−1}|=o(X) possibilities per a.
The same bound applies to occurrence in F(n+m), using w=n+m−a,
and symmetry handles F(m),F(n+m).

For the second assertion, fix n and let m vary. For all at most 2^h
choices of U⊆F(n), their normalized sums u lie between 0 and X.
Each translate m+u has rank h except o(X) possibilities for m,
uniformly in n and u, since all translated bad totals lie in [1,2X].
Apply the earlier squarefree augmentation lemma of
`archive/fresh/PARTNER_AUGMENTATION.md` with optimal U and added
set F(m). It produces the claimed completion. By symmetry the reverse
statement fails on only o(X²) pairs as well. No common completion map
or matroid exchange axiom is asserted.

More generally, for each fixed k, sample x_1,...,x_k independently in
{1,...,X}. With proportion 1−o(1) all nonempty subset-sum totals
n_I=Σ_(i∈I) x_i have squarefree h-coin optima, and those 2^k−1 sets
of coins are pairwise disjoint. Each target has at most X^(k−1)
preimages, so its density-one requirement follows. For two distinct
nonempty index sets I,J, orient them so that J contains an index i
outside I. Fix all variables except x_i. The set F(n_I), if defined,
is now fixed, and for each of its h coins a there are only o(X)
choices of x_i for which f(p(n_J−a))=h−1; use the complete rank
layer in [0,kX]. This proves disjointness. Bilateral completion of
subfaces holds for all disjoint nonempty index sets I,J simultaneously:
use one free coordinate outside I to bound exceptions to full rank at
n_J+sum U for every U⊆F(n_I), and use a coordinate outside J for
the reverse direction. Intersect the finitely many density-one conditions.

These conclusions give actual simultaneous hereditary constraints on
generic cubes in the full system, valid for any fixed dimension.
They impose neither quantitative control when the dimension grows with X
nor a forced overlap between two differently indexed full faces.
