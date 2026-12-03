# Classification of every unit-labelled unary seed forest

## Exact theorem and scope

Use the literal registered R47.H3 replay, its previously reviewed forest
consequences, and the same notation. Assume **c=1**, **even a>=5**,
orbit(3)<D and orbit(a+1)=D, where u=2^a+1 and D=2^(a+1).
Assume that every tree of the successful-pivot forest is a unary chain,
and that every nonleaf p has t_p=v_2(p+1)=1.

There is **no assumption on the number of seed primes, number of trees,
or chain heights**. Then necessarily

\[
 a=6,\qquad 2^a+1=5\cdot13,\qquad
 \text{the complete forest is }5\longrightarrow3
 \text{ and }13\longrightarrow7.
\]

Conversely the frozen literal replay for c=1,a=6 meets these hypotheses.
Thus the sharp bound for this entire restricted class is B=5.

This strengthens the preceding two-root classification by deriving the
two-root conclusion. It remains an ordinary conditional theorem. It
does not address branching, nonunit internal labels, general odd cores,
or the unrestricted registered H3, and makes no Lean or catalog-closure
claim. The even-a assumption is retained explicitly; no additional
parity result is needed here.

## 1. Exact successful-replay identities

The previously reviewed successful-replay valuation balance supplies a
finite forest with distinct odd-prime node labels. The seed is squarefree,
its prime divisors are exactly the roots, each child has multiplicity one,
and different trees have no node in common. Because c=1 there is no odd
core factor. With S the set of pivots before first arrival,

\[
 (2^a+1)\prod_{p\in S}(p+1)
   =2^{a+1}\prod_{p\in S}p,
 \qquad \sum_{p\in S}t_p=a+1.
\]

Consequently

\[
 G:=\prod_{p\in S}\frac p{p+1}
   =\frac12+2^{-(a+1)}\le\frac{33}{64}.
 \tag{1}
\]

These conclusions use the complete valuation balance, not the weaker
H2 cardinality inequality.

Consider one unary chain, indexed from its leaf p_0 to its root p_h.
The leaf is p_0=2^t-1 for an integer t>=2. Since this is prime, t is
prime: if t=uv with u,v>1, then 2^u-1 is a proper nontrivial divisor.
Thus t is either 2 or an odd prime. Distinct chains have distinct leaves,
so their leaf exponents t are distinct.

Every chain has h>=1. Each seed root r divides (2^(a/2))^2+1, so -1 is a
square modulo r and r is 1 modulo 4. An odd Mersenne leaf 2^t-1 is 3
modulo 4 and cannot itself be a seed root.

The unit internal labels give p_i+1=2p_(i-1). Hence, without any bound
on h,

\[
 p_i=2^i(2^t-2)+1,\qquad
 G_{h,t}:=\prod_{i=0}^h\frac{p_i}{p_i+1}
   =1-2^{1-t}+2^{-(h+t)}.
 \tag{2}
\]

In particular

\[
 1-2^{1-t}<G_{h,t}<1,\qquad
 G_{h,t}\le G_{1,t}.
 \tag{3}
\]

The total 2-adic budget of this chain is h+t.

## 2. A finite-product tail bound

For any finite family 0<=x_i<1,

\[
 \prod_i(1-x_i)\ge 1-\sum_i x_i.
 \tag{4}
\]

For completeness, adjoining x to a product bounded below by 1-s gives
(1-s)(1-x)=1-s-x+sx>=1-s-x when s>=0; multiplication preserves the
previous inequality because 1-x>=0. This proves (4) by induction.

For any finite set of distinct odd leaf exponents t>=m, where m is odd,
the sum of 2^(1-t) is strictly less than the full positive geometric tail

\[
 \sum_{j\ge0}2^{1-(m+2j)}=\frac43\,2^{1-m}.
 \tag{5}
\]

Using (3)--(5), the product of those chains' ratios is therefore strictly
greater than one minus this tail. The statement also holds for the empty
family, whose product is one. We deliberately overcount all odd exponents
in (5); we do not need to know which Mersenne numbers are prime.

## 3. The leaf 3 and its entire chain are forced

If no leaf were 3, all leaf exponents would be distinct odd integers at
least 3. Their geometric tail in (5) is 1/3. Thus G>2/3, contradicting
(1). A unique chain therefore has leaf 3.

Its first parent is 5. A second parent would be 9, which is composite.
Since h>=1, the chain is exactly 5->3. Its ratio is 5/8 and its budget
is 3. Uniqueness follows from the disjoint node labels in the forest.

## 4. The leaf 7 and its entire chain are forced

Suppose no other chain had leaf 7. All remaining leaf exponents would
then be distinct odd integers at least 5. Their tail is 1/12, so their
combined ratio would exceed 11/12. Equation (1) would then give

\[
 G>\frac58\frac{11}{12}=\frac{55}{96}
   >\frac{33}{64},
\]

a contradiction. Thus a unique chain has leaf 7. Its first parent is
13 and its next putative parent is 25, so this chain is exactly 13->7.
It has ratio 13/16 and budget 4.

The two forced chains together have ratio 65/128 and budget 7. Let R
denote the product of all remaining chains' ratios. Then

\[
 G=\frac{65}{128}R.
 \tag{6}
\]

## 5. Every possible additional chain is excluded

An additional chain cannot have leaf exponent 2 or 3, by distinctness.
It cannot have t=5 either: by (3) its ratio would be at most 61/64,
while all other chain ratios are less than one. Hence

\[
 G\le\frac{65}{128}\frac{61}{64}
   =\frac{3965}{8192}<\frac12,
\]

contradicting (1). This argument needs no classification of longer
chains starting at 31.

For t=7, the leaf would be 127 and its required first parent would be
253=11*23. This is composite, so such a chain cannot have h>=1.

Every remaining leaf exponent is consequently a distinct odd integer
at least 9. We may retain 9 in this bound even though it is not prime.
Its geometric tail is 1/192, so

\[
 R>\frac{191}{192},\qquad
 G>\frac{65}{128}\frac{191}{192}
   =\frac{12415}{24576}.
 \tag{7}
\]

Suppose at least one remaining chain existed. Its budget is positive,
so the complete budget is larger than 7. Since a is even and a+1 is the
complete budget, a>=8. (The available t>=9,h>=1 bounds are stronger than
needed.) Equation (1) would then imply

\[
 G\le\frac12+2^{-9}=\frac{257}{512}
   =\frac{12336}{24576}
   <\frac{12415}{24576},
\]

contradicting (7). There are no additional chains. The complete budget
is 3+4=7, hence a=6, proving the classification.

## 6. Attainment and the exact remaining problem

The already frozen witness has numerator states
65,70,80,96,128,128,128,128 and active pivots 13,7,5,3. It meets
orbit(3)=96<128 and orbit(7)=128 and has exactly the two classified
chains. Thus B=5 works and is sharp: both seed primes 5 and 13 exceed
every B<5.

This removes the number-of-roots assumption from the preceding ordinary
theorem. It neither bounds nor classifies the branching or nonunit-label
forests that remain possible in the literal H3 hypotheses. Those cases,
and general cores, remain the substantive missing implications.

All inputs belong to the selected repository `tharunekam/open-math-agents`.
The manifest binds the literal registered parent, prior forest report,
the earlier two-root theorem and its independent review, and the already
checked witness. No search of other repositories, exponent scan, native
compilation, target claim, or remote mutation is part of this packet.

**Contribution:** root derived this strengthening and wrote the proof.
The previous forest and two-root inputs retain their recorded authorship.
Root's own checks are contributory; a separate noncontributor review is
required before this result is recorded as independently reviewed.
