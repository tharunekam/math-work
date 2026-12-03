# Two unary seed trees with unit internal 2-adic labels

## Exact scope and result

Work with the registered R47.H3 replay and the notation of the already
reviewed `r47-h3-ordinary/FOREST_CONSEQUENCES.md`. Fix **c=1**, an **even
integer a>=5**, and assume the two literal H3 orbit observations:
orbit(3)<D and orbit(a+1)=D, where u=2^a+1 and D=2^(a+1).

Assume additionally:

1. The seed 2^a+1 has exactly two distinct prime divisors.
2. Each tree of the successful-pivot forest is a unary chain: every
   nonleaf has exactly one child.
3. Every nonleaf p has t_p=v_2(p+1)=1.

Then
\[
\boxed{a=6,\qquad 2^a+1=5\cdot13,\qquad
\text{the two trees are }5\longrightarrow3
\text{ and }13\longrightarrow7.}
\]
Conversely the previously verified literal c=1,a=6 replay meets all these
conditions. Hence the restricted class has exactly this exponent and
forest. Its least bound B for “at most one distinct seed prime exceeds B”
is **B=5**.

The initial chain lengths are not bounded in the assumptions. The proof
classifies them and forces both heights to one. This is stronger within
this restricted class than finiteness for a preassigned bound on the
number of pivots. It does **not** classify branching trees, nonunit
nonleaf labels, more than two seed roots, general cores, or the full H3
class. There is no Lean or target-completion claim.

## 1. What successful replay already supplies

For c=1 all odd primes are external. Let S be the active pivots before
first arrival. The earlier balance and valuation identities give
\[
(2^a+1)\prod_{p\in S}(p+1)=2^{a+1}\prod_{p\in S}p,
\qquad
\mathbf1_{r\in S}=v_r(2^a+1)+\sum_{p\in S}v_r(p+1)
\tag{1}
\]
for every odd prime r. Thus the seed is squarefree, its prime divisors
are exactly the forest roots, each child occurs with multiplicity one,
and different trees have no prime label in common. In particular the
two-prime hypothesis means there are exactly two trees and the seed is
the product of their two roots; multiplicities have not been suppressed.

For each node, since the odd core is empty,
\[
p+1=2^{t_p}\prod_{q\text{ child of }p}q,
\qquad
\sum_{p\in S}t_p=a+1.
\tag{2}
\]
The normalized global product is
\[
G:=\prod_{p\in S}\frac p{p+1}
=\frac{2^a+1}{2^{a+1}}
=\frac12+2^{-(a+1)}.
\tag{3}
\]
These are consequences of the complete successful balance, not new
assumptions inferred from the weaker existing H2 cardinality inequality.

## 2. One chain, with no height bound

Index a chain from its leaf p_0 to its root p_h; its height h is the
number of edges. A leaf has
\[
p_0=2^t-1,\qquad t\ge2,
\]
because it is an odd prime. Every nonleaf has one child and label one,
so p_i+1=2p_(i-1). Induction, valid for every h>=0, gives
\[
p_i=2^i(2^t-2)+1,
\qquad
r=p_h=2^{h+t}-2^{h+1}+1.
\tag{4}
\]
The chain's total 2-adic budget is h+t. Cancellation along its edges
gives the exact normalized ratio
\[
G_{h,t}=\prod_{i=0}^h\frac{p_i}{p_i+1}
=\frac r{2^{h+t}}
=1-2^{1-t}+2^{-(h+t)}.
\tag{5}
\]

Both actual chains have h>=1. Indeed a seed prime r divides
(2^(a/2))^2+1. Thus -1 is a square modulo r, giving r=1 modulo 4.
An odd prime Mersenne leaf 2^t-1, t>=2, is 3 modulo 4. A seed root cannot
therefore be its own leaf. Equivalently its label v_2(r+1) is one.

## 3. One of the leaves is3, forcing its entire chain

If neither leaf were 3, both leaf parameters would satisfy t>=3. From
(5), each chain ratio is strictly greater than 3/4. Their product would
then be strictly greater than 9/16. But (3) and a>=5 imply
\[
G\le\frac12+\frac1{64}=\frac{33}{64}<\frac9{16}.
\tag{6}
\]
This is impossible. The slightly sharper even-a bound65/128 is not
needed. Hence one leaf is 3, so t=2 in that chain. Its first parent is 5.
A second parent would be 2*5-1=9, which is not prime. Since h>=1, the
chain is exactly5→3, with height one and budget 3. Disjointness from
(1) also prevents the other chain from sharing either of these labels.

## 4. The remaining balance is rigid

Write h>=1 and t>=2 for the other chain, and let r be its root. The two
budgets in (2) give
\[
a+1=3+h+t,\qquad a=h+t+2.
\tag{7}
\]
Squarefreeness and the two-root hypothesis give 2^a+1=5r. Substitute
(4) and (7):
\[
5(2^{h+t}-2^{h+1}+1)=2^{h+t+2}+1,
\]
or, equivalently,
\[
\boxed{2^{h+1}(2^{t-1}-5)=-4.}
\tag{8}
\]
Since h>=1, the positive power 2^(h+1) divides 4 and is at least 4.
Therefore h=1. Equation(8) now says 2^(t-1)=4, whence t=3. Its leaf is 7,
its root is 13, and (7) gives a=6. No bounded-height enumeration,
primality search or exponent scan enters this deduction.

## 5. Attainment, sharp restricted bound, and provenance

The already frozen single witness has numerator states
65→70→80→96→128, pivots13,7,5,3, and is stationary thereafter. Thus
orbit(3)=96<128 and orbit(7)=128. The two trees have budgets 4 and 3,
ratios 13/16 and 5/8, and total ratio 65/128, as required by(3).

Consequently B=5 works uniformly in this restricted class: only 13
exceeds 5. Any B<5 fails on this same witness because both 5 and 13 exceed
it. This sharp restricted bound is not the uniform B requested by the
unrestricted registered H3.

All inputs are in the same selected repository, `tharunekam/open-math-agents`.
The parent pin is main `0359fcdc807047ee0eda3b5c83418506e3ac8874`, registered
parent Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088`. The preceding
forest report, its manifest, and its literal one-witness result are bound
by this packet's manifest and compact checker. The checker only verifies
those hashes and the predetermined attained equalities and rational gap;
the universal classification is the ordinary proof above.

**Contribution disclosure:** root proposed the two-chain ratio argument,
the forced leaf3 and the final exponential balance. This agent challenged
the hypotheses, made the squarefree/root and edge-count accounting
explicit, and wrote this proof and bounded consistency check. Root's
derivation review is contributory. An independent noncontributor review
is requested from github_triage. No remote write, target claim or native
verification is part of this packet.
