# Uniform bad-partner bounds at every rank below the typical maximum

Let \(S\subset\mathbb N_{>0}\) contain one. Suppose every amount has a unique shortest multiset \(R(n)\), and let \(f(n)=|R(n)|\). Fix an integer \(q\ge1\) for which \(A_q=\{n:f(n)\le q\}\) contains no full infinite arithmetic progression of positive step. Upper Banach density zero suffices. For \(u<0\) or \(u\ge0\) with \(f(u)\ge q\), define
\[
 T_q(u)=\{s\in S:s+u\ge0,\ f(s+u)\le q\}.
\]
For positive integral \(X\ge2\), uniformly over these signed offsets,
\[
 |T_q(u)\cap[1,X]| < \lceil\log_2(X^2+2)\rceil^{\lceil\log_2(q+2)\rceil}.
\]
There is no assumption on the multiplicities of denomination differences.

## Why subset closure persists after a shift

For a finite set \(E\subset T_q(u)\), every nonempty subset \(J\) satisfies \(0\le u+\sum J\) and \(f(u+\sum J)\le q\). Nonnegativity follows already from any one element. At a first failing subset \(J\) of size at least two, appending each omitted member to a shortest representation for the remaining nonempty subset gives a representation of length at most \(q+1\). Failure means all such representations are equal to the unique optimum of length \(q+1\). This optimum contains every member of \(J\). Removing them gives a representation of \(u\) of length at most \(q-1\), impossible in either signed case.

A second closure principle accommodates a nonnegative base \(v\) of **any** rank. If \(f(v+\sum J)\le q\) holds for every subset \(J\subset E\) of size at most \(q+1\), then it holds for all subsets. Otherwise a least failing subset has size at least \(q+2\). As before, its rank equals \(q+1\) and its unique optimum would contain each of its at least \(q+2\) distinct members. This cardinality contradiction uses no information about \(f(v)\) beyond the included empty-subset test.

Suppose \(E\) contains \(q+2\) disjoint nonempty subsets of common positive total \(d\). For every \(J\subset E\) of size at most \(q+1\), at least one whole block is disjoint from \(J\). Adjoining that block at the original base gives \(f(u+d+\sum J)\le q\). This also handles \(J=\varnothing\); the block by itself is nonempty. The new base \(u+d\) is nonnegative even in the signed case. The second closure principle now proves the bound for every subset at that base. Repeat with exactly the same blocks to obtain \(u+nd\in A_q\) for every \(n\ge1\), a contradiction. Thus \(T_q(u)\) avoids such a family.

## How many labels force equal-sum blocks

Put \(L=\lceil\log_2(X^2+2)\rceil\) and \(k=\lceil\log_2(q+2)\rceil\). Any \(L^k\) distinct positive integers at most \(X\) provide \(2^k\) mutually disjoint nonempty subsets of a common positive total. Start with each label as one realization of a weight. At each of \(k\) rounds, group the current packets into batches of \(L\). A packet owns a disjoint part of the input and has \(r\) pairwise-disjoint realizations of its weight. All subset sums of the \(L\) packet weights lie between zero and \(X^2\), since representative realizations are subsets of the original distinct labels. Two of the \(2^L>X^2+1\) index subsets therefore have the same sum. Cancel their common indices. Positivity leaves two disjoint nonempty index subsets of the same weight. Within either index subset take the first realization in every packet, then the second in every packet, and so forth. These produce \(2r\) disjoint realizations of the new weight. The last round reaches \(r=2^k\ge q+2\). This proves the asserted bound and covers vacuous small values of \(X\).

The whole argument also works when only denominations divisible by \(p\) are tested and the exclusion is only for infinite progressions in the residue class of \(u\). Every block total is then divisible by \(p\).

## Consequences for the full bounded-rank profile

In the period-one branch, let \(H\) be the eventual maximum and assume \(H\ge2\). By the prior periodic profile all \(A_q\) for \(1\le q<H\) have zero upper Banach density. Set \(N(X)=|S\cap[1,X]|\) and \(k_H=\lceil\log_2(H+1)\rceil\). For any ordered word of \(h\le H\) denominations whose displayed representation is nonoptimal, choose its first nonoptimal prefix, of length \(r+1\) with \(1\le r<h\). Its initial \(r\) entries form an optimal word, and its next coin belongs to \(T_r(u)\), with \(u\) their total. Hence among words with all coins at most \(X\), at most \(O_H(N(X)^{h-1}\log^{k_H}(2X))\) are nonoptimal. This bound even allows repetitions; the set condition is applied to possible values of the failing next coin, independently of the initial word.

Take \(h=H\). At most \(H!HX\) ordered words are optimal since their totals are at most \(HX\). Therefore \(N(X)^H\ll_H X+N(X)^{H-1}\log^{k_H}(2X)\), implying \(N(X)=O_H(X^{1/H})\). The \(O_H(N(X)^{H-1})\) repeated-coordinate words, the \(O_H(N(X)^{H-1})\) totals of lower rank, and finitely many totals of greater rank do not affect the main term. Counting words by total now gives
\[
 \#\{(a_1,\ldots,a_H)\in S^H:\sum a_i\le X\}
  = H!X+O_H\bigl(X^{1-1/H}\log^{k_H}(2X)\bigr).
\]
Partial summation and the Laplace–Stieltjes form of Karamata's Tauberian theorem imply
\[
       N(X)\sim \frac{(H!)^{1/H}}{\Gamma(1+1/H)}X^{1/H}.
\]

For the arbitrary-period result apply this reasoning to the original ranks of payments entirely in \(p\)-divisible denominations, using scaled coin set \(D=\{s/p:s\in S,\ p\mid s\}\) and height \(H_0\ge2\) in residue zero. Along that class \(A_q\) excludes infinite progressions for \(q<H_0\), by the same profile theorem. The counting of nonoptimal pure words uses the actual original rank. In counting totals \(pn\) with \(n\le X\), a mixed optimum of size at most \(H_0\) uses at least one denomination from the fixed finite exceptional set, and so contributes to at most \(O((1+|D\cap[1,X]|)^{H_0-1})\) totals. All greater-rank totals in the zero class are in the finite initial exception. Thus the same quantitative word-count formula and the same scaled counting asymptotic hold with \(H_0,D\) in place of \(H,S\). This does not assume that the auxiliary scaled system has unique shortest representations.

These are implications of the bounded-rank hypotheses, not a proof that such a system has bounded denomination gaps. A remaining difficulty is to rule out a basis attaining the displayed critical growth constant together with the much stronger individual bad-partner and uniqueness properties.
