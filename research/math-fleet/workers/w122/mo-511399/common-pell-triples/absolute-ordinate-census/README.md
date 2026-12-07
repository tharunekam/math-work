# Smallest possible largest ordinate for up to five marked inputs

For a primitive ordered triple \(0<a<b<c\), write \(y(x)>0\) for the integral square root of \((1+ax)(1+bx)(1+cx)\) at a marked positive integral input. The least possible maximum ordinate for two, three, four and five distinct positive marks is, respectively, 56, 455, 1326 and 250879. The unique primitive model attaining 56 is \((1,5,16)\), at \(x=2,3\). The unique model attaining each of the other three minima is \((1,2,53)\), taking initial segments of \(x=1,8,12,25,840\). Its ordinates are 18, 255, 455, 1326 and 250879. Ordinary normalization by the coefficient gcd carries an arbitrary positive integral triple to a primitive one and preserves the ordinates.

With every marked ordinate at most 1,000,000, exactly the published \((1,2,53)\) has five or more positive marked inputs, and exactly its listed five occur. This proves a six-input example must have largest ordinate greater than 1,000,000. The corresponding base-row difference in the reciprocal reduction is also larger than 1,000,000 since it is divisible by every ordinate.

## Enumeration

If \(ABC=y^2\) with \(1<A<B<C\), set \(x=\gcd(A-1,B-1,C-1)\). There is exactly one positive primitive ordered triple whose factors at one mark give these three integers, namely \((a,b,c)=((A-1)/x,(B-1)/x,(C-1)/x)\). Conversely every mark on a primitive ordered triple arises this way. This includes all possible coefficient sizes.

For each \(y\) in the stated interval the verifier generates the positive divisors of \(y^2\) from its prime factorization. It enumerates all \(A<B\) for which \(A\mid y^2,\ B\mid y^2/A,\ B<y^2/(AB)\). For a target quota \(m\), a largest input of a successful prefix is at least \(m\). For each qualifying \(x\) it squares back the trial integer root of the original product at each smaller positive input. If too few heights remain to reach \(m\), the loop terminates. Every successful prefix ends at some enumerated \(y\) because the product increases strictly on the positive integers. The short separate controls for \(m=2,3,4\) determine the global minima from exact first hits.

The total enumeration count of 444,509,448 strict factorizations has an independent multiplicative check. For \(y=\prod p^e>1\) the count is
\[
\frac{\prod\binom{2e+2}{2}-3\prod(2e+1)+3-3(\prod(e+1)-2)+2{\bf1}_{y\text{ is a cube}}}{6}.
\]
The first product counts ordered positive factorizations of \(y^2\). Inclusion–exclusion removes tuples with a unit coordinate. For one specified pair of equal coordinates there are \(\tau(y)-2\) possibilities with all coordinates at least two. The triple intersection consists of one point precisely when \(y\) is a cube. The six permutations of every remaining tuple are distinct.

Run `node verify-ordinate-census.mjs`. Integer products at or below \(\mathrm{1,000,000}^2\) are within the exact integer range of the arithmetic used. The direct perfect-square test multiplies its integer candidate back and compares exactly.


## Exact minimum of the reciprocal base-row difference

The [primitive normalization](../huff-progressions/stock/ReciprocalRightInverse.md) gives every prescribed list a least positive base-row difference \(D\). Every ordinate in the list divides \(D\). To certify a proposed global minimum \(D_0\), enumerate with maximal ordinate bounded by \(D_0\), and compute the exact primitive difference for each subset of the required size. Each subset appears once by choosing its largest input and then the remaining inputs from among the smaller verified marks of the same triple.

| Number of positive marks | Sharp minimum \(D\) | Unique primitive model | Inputs attaining the minimum | Subsets checked |
|---|---:|---|---|---:|
| 2 | 924 | \((1,2,23)\) | \(1,10\) | 100 |
| 3 | 39780 | \((1,2,53)\) | \(1,8,25\) | 87 |
| 4 | 278460 | \((1,2,53)\) | \(1,8,12,25\) | 15 |

Every five-mark pack has \(D>1000000\): the only eligible model through that ordinate bound has least difference 69859766340. Every six-mark pack has \(D>2000000\). Among six distinct divisors of \(D\), all except the largest are at most \(D/2\). If \(D\le 2000000\), the first five marks must therefore give the published five-input chart above, whose six-row primitive pack already has least difference greater than 2000000.
