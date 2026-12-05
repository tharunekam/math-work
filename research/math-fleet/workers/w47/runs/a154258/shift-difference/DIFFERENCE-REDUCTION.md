# Finite reduction for all bounded Fibonacci-square shift differences

W47 A154258 supporting research, 2026-12-05. Base ec6028824e7cb586cc95ef2d4a9291181c01428b; generation 3. Root remains open. The following proof is mathematical, not yet a pinned Lean verdict.

Write U(s,t)=F_s+F_t^2 for s,t>=2. A shift is eligible if either Fibonacci value is odd. Let S be the eligible shift set and D the positive difference set of S.

**Theorem.** For any integer H>=1 let K be the largest k>=6 with F_(k-4)<=H. Every positive difference <=H of eligible shifts already occurs between eligible shifts in the rectangle 2<=s<=2K, 2<=t<=K. Consequently D has zero density: |D intersect [1,H]|=O(log^4(2H)).

**Near-collision lemma.** Let t>u>=2, t>=7, s,b>=2 and d=U(s,t)-U(b,u), |d|<B=F_(t-4). The only possibilities are:
* d=0 and (s,b,u)=(2t-1,2t,t-2) or (2t-3,2t-1,t-2);
* d=F_s>0, b=2t-2, u=t-2.

Proof. Write A=F_t^2-F_u^2. The identity F_t^2-F_(t-1)^2=F_(2t-3)+F_(t-1)F_(t-4) implies A-d>F_(2t-3)>0, hence b>s and b>=2t-2. Since F_b-F_s>=F_(b-2) and F_(2t-1)=F_t^2+F_(t-1)^2>F_t^2+B, b<=2t.

If b=2t and s<=2t-2 then F_b-F_s>=F_(2t-1)>A+B, impossible. Thus s=2t-1, and d=F_(t-2)^2-F_u^2. The adjacent square gaps at index t-2 are at least B: the lower is F_(t-4)(F_(t-2)+F_(t-3)) and the upper is larger. Thus u=t-2 and d=0.

If b=2t-1 put W=F_(t-1)^2+F_u^2. W-F_(2t-4)>=F_(t-3)^2>=B and F_(2t-2)-W>=F_(t-1)F_(t-4)>=B by the addition identities. Since F_s=W+d, strict near-ness forces s=2t-3. Again d=F_(t-2)^2-F_u^2, hence u=t-2, d=0.

If b=2t-2, then d=F_s+F_(t-2)^2-F_u^2. If u<=t-3, the lower square gap gives d>B. If u=t-2 the formula gives d=F_s. Otherwise u=t-1. Put W=F_(t-1)^2-F_(t-2)^2. The identities W-F_(2t-5)=F_(t-2)F_(t-5)>=B and F_(2t-4)-W=F_(t-2)^2-F_(t-3)^2>=B exclude every Fibonacci value within strict distance B of W. The displayed identities follow from doubling/addition and the recurrence.

**Finite reduction.** If the square indices agree, replace their common index by 2 (odd Fibonacci), preserving the distance and eligibility. Otherwise orient t>u. If t>K, the near lemma applies since F_(t-4)>H, and the nonzero distance is F_s. Realize this as F_(s+2)-F_(s+1), with common squared index 2. All remaining square indices are <=K. If the linear indices agree replace their common value by F_2, preserving eligibility. Otherwise with m the larger linear index,
F_(m-2)<=|F_s-F_b|<=F_K^2+H<F_K^2+F_(K-1)^2=F_(2K-1),
since H<F_(K-3). Thus m<=2K. The reverse inclusion is immediate. There are at most (2K-1)(K-1) shifts and K=O(log(2H)) by Binet.

For fixed d>0 infinitely many distinct pairs of eligible shifts at that distance exist iff d is a positive difference of two Fibonacci values or of two squared Fibonacci values (indices>=2). Sufficiency: vary the common other coordinate among odd Fibonacci values. Necessity: the near lemma makes all large unequal square-index pairs into Fibonacci differences; equal square or equal linear indices are the two listed families. Otherwise the actual pairs, not only representative differences, are in the finite rectangle.

**Pointwise prime packing.** Let P(n) be the actual set of eligible odd prime witnesses at n. For d outside D, P(n) and P(n+d) are disjoint for every n. Exact enumeration with H=98 gives K=15 and 337 eligible distinct shifts. The positive differences <=98 are exactly 1 through 97. Thus 98 is the minimum positive distance at which no two eligible shifts can differ, and no prime can witness both n and n+98, without any bound on n.

If none of d,2d,...,(m-1)d belong to D, all m witness sets on n,n+d,...,n+(m-1)d are pairwise disjoint. The exact least steps and least even steps found are:
| m | least step | least even |
|---:|---:|---:|
|2|98|98|
|3|281|320|
|4|638|638|
|5|653|852|
|10|653|1488|
|20|1807|1994|
|50|2366|2366|
|100|4650|4650|
|200|4650|4650|
|500|8135|10262|

In particular every 200-input block with step 4650 and every 500-input block with step 10262 has mutually disjoint prime-witness sets and the same input parity throughout. If any such block has fewer distinct prime residuals in its union than the block length, at least one input is a counterexample. No such block has been found. This is an exact new counterexample criterion; disjointness alone does not force any witness to exist.

For every fixed m arbitrarily large valid even steps exist: among d<=X at most (m-1)|D intersect [1,(m-1)X]|=O_m(log^4 X) are forbidden. In any interval of H consecutive input offsets, the graph joining differences in D has maximum degree at most 2|D intersect [1,H]|. Greedy selection gives at least ceil(H/(1+2|D intersect [1,H]|)) mutually disjoint witness sets.

**Audit.** A local exact Python replay compared all near pairs on square rows through 100 (982723 row/index comparisons, 4653 near pairs, 188 equal, 4465 nonzero) and independently compared each finite rectangle's D against a grid extended by 20 square indices and 40 linear indices. All checks passed; results and reproducer follow. This is not a kernel proof or a universal prime-existence conclusion.
