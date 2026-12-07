# Polynomial B₃ growth with an exact half-overlap threshold

Every prescribed finite B₃ prefix extends to an infinite B₃ row A with all of the following properties.

* Its even and odd rank frequencies both converge to 1/2. Their cumulative count discrepancy stays bounded at every prefix.
* Every B₃ competitor X with lower relative rank overlap greater than 1/2 satisfies X⊆A.
* There are infinitely many B₃ competitors containing an omitted midpoint and retaining exactly one half of A in limiting relative rank density.
* A(X) ≳ X^(1/5) uniformly at all large heights.

There is also a version with the same exact threshold, positive upper cubic density limsup A(X)/X^(1/3)≥c₀>0, and the all-height lower bound A(X) ≳ X^(4/29). These two quantitative growth guarantees apply to their respective constructions. All statements allow repeated summands.

## An opposite-parity anchor

For n∉A there is at most one b∈A with n+b∈2A. Indeed any representation n=d+e−b is primitive, with b different from d,e. Two representations give d+e+b'=d'+e'+b, so B₃ forces b=b' and the unordered positive pair to agree. If a B₃ competitor X retained lower proportion strictly above one-half of a parity-balanced A, it would contain infinitely many A-sites of each parity: the other parity alone provides asymptotically only one-half. Thus for any n∈X outside A there would be a b∈X∩A of opposite parity such that c=n+b∉2A.

## A balanced greedy batch

Start with an old B₃ prefix F of rank N and height V. For a pair n,b as above already eligible in F require n≤V, b∈F, n∉F and c=n+b∉2F, with c odd. Use the pairs
```
x,     3x−c,       x>max(V,c).
```
Both new sites exceed the starting height and c. The lower and upper streams are separately increasing when x increases, and have opposite parity for every pair. Impose alternating parity on successive accepted x. Within any sorted prefix of this batch the lower stream and upper stream each contribute an initial segment of their own alternating list, so the aggregate discrepancy is ≤2. Every complete batch has discrepancy zero.

Only O((1+k)^5) scanned parameters can have been rejected by the time k sites have been accepted in the growing row, beyond parity restrictions. Overlaps with the k sites cost at most 2k choices. In a nontrivial triple equality after canceling common copies of the two formal new sites, let α and β be the remaining signed multiplicities of x and 3x−c. They do not both vanish by old uniqueness. If α+3β=0 they must be ±(3,−1), yielding 3x=(3x−c)+d+e and c=d+e among the old sites. This remains impossible throughout the batch because every intermediate new site exceeds c and c∉2F. In every other case α+3β≠0 and the equation determines x from at most five old sites and the fixed c. All earlier rejection equations still use sites of the final k-site prefix under consideration. To enforce the chosen parity scan candidates at distance two until each next acceptance; at most one additional integer is skipped per tested parameter plus one per parity switch. Consequently the first j accepted pairs have all endpoints at most
```
3 max(V,c)+C(1+N+2j)^5 .
```
This proof only requires greedy ordering of the x's; the y's may interleave them. For intermediate physical rank N+i, the first ceil(i/2) accepted pairs already provide enough bounded sites.

Any B₃ competitor containing n and b keeps at most one site of each pair: the identity 3x=(3x−c)+n+b compares distinct multisets, since x>max(V,c) exceeds n,b. Schedule every pair of nonnegative integer targets (n,b) infinitely often. When it is eligible, use c=n+b. If a scheduled pair is ineligible, perform a growth batch with c=2V+1, which is odd and above 2F. Append at least N² pairs each time. At successive endpoint ranks N'≥2N the bound is V'≤6V+3+C(1+N')⁵. Since 6/2⁵<1, normalization by (N')⁵ gives uniform control inductively, and the intermediate estimate supplies the same growth order throughout. An initial finite extension absorbs bounded small-rank choices.

If n∈X outside A for a competitor with lower overlap >1/2, the opposite-parity anchor above makes its scheduled pairs eventually eligible at arbitrarily late stages. In each such dominant batch it retains at most (N+j)/(N+2j)→1/2. This proves the required contradiction. Both parity classes in A are infinite. The midpoint construction in [DyadicMidpointCompetitors.md](DyadicMidpointCompetitors.md), using the opposite parity class above the two parents, therefore gives actual limiting overlap 1/2 for infinitely many missing midpoints. This proves sharpness for the polynomially growing row.

## Cubic peaks with programmed parity

For the version with cubic peaks, alternate the same forcing batch with the four-dimensional field reset in [FourLevelRobustDensity.md](FourLevelRobustDensity.md). At rank N normalized by V=O(N⁵), use exactly its P,B,D,C,H and replace its fresh integer by
```
z(t)=12D+4C(t³)+48D H(t)+χ(t),      χ(t)∈{0,1}.
```
Assign χ(t) alternately in the increasing order of H(t); all these labels are distinct because H(t) stores every coefficient of t. The low residue modulo 48D of a triple with k fresh sites is in [12kD,12(k+1)D), identifying k. The high block recovers the first two field moments; if all three sites are fresh, subtracting 36D and dividing the low residue by four with integer floor recovers the sum of their C(t³), since the three χ contributions total at most 3. All uniqueness arguments and the three partial-rank bounds of the field reset continue to hold, with at most an absolute constant in physical height. The final rank N' has height O((N')³). The choice of initial χ sign in each reset can decrease any nonzero preceding even-minus-odd discrepancy; each full odd-cardinality reset changes it by exactly ±1. With the forced pairs the global discrepancy therefore stays bounded. Subsequent forcing batches restore quintic normalization. This yields the stated absolute cubic peaks and the exponent 4/29 throughout, while the exact overlap proof is unchanged.
