# Conditional endpoint of the finite cap sum

Choose the same finite ensemble as in [ENSEMBLE.md](ENSEMBLE.md). Fix the singleton’s initial right half, give the sites −2N+1,…,−1 independent fair bits, and use the all-white continuation farther left. Let W(N) count white center observations through age N−1, S(N) sum the horizontal cap heights over these ages, and d(N) be the distance to the nearest black site at age N. The spatial conservation law gives S(N)=W(N)+d(N) for each assignment.

At any t≥1 write D(t) for the first strictly positive black site, w(t) for the indicator of a white center and G(t) for its consecutive white run starting at t. The singleton's right edge is black, so 1≤D(t)≤t. Every orbit with a finite D(t) satisfies **d(t)=min(D(t),G(t))**. Indeed, for 1≤h≤D(t) the positive sites through h−1 are white. A white centered radius h−1 produces h white observations. Conversely the cells at 0,−1,…,−h+1 are recovered in that order from those observations with the positive initial half held fixed. The all-white choices in those h cells produce that observation word and are its unique preimage.

Write L(t) for the leading black-run length from zero, R(t)=L(t)+x(t,L(t)+1), and p(j)=1−2^(−j). If the center is black then the sites 1,…,L−1 in the next row are white and the first positive black is exactly L+x(t,L+1). If the center is white and D=1, site 1 stays black. If the center is white and D>1, the first positive black moves one site left. Consequently R>0 exactly when w=0 or D=1. In those cases D(t+1)=R(t); otherwise D(t+1)=D(t)−1. The one-step identity is
```
(2w(t)−1)p(D(t)) = w(t)+p(D(t+1))−p(D(t))−p(R(t)).
```
The proof uses only p(0)=0 and 2p(j)=1+p(j−1) for j≥1.

For each fixed center history up to age N−1 inclusive, the positive half at age N is already known. Iterating the right-half evolution uses the fixed initial positive half and those center inputs. The next D(N) center observations depend triangularly on fresh, fair left-input bits indexed −N,…,−N−D(N)+1, all available in the specified finite ensemble. Thus, conditional on *every individual past*, the tail probability of d(N) is exactly 2^(−h) for 1≤h≤D(N) and zero otherwise. This gives
```
E[S(N) | center past through N−1] = W(N)+1−2^(−D(N)).
```
In particular, with B~Binomial(N−1,1/2), for every integer k one has
```
(1/2) Pr(B=k) ≤ Pr(B≤k)−Pr(S(N)≤k) ≤ max_j Pr(B=j).
```
The lower bound uses D≥1 and histories with W=k. For the upper bound sum 2^(−j−1)Pr(B=k−j) over j≥0. These statements include the specific conditioning event that the first N−1 negative initial bits are zero. Imposing *all* of the singleton's initial bits fixes the future too; the conjectured frequency for that deterministic orbit remains open.

The local trace argument uses Rule 30's published left permutativity, as in the sponsor's [Mixing.lean](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/equivalents/Rule30Equivalents/Mixing.lean). The cap statistic and strict-positive right distance are those in this folder. The new independent checker verifies all individual histories and all cutoffs for N=1,…,10, including chronological updates and the signed identity on actual physical rows. It checks 699,050 complete assignments partitioned into 1,023 nonempty history classes over these horizons. Run `node check-predictable.mjs`.
