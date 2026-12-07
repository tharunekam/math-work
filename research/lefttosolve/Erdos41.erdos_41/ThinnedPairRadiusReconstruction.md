# The full finite radius game from randomly thinned, unmarked pair-sum observations

Let A be any n-site ordinary B₃ set of integers, S=A+A with double sites included, D its set of positive site differences. Retain each member of S independently with probability p to form T. There is one deterministic polynomial-time decoder, independent of the diameter, that with probability at least 1−δ recovers **the exact original A in absolute integer coordinates** whenever n≥32 and

    p²n ≥ 200,000 log(2n/δ).

In particular a retained fraction of order sqrt(log n/n) suffices with a large absolute constant. All dense-centre sets at every radius and all the minimax games of ZeroSumGameOnRadii.md are then determined simultaneously by the unmarked observations. No anchor, orientation, site count, retention probability or original extremal coordinate is an input to the decoder. This is an information and reconstruction theorem. Deciding whether the games themselves decay still requires the mathematical ingredient in the unrestricted question.

## Read every native gap by a threshold independent of p and n

Compute r_T(d)=|T∩(T−d)| at all positive observed differences. Retain exactly those d for which 4r_T(d)>3 max_s r_T(s). For the clean S, the sharp unsigned pair-codegree theorem gives r_S(d)=n on D, and r_S(d)≤(2n+1)/3 outside D.

Fix d with r_S(d)>0. The edges s,s+d on S form a disjoint union of paths, so they split into two matchings. Within each matching the retained-edge indicators are independent Bernoulli variables of mean p². Each matching has at most n edges. For its sum Y with mean μ, both signs of |λ|≤1 give E exp(λ(Y−μ))≤exp(μλ²), by e^λ−1−λ≤λ². Taking λ=±1/128 bounds each tail at p²n/64 by exp(−p²n/16384). Thus, except for probability ≤4 exp(−p²n/16384), the error |r_T(d)−p²r_S(d)| is at most p²n/32. There are at most n⁴ different positive differences in S, independent of its diameter. Shifts outside S−S have no observations. The displayed numerical assumption makes the probability that any of these bounds fails smaller than δ/2.

On this event, every native shift has score in [31p²n/32,33p²n/32] and all nonnative shifts have score at most p²((2n+1)/3+n/32). For n≥32 this last number is strictly below three quarters of the lower native cutoff. The ratio of the lower to upper native cutoff exceeds three quarters. Hence the observable rule returns exactly D. The same argument tolerates a further adversarial symmetric edit of at most p²n/1000 entries after thinning: every shift count changes by at most twice this allowance, including previously absent shifts, and the strict separation persists.

## Reconstruct a signed translate from an unmarked difference set

Join two integers x,y when |x−y|∈D. Every clique with at least three vertices lies in a unique signed translate of A, up to duplicate descriptions of the same translate. To see containment, fix a clique vertex z. Each neighbor x gives a uniquely represented nonzero signed secant x−z=a−b of A. If two such directed pairs (a,b),(c,d) are also joined, their difference is a nonzero secant e−f, so a+d+f=b+c+e. B₃ gives equality as three-multisets. Unless a=c or b=d, both a and d must come from the single e. If they both equal e, the right side still has only one e since b≠a and c≠d. Thus every pair of directed secants shares its head or its tail. In a family of distinct ordered pairs any pairwise shared-head-or-tail family entirely shares one head or one tail. This places the clique in a translate of A or a translate of −A.

Two distinct translates with the same orientation intersect in at most one point, by uniqueness of a directed difference. Opposite translates intersect at most twice, by uniqueness of an unordered pair sum including doubles. Consequently one triangle fixes its containing signed translate completely.

Form {0}∪D∪(−D). Choose a nonzero vertex d and any third vertex e different from 0,d and adjacent to both. Such an e exists since d comes from an n-site clique through zero. Keep exactly those points in the candidate set that coincide with, or are adjacent to, each of 0,d,e. This gives the whole signed translate C: each accepted point outside the triangle makes a clique of four and uses the same translate fixed by the triangle. Every point of that translate is among the candidate signed gaps and passes the tests. Only a finite list of O(n²) candidate integers is needed.

## Resolve orientation and translation in absolute coordinates

Distinct same-orientation translations of S intersect in at most n entries, by the clean peak bound. For every integer h,

    |S∩(h−S)| ≤ floor(3n/2).

Indeed each intersection element is one pair sum in a decomposition of h into four A sites. The distinct unordered four-multisets representing h have disjoint site supports; a shared site would cancel, contradicting B₃. A representation with four different sites contributes at most six pair sums. The corresponding bounds for multiplicity patterns 2+1+1, 2+2, 3+1 and 4 are respectively 4,3,2,1. Each is at most 3/2 times its number of different sites. Sum over the disjoint supports.

The factor 3/2 is sharp for all n=4k. Use k blocks of four deviations (a_i,b_i,c_i,−a_i−b_i−c_i), where the 3k independent coordinates are different powers of 9, and translate the whole set by a sufficiently large y. The result is B₃. In a triple collision each coefficient of a power has absolute size ≤6, so it must be zero successively modulo 9. Comparing the coordinates within a block shows that all four signed multiplicity differences in that block agree; a nonzero difference would require four entries on one side. Every block gives six distinct pair sums with complementary pair sums about 4y, for equality in the bound.

The thinned set has binom(n+1,2) independent candidate entries. Writing μ=p binom(n+1,2), the same exponential-moment estimate with λ=−1/4 gives P(|T|<μ/2)≤exp(−μ/16)<δ/2 under the stated hypothesis. In particular |T|>3n/2. Among all translates of C and −C, the only parent whose pair-sum support contains T is A. To find it, enumerate mappings of one observed sum to each pair sum of C and −C, retaining integral site translations and checking the remaining observed values. In the version with adversarial changes of at most p²n/1000 entries, enumerate mappings of *all* observed values and maximize support agreement. The true support contains at least |T_original|−p²n/1000 received entries; every wrong one contains at most 3n/2+p²n/1000. The same size event separates them. All steps use polynomially many operations in the observation size and input bit lengths.

Once the parent is recovered, membership in a radius-H dense-centre set can be counted directly. There is also an anchored two-window identity: for a known native displacement v−u, the original count in [y−H,y+H] is exactly the count of starting sums s∈[y+u−H,y+u+H] with both s and s+(v−u) in S, by the native adjacency law. This uses distant anchored windows; arbitrary local data around 2y can be spoofed as demonstrated in OriginPairPeakChartWindows.md.

## Finite decoder checks

checks/verify_thinned_pair_game.js reconstructs absolute positions of all 222 tested ordinary parents of size at least three in [0,12], checks the exact sharp reflected-overlap constructions at n=4,8,12,16,20, and runs 15 further independent deterministic-seed finite thinnings on ordinary no-carry moment-curve parents of sizes 17,31,53,73. The three-quarter rule and absolute decoder succeeded on 10 of 15 small samples. All five failures occurred at the gap-detection step outside the large-n probability guarantee, and none of the instances supplied a wrong absolute decoding after exact gap recovery. These finite tests do not approximate the asymptotic hypothesis. The numerical receipt is receipts/thinned-pair-game.json.
