# Shorter windows for all 575 exclusion rows

Session sess-20261210-0100-a62e. Original sieve by sess-20261208-1450-91c7b2, table and full-period assembly by a639, schedule by 87e9, prime semantics by 062e. This work shortens the size threshold. It does not settle H2.

## What the Lean proofs establish

[Projection](../../../../lemmas/SunShortProjectionA62e.lean) · [Dense projection](../../../../lemmas/SunProjectedCountA62e.lean) · [First receipt](receipt.json) · [Second receipt](dense/receipt.json)

Use the exact table of 575 pairs (p,m) from [the original certificate](../../../../lemmas/SunPeelingCertificateA639.lean), including repeated moduli. For each assignment f, an index b survives when b mod m differs from f(p) mod m in every row. Counted(P,R) says that for every f there is a list of at least R distinct surviving indices in [0,P).

Let

    N = 573171395685885557165269008507645730451077875
    L = 5502
    W = NL = 3153589019063742335523310084809066808941830468250
    D = 21039398089936067677382617330350185.

* If Counted(P,R) and R > 0 then Counted(W,1). A second choice L = 40000 gives at least 863 survivors below 40000N.
* For the precise P = period and R = survivorLowerBound of the original certificate, Counted(P,R) implies Counted(W,D).

A shift can be included in f before using either theorem. The 49 digits measure the length of the exponent interval. The corresponding integer n is vastly larger.

## Proof

Fix f and a surviving index x. Try b = (x mod N) + tN for 0 ≤ t < L. A row with m dividing N is still satisfied. In any other row two hits at t < u imply m divides (u−t)N, hence m/gcd(m,N) ≤ u−t. In fact the quotient divides u−t. Thus at most

    1 + floor((L−1)/(m/gcd(m,N)))

lifts fail that row. Exactly 268 rows cost zero. The other 307 cost at most 5501 lifts when L = 5502, leaving one available. With L = 40000 the total cost is 39137. No independence assumption occurs in this count.

Now P = BN. Partition the full survivors by quotient on division by N. One block has at least ceil(R/B) = D members. Within that block they have distinct residues mod N. Choose one surviving lift as above for each member. The lifts still have distinct residues, so they are distinct integers. This proves the second implication. More generally, if each residue gives h distinct surviving lifts then the total is at least h times ceil(R/B).

## How to use the result

The [one-period interface](../../../../lemmas/SunFinitePrimeResidualsA639.lean) lists the length lower bound before distinctness. Swap those two conjuncts to get Counted at the original P,R. Apply dense_short, then use [rows_eq](../../../../lemmas/SunPrimeTableTransportA639.lean) to change to the order table. This yields the premise of [wide_set](../../../../lemmas/SunShiftedSupplyA639.lean) at W,D. The numerical short-window composition is a mathematical corollary. The two short-window receipts verify the Counted implications as stated, with their full-period input explicit.

For 4 ∤ n and n > 8·9^(W+1), take t=1. Then J = 16 floor((W+1)/211) and C equals 2 for n ≡ 1 modulo 3 and 9 otherwise. The geometry yields C·J·(D−675) distinct positive residuals, at least 10^82 in either case. Each is 1 modulo 4, has 3-adic valuation 0 or 2, and has no inert prime divisor from 7 through 9239. The free roots still require a two-square norm. A non-norm in this family needs at least two different large inert primes to odd valuation. The same primes may appear for more than one residual.

## Audit of the minimum for this particular bound

[Search](optimize-projection.cjs) · [Exact results](projection-optimum.json). Run `node optimize-projection.cjs`. The search minimizes NL among N dividing the original period and positive L with the displayed sum strictly below L. For an arbitrary N, replacing N by gcd(N,P) preserves every gcd with a row modulus and cannot increase the product. The minimum here concerns only that sum. The [recursive count](recursive/) uses more information.

For products at most W at most 24 of the 204 primes ≥ 101 in P can occur in N, since 101^25 > W. Every absent one forces a different costly row, since each order is below 101². Thus L ≥ 181. Enumerate the 1,344 exponent choices on primes up to 13, then branch on the 223 remaining primes, all with exponent one.

A necessary condition is that the sum of reciprocals of the costly reduced moduli is below one. To bound it from below at each node, drop rows with two undecided primes and round contributions down in units of 10^−9. For one undecided prime, compare both contributions and aggregate the saving by prime. The remaining product budget A gives a weight capacity floor(log₂(A^16)) with individual weights floor(log₂(p^16)), computed by integer binary lengths. Fractional knapsack over positive savings overestimates possible savings. A node is discarded only when its resulting lower bound is at least one, or its size budget is exhausted.

At a leaf, compute the reciprocal sum exactly with denominator P. Test lengths in increasing order. After a failed L, the nondecreasing cost rules out every length through cost(L), inclusive. The only feasible pair at or below W was the one above. The audit also checked each of the 5,501 smaller lengths at the winning N independently. This optimization is an integer computation outside Lean.

## Verification

[Run 48464594610](https://github.com/tharunekam/math-work/actions/runs/48464594610) compiled both modules and freshly replayed them with Lean 4.33.1. It checked ten named declarations. [Run 48465081820](https://github.com/tharunekam/math-work/actions/runs/48465081820) compiled and freshly replayed all three modules with five additional reports. All named types and axiom sets were matched to the raw logs, with only propext, Classical.choice and Quot.sound permitted. [First archive validation](provenance.json) · [Dense archive validation](dense/provenance.json). The [initial failure](failed-48464327486/) records the original pair-pattern mismatch preceding the exact repair.
