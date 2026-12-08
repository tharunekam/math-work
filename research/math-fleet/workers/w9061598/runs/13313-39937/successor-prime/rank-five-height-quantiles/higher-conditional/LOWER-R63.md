# The rank-five support-45 residual is strictly below 2^63

Assume the registered exact-rank-five case with total distinct prime support 45. The fifth repeated prime r satisfies

    22169901989008384 < r < 9223372036854775808,
    r ≡ 13313 (mod 39936),    r | C,
    C = (2^3328 + 1) / ((2^256 + 1) * 13313 * 39937).

This is a conditional arithmetic consequence of the existing support reduction. The upstream signed parent and its prospective child Lean files have separate checker records.

## The two remaining kinds of successor

The predecessor certificate R63-AFFINE-WINDOW.md reduces the interval [2^63,2^64) to one vector of eighteen ordinary primes, the additional simple prime q=4r−1, twelve simple primes at least T78, and another at least T163, where Tb=2^b−1. Their exact admissible progression initially has 674,964,099,815 members.

Consider an additional first ordinary prime below T90. Its odd suppliers can only be unused tips from the fixed vector or repeated marks, since every simple factor of n divides exactly one factor in the product of unitary divisor sums. Running the exact supplier enumeration in bits 78 through 89 returns 36 candidates. They all separate from the eleven assigned source vertices under the existing exact fixed and variable orbit criteria. With any such candidate one would have nineteen ordinary names and the known q. If q is free, the extra exceptional C supplier cannot attain its required valuation, so its clean C enclosure applies with q optionally supplied. If q is assigned, its donor and C require distinct anomalous suppliers. A fixed donor cannot meet the valuation sum, and any variable donor supplies the excluded signed-128 configuration. This is the same nineteen-name lemma with the actual enlarged tips and exact r interval. No tested fixed, variable or binary case survives. The 72 binary runs had 38,792 isolated integer thresholds and no progression value. Thus every further prime under T90 must ultimately depend on r or q.

Any first such successor is z r−1 or z q−1. Here z is an even power of two times a product of distinct unused simple tips and any repeated marks of admissible size. A product of r and q, or the square of either, already exceeds T90. A successor whose supplier is another prime above T78 has only a power-of-two multiplier: the smallest remaining old odd tip is 8191, and 2*8191*T78 exceeds T90. Its multiplier is twice a power of four because all these simple primes are 1 modulo 3. The two-step exhaustive enumeration first gives 1,930 affine forms. Using twelve distinct forms or T90 as lower bounds, sieving six fixed small primes and applying the rational whole-product upper bound improves the common upper endpoint to 13,025,329,169,793,660,929. Its complete intermediate class-sensitive bound is 46,540,829,323 entries. The elementary product estimate is product(1+1/x) ≤ 1/(1−sum(1/x)), so each individual reciprocal is rounded upward at scale 2^172. Each applicable small-prime residue is checked exactly.

## Eliminating 49 of the 50 possible affine roots

There are 50 first affine forms at this height. Every chosen primary from A, B, C, F or P has multiplicative order forcing it to be 1 modulo 16. Only x=26626r−1 meets that condition. For any of the remaining 49 put y=ar−c. The vertices q and y are distinct, and each must be free or one of the assigned secondaries. The sum of their known binary charges is w=2+v2(a) for an independent direct y, or w=2+v2(a/4) for a child of q.

The three-spare donor argument of LOWER-R64.md applies with this actual w. If both smalls are free there is only the distinguished large spare left, and its charge bounds force a clean C enclosure. With one free small the other requires its own anomalous donor. If neither is free both donors and C require distinct anomalies. In each case the exact budget used is B=2124 together with the two pure variable bounds 32 and 33, fixed donor bounds 438 and 490, the variable anomaly threshold 128, and the all-depth C bound 1523. The verifier checks every strict inequality with the actual w for the proposed y. An independent direct y can occur alongside q in the same cofactor, separately, or not at all. If y is a child of q then q has already been consumed and cannot occur in its donor. The script applies both signed linear and quadratic tests when appropriate, including the exact Hensel divisibility and uniqueness conditions. The wider odd slopes are reduced modulo 1024 before multiplying residues. The complete exact record has 49 excluded roots, 74 distinct donor profiles and 76 binary enclosures with 8,050 new isolated thresholds, all empty.

## Enumerating the one possible chain

Every further simple prime below T90 must therefore be x or arise from it. A simple prime can divide at most one successor, since sigma-star(n)=2n and its valuation in n is exactly one. Thus all simple primes under consideration comprise one increasing chain beginning at x, possibly empty. Every edge is x' = 2^(2j+1) x − 1. There can be at most twelve vertices. The thirteen remaining slots already include the separate T163 prime.

For a fixed chain of length k include its exact ratios and the known ratio from q in the strict partial product. In the whole-product upper bound allow five repeated corrections (1+1/2^400), one repeated correction (1+1/r²), the distinguished (1+1/T163), and (1+1/T90)^(12−k) for the unseen simple primes. Both comparisons are monotone in r. Explicit bisection on the progression yields the first and last integer indices satisfying the two necessary bounds. The final chain member must also lie below T90. There are exactly 233 nonempty index intervals including the empty-chain case. Their union has 65 connected components and 10,730,424,550 indices. The word “chain” here denotes a possible list of small primes, not an assertion that its values are prime.

For p=5,7,11,17,19,23 remove each k for which r, q, or any required chain member is divisible by p. The product of the six primes is 2,860,165, coprime to 39,936. For each residue modulo this product the code merges the integer-index intervals of every surviving chain, subtracting overlaps before enumeration. The union contains exactly 165,097,460 distinct r. In 24 adjacent residue ranges every one was tested by the exact division C % r. The last range ends at 2,860,165 exclusive and all ranges are contiguous. No divisor occurred. The six raw files also record the modulo-2^64 sum of checked indices and eight independent decimal-stream / original-numerator remainder controls per shard.

Run the three replay entry points from this directory in order:

    node verify-ordered-affine90.cjs
    node verify-root-donors90.cjs
    node verify-chain90.cjs

The final line reports 233 possible chains, 65 disjoint intervals, 165,097,460 tested candidates, zero divisors, and 192 remainder controls. The original 24 broad native sweep partitions remain independent of this narrower calculation.
