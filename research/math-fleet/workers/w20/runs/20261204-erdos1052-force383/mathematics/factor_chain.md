# w20 force383: rigorous reductions and remaining gap

The exact H2 is claimed at upstream f9ea568c5c40573e7a550f4486500563deba3bc2. No complete proof is asserted here.

## Exact normalization after 127
Let Q=2^p+1 and T=R.erase 127. Since p>=2^200 and 127+1=2^7, the balance is equivalent to

    Q * product_{r in T}(r+1) = 2^(p-27) * 134893431 * product_{r in T}r,

where 134893431=3^6*31*47*127. Consequently

    product_{r in T}(1+1/r) < 134893431 / 134217728.

The excess numerator is 675703. Every remaining r is at least199. The Q factor strengthens rather than weakens this strict inequality.

## 281 and 383 cannot coexist
If both are in T, positivity of all other factors implies the product is at least (282/281)*(384/383). Cross multiplication gives

    134893431*281*383 - 134217728*282*384 = -16533605151 < 0.

Hence existence of383 excludes281.

## Finite divisibility exclusion below414
Every r in R other than127 with r<414 is281 or383. This follows by prime enumeration and by finding a forbidden prime divisor of r+1. Since any q|r+1 divides the left-hand product, it must divide 2^(p-20)*1062153*product R. A prime q not in {2,3,31,47} must therefore occur in R. For q<199, the hypotheses allow only q=127. The table below covers every prime in [199,413] except281 and383; each chosen q is forbidden. The case397 uses the already excluded199.

    r: q
    199:5, 211:53, 223:7, 227:19, 229:5, 233:13, 239:5,
    241:11, 251:7, 257:43, 263:11, 269:5, 271:17, 277:139,
    283:71, 293:7, 307:7, 311:13, 313:157, 317:53, 331:83,
    337:13, 347:29, 349:5, 353:59, 359:5, 367:23, 373:11,
    379:5, 389:5, 397:199, 401:67, 409:5.

Root found a stronger direct abundancy argument for the final gap once383 is present; this finite table is a separately valid route but may not be needed.

## Verified ancestor helpers available through imports
The canonical module with namespace suffix `_R1_H2_R1_H2_R1` (full import prefix is the shared Erdos1052 chain through R2.H2.R1.H2.R1.H2.R1) proves:

* leaf_product: the Euler product over a finite successor forest is bounded by the product (r+1)/(r-1) over terminal roots.
* unique_parent: a simple support prime divides at most one successor, from prime valuations of the balance.
* terminal_budget: three times the product of terminal successors divides 2^(p-v)*c.
* seed_three: 3 divides2^p+1 for odd p.
* successor_growth: if support prime r divides i+1, then2r<=i+1.
* ratio_lower: the Euler product exceeds 2^40/(2^40+1) * c/2^v for p>40.

Its H1 terminal cap is an assumption, not a proved theorem; importing the module does not make that cap available.

## Remaining mathematical gap
No argument presently forces383. The finite small-prime exclusion alone only permits a support with281 as the smallest remaining prime, or with all remaining primes>=414. The exact H2 does not assume the terminal witness available in the parent proposition. Using that parent witness without deriving it from the exact H2 hypotheses would strengthen the hypotheses and fail the required signature.

The natural forest after127 has odd initial budget3^5*31*47*127. Every odd factor of r+1 is smaller than r; an R prime can be used in at most one later successor. Pure powers of two produce additional Mersenne-prime terminal roots and must not be omitted. Coarse token potentials q/(q-1) are rigorous but too weak by themselves. A sharper finite certificate may condition on allowed small roots and use prime restrictions on their successors.
