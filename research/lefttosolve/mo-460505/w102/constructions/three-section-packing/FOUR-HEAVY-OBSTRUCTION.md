# A four-short concentration obstruction

Scope: only the regular elementary-abelian translation model (v,k,m)=(2187,3,27), with 112 short directions forming a cap, 109 vector hosts, four shorts per host, and w(s)=(d(s)-1)/3 of total weight 108. Distinct hosts have disjoint nonshort directions. The unrestricted MO 460505 remains open.

## Counting concentration, including the equality case

For a set T of n shorts of weight W, let p be the number of pairs of T in hosts. There are E=3n+9W-2p hosted short pairs with exactly one endpoint in T. At most 108-W exterior shorts have positive weight, each with at most n partners in T. Each exterior zero-weight short has only one host, and can contribute at most one plus the additional partners provided by its host. For a host with t points of T, the total additional partners from exterior zeros is at most (4-t)max(0,t-1)<=2 binom(t,2). Thus
E <= (112-n)+(n-1)(108-W)+2p,
(n+8)W <= 4+104n+4p <= 4+104n+2n(n-1).
For n=2,3,4 this gives W<=21,29,37 respectively.

We now exclude equality 37 for n=4. Necessarily p=6 and all inequalities above are equalities. In particular every exterior short has at least one T partner (positive exterior shorts have all four), each host with at least two T points has exactly two, and both its exterior points are zero-weight. Indeed t>=3 would make (4-t)max(0,t-1)<2 binom(t,2), and t=2 needs both exterior points zero. Exactly six hosts have t=2. The total T host incidences are 4+3*37=115, so 103 further hosts have t=1 and no host misses T.

If T spans at most three dimensions, the already proved three-section weight bound 34 is a contradiction. Otherwise its four-dimensional span U contains no host (host-containing sections have weight <=36). Every four-section of weight >=37 has exactly ten shorts, by the earlier independently replayed four-section packing census (e27f7df6362be031b9de1ddca4722a69bb5f5840 and 387acb5d5b88556147de259c5710c967db69bf15). Normalize T to the four coordinate points of PG(3,3).

The six secants between points of T are all intersections with distinct vector hosts, so their nonshort footprints are mandatory and disjoint. Every one of the other six short points in U has a hosted pair with a member of T, hence must lie on a secant with a T point whose nonshort footprint avoids those six mandatory footprints. Distinct such secants also have disjoint nonshort footprints: otherwise two hosts share a nonshort point, or one host contains two distinct lines of U and is itself contained in U. Both are impossible.

Exact finite certificate: there are 24 ten-caps containing the coordinate basis. For each, there are two pairs of exterior shorts whose unique eligible T-secants have intersecting nonshort footprints. Hence the six exterior points cannot all be covered. This contradicts equality W=37. The exhaustive Python and independent JavaScript searches both reject all 24 cases. Thus **every four short directions have total weight at most 36**, with no assumption that their span contains a host. This is not a bound of 36 on arbitrary four-dimensional sections with more than four shorts.

For an explicit normalized cap {1,3,9,13,27,31,38,42,50,52}, using little-endian ternary coordinates and min(v,-v), the mandatory footprints are {4,5},{10,11},{28,29},{12,15},{30,33},{36,45}. Direction 13 has the unique eligible secant {13,27,40,53}; direction 31 has the unique eligible secant {9,31,40,49}; they share nonshort 40. The same obstruction occurs for 38 and 42 at nonshort 44. The enumeration checks all 24, not just this representative.

## Earlier unpublished support restriction (independent of the new four-short result)

Let T be the positive-weight support, n=|T|, p=hosted pairs inside T and q=hosted pairs outside T. Comparing incidence degrees yields p-q=318+3n. Hence n>=29. If n=29, q is 0 or 1. For q=0, all but one of the 406 positive pairs are hosted; 83 hosts contain three positives and one zero, 26 contain four positives. For q=1 all positive pairs are hosted; there is one host with two positives, 81 with three, 27 with four. At a positive point with degree 1+3w, the number h of positive partners is 27 or 28. In the first case r3+r4=1+3w, 2r3+3r4=h imply 3<=w<=4. In the second case r2 is 0 or 1, r2+r3+r4=1+3w, r2+2r3+3r4=28 imply the same. Thus 21 weights are four and eight are three.

For each hyperplane let a,b count the two classes (weights four and three). By W(H)=24+3A(H), a is divisible by three and 4a+3b>=24. For i+j<=3, the cap property gives
sum_H binom(a,i)binom(b,j)=binom(21,i)binom(8,j)(3^(7-i-j)-1)/2.
The exact polynomial
F=-2160+513b+620a-36 binom(b,2)-123ab-120 binom(a,2)+6a binom(b,2)+15 binom(a,2)b+12 binom(a,3)
is nonnegative for every integer 0<=a<=21, 0<=b<=8 satisfying the divisibility and lower bound. The moment sum is -11736. This excludes n=29, hence at least 30 positive directions. The two independent exact replay sources from the earlier run verify the polynomial, with no reliance on a floating-point optimizer.

## Replay receipt

Python four-heavy.py: caps 24 results {False: 24}; exit 0, SHA256 1507b67c5b0c8fd43c8814d2013879df5ebd19d7be9db13e4512781c0fb0920e.
Node four-heavy.mjs: {"caps":24,"impossible":24,"nodes":48}; exit 0, SHA256 7e3f1d6a21a7c5964eb21dfeccb4efc867805e80df6dc305982256daeffd6eb2.
The Python uses ordered subset recursion over all candidate lines with bit masks. The JS first branches on uncovered short directions and then on remaining disjoint footprints. Both checked a slightly stronger necessary packing condition (at least 14 total crossing lines, covering all six exterior shorts); the explicit forced-secants check also rejects covering alone. All results are mathematical or finite-computational auxiliaries, not Lean-kernel acceptance.
