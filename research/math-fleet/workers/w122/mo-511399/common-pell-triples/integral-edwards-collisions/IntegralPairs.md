# Integral coordinate pairs on the same Edwards curve

On x²+y²=1+d x²y² with integer coordinates at least two, exactly 3,197 rational parameters admit two or more unordered coordinate pairs when the smallest participating coordinate is at most 3,200. Of these, 3,189 admit exactly two pairs and eight admit exactly three. There is no cutoff on the remaining coordinates. The largest recorded coordinate is 7,725,003,664.

| Parameter d | Complete unordered pairs |
|---|---|
| 89/69312 | (28, 342), (30, 76), (32, 57) |
| 313/13343643 | (209, 1332), (216, 703), (259, 342) |
| 11257/788767225 | (265, 5617), (274, 1025), (287, 685) |
| 11/2839200 | (512, 4095), (533, 1680), (624, 875) |
| 1363/355124560 | (511, 10880), (560, 1241), (714, 730) |
| 353/252596928 | (846, 59644), (868, 3774), (1184, 1209) |
| 25171/37440702016 | (1220, 48374), (1273, 4256), (1444, 2278) |
| 53/338524725 | (2849, 5475), (3025, 4599), (3212, 4095) |

## Finite enumeration with unbounded second coordinate

Take any two distinct unordered pairs (k,l) and (x,y) in increasing coordinate order, where k<x. Equal smaller coordinates force the same larger coordinate, since (d k²−1) l² = k²−1. From 1/k² < d = 1/x²+(1−1/x²)/y² < 2/x² we get x² < 2 k². Equating the parameters gives

    l² = (k²−1)x²y² / [k²(x²−1) − (x²−k²)y²].

The denominator must be positive. Thus y² < k²(x²−1)/(x²−k²). The producer enumerates the resulting finite ranges, tests exact divisibility, tests the integer square root and records the reconstructed l. For a parameter with least coordinate k≤3200, comparing the pair at k with every other pair finds its entire set of unordered integer pairs, regardless of partner size.

The twelve disjoint runs tested 5,228,141,914 triples (k,x,y). There were 3,213 pair comparisons. All reconstructed parameters and both pairs are checked a second time using Python fractions. The producer uses unsigned 128-bit arithmetic for the numerator and the reconstructed parameter. At k≤3200 the bound x²<2k² and y²<2k⁴/(2k+1)<k³ implies the product (k²−1)x²y²<2k⁷. The square-root routine verifies its answer with integer multiplication.

Build with `c++ -std=c++17 -O3 enumerate.cpp -o enumerate`, then run `./enumerate 2 3200 1 | python summarize.py`. The single-threaded run gives the same mathematical output as the disjoint shards. The JSON file preserves the exact per-shard counts. This census concerns integral coordinates on the Edwards source. A target input also has to pass the rational-origin and positivity conditions on the split quotient.

## The six marked coordinates and positive target charts

For every row of the table, none of its six Edwards coordinates gives a positive target input, even after independent translation by rational two-torsion and choice of rational origin. This statement concerns the displayed marks. Other points of the curve can still give positive inputs.

Write d=p/q in lowest terms and normalize the split abscissa roots to 0,p,q. For an origin H=h/k>q in lowest terms put L=lcm(h,h−pk,h−qk). A positive integral input with destination Z satisfies kZ−h≥L. Since gcd(h,h−pk)=gcd(h,p)≤p, we get L≥h(h−pk)/p. Therefore Z≥H+Hk(H−p)/p≥H²/p>q²/p. For an integral Edwards pair (u,v) the two bounded-component coordinates in its two-torsion orbit are q/u² and q/v². Translation through the root 0 sends them to pu² and pv², which are the two identity-component coordinates. In each of the eight rows, max(u,v)≤1/d=q/p for every pair. It follows that both candidate destinations are at most q²/p. This proves the obstruction for the entire table.

For every fixed 0<d<1, **at most one distinct direct destination from all integral Edwards pairs combined** can contribute a positive input to any one target chart. Put s=q/p. For a pair (u,v), the Edwards equation is equivalent to (u²−s)(v²−s)=s(s−1), with both factors positive. If pv² is eligible then v>s. Therefore v²−s>s(s−1), so s<u²<s+1. There is at most one integer square in that open interval, and the corresponding positive v is uniquely determined. The argument applies to every rational origin and all independent two-torsion translates, with arbitrary integer coordinate sizes. For integer indices k whose partner may be rational, the same reasoning bounds the number of eligible distinct destinations by one plus the number of those indices exceeding s. Group sums of the marked points supply different destinations and are outside this bound.

## Sharpness

The one-destination bound is attained on infinitely many parameters. For integers r,t≥2 with t²≡1 mod (r²−1), let a=r²−1, b=r², c=r²t²+r²−1 and x=(t²−1)/(r²−1). Then 1+ax=t² and 1+cx=(1+ax)(1+bx), so the product of the three target factors is a square. The integral Edwards pair is (r,rt) at d=c/(r⁴t²)=p/q. With origin H=pb the normalized abscissa is H(1+ax)=p(rt)², exactly the direct destination of this pair. The origin differences have the required ratios since H−p=H·a/b and H−q=H·a/c. For r=t=2 this gives d=19/64, origin 76, destination 304, coefficients (3,4,19), x=1 and y=20. With r=2 and t≡1 mod 3 the parameters are pairwise distinct.
