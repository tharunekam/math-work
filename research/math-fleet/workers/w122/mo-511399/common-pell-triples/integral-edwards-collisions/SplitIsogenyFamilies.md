# Multiple integral pairs with a second full-split two-isogeny vertex

In the complete [integral-pair census](IntegralPairs.md) through least coordinate 3200, 15 of the 3197 parameters with multiple unordered pairs have a square among d and 1−d. Four have 1−d square and eleven have d square. None of the eight parameters supporting three unordered pairs passes either test.

On the curve with normalized roots 0,d,1, the quotient by a rational root has two further rational branch points if the product of the differences to the other two roots is a square. At the two endpoints the products are d and 1−d, up to squares. The product at the middle root is negative. Quadratic twisting preserves these square tests.

## Four complementary-square cases

| d | Unordered pairs |
|---|---|
| 97/2401 | (5, 49), (7, 7) |
| 3361/2825761 | (29, 1681), (41, 41) |
| 114241/3262808641 | (169, 57121), (239, 239) |
| 3880897/3765342321601 | (985, 1940449), (1393, 1393) |

All four belong to an infinite family. Let t²−2r²=−1 with r,t positive, and take d=(2t²−1)/t⁴. Then 1−d=((t²−1)/t²)². Both (t,t) and (r,t²) have parameter d by direct substitution. Positive solutions of t²−2r²=−1 are unbounded under multiplication of t+r√2 by 3+2√2. Taking t≥7 supplies distinct pairs.

## Eleven square-parameter cases

| d | Unordered pairs |
|---|---|
| 4489/80586529 | (134, 8977), (188, 191) |
| 1089/766348489 | (846, 6479), (1026, 1457) |
| 1369/1684363681 | (1274, 2255), (1540, 1599) |
| 1024/4190209 | (64, 2047), (89, 92) |
| 155236/302853203041 | (1420, 7751), (1633, 2696) |
| 1/2304324 | (1520, 29601), (2024, 2295) |
| 49/6365529 | (369, 1682), (406, 783) |
| 1681/12936105169 | (2925, 8749), (3365, 4901) |
| 1181569/5584416480769 | (2174, 2363137), (3073, 3076) |
| 44521/226076475625 | (2255, 60515), (2299, 11375) |
| 16/61512649 | (2024, 7905), (2300, 3751) |

A second infinite family explains the gap-three pairs in this table. Suppose h²−32r²=−7 and put x=(h−3)/2. Then x(x+3)=8r²−4 and x²+(x+3)²−1=16r². At d=r²/(2r²−1)² the pairs (2r,2r²−1) and (x,x+3) both satisfy the Edwards equation. The positive examples r=32,67,1087 yield two distinct pairs. Starting at (h,r)=(181,32), multiplication of h+r√32 by the positive norm-one unit 17+3√32 gives infinitely many examples. The larger pair entries grow at different rates, so the pairs are distinct throughout this sequence.

These are two infinite families with multiple integral Edwards pairs and a second full-split vertex. The [direct-mark obstruction](IntegralPairs.md) still applies on the source. On the square-parameter family, every displayed coordinate is ≤1/d for r≥32: 2r²−1≤(2r²−1)²/r² and x+3<4r+3<2r²−1. Thus even the one potentially eligible direct destination is absent on that family. The images on the second vertex require their own origin tests.

Pipe the output of the integral-pair producer to `python two-isogenies.py` to reproduce both tables over the entire 3200 range.
