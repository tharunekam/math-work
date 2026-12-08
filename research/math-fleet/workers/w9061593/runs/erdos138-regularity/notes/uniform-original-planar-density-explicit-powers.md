# Uniform planar density on the original marks

Write z=d/2 for the input density 0<d≤1. In the genuine scalar two-dimensional construction, the physical radius and the normalized retained row count are both at least z^33554432. The simultaneous rounding target η is at least z^137438953472. These constants follow from the actual parameters in UniformOriginalPlanarSeed.lean and the exact depth-one identity in TrueGeneratorDensityPowers.lean. They apply before the final chart division by 192 and alternatives bound 8192/η³.

A cost n means a quantity is at least z^n. Products add costs, taking a k-th power multiplies the cost by k, and division by 2^b adds at most b since z≤1/2. The table uses integer exponents and leaves all original quantities unchanged.

| Original quantity | Lower-bound cost |
| --- | ---: |
| e=(d²/4)^8 | 16 |
| β=e²/32 | 37 |
| τ=β^4097 | 151589 |
| κ=1/(1024 N^14) | 16978188 |
| r=(κ/4)(τ/2) | 17129780 |
| a=(3κ/8)(β^8192/4)(d²/2) | 17281300 |
| Γ=(e/16)^4096(r²/128)² | 68601054 |
| amp=(Γ/2)^1062(a/4)^1063/(6·2^290) | 91224344729 |
| η=min(amp/4,ra/16) | 91224344731 |

For the only ceiling, 0<τ≤1 implies ceiling(16384/τ^8)≤32768/τ^8. Raising to the fourteenth power gives κ≥τ^112/2^220, which pays 112·151589+220. For the amplitude, 6·2^290≤2^293. Thus 1062(68601054+1)+293+1063(17281300+2)=91224344729. The second arm ra/16 costs 34411084, below the first arm. Finally 91224344731<2^37, and the radius and retained-row costs are below 2^25.

On an original registered chart with η/192 marked mass and at most 8192/η³ labels, a single label therefore retains at least η⁴/(192·8192) of the input heavy squared coefficient. Since 192·8192≤2^21, this fraction is at least z^(4·91224344731+21), and in particular at least z^(2^39). This estimate bounds the gain on the genuine physical marks, independently of the host prime and requested progression width.
