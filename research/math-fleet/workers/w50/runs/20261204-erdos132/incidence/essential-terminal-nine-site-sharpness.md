# The ten-site threshold is sharp

There is a nine-site planar configuration with a relatively irrational dyadic class of two squared lengths, each occurring four times. Its changed graph is neither a star nor a two-by-two complete bipartite component. In conjunction with `essential-terminal-ten-site-classification.md`, ten is the least universal threshold for the common-reflection classification and the bound of two occurrences per marked level. A single relatively irrational level has its sharper seven-site threshold.

Take e=(1,0) and f=(−1/2,√3/2), so e,f,e+f are unit vectors of arguments 0°,120°,60°. The seven anchors are the origin and the two points u,4u on each of these three rays. Add the two hubs

    P=(√3,1),  Q=(0,2).

They have norm two, P is perpendicular to f, and Q is perpendicular to e. The anchor–anchor squared lengths are integers because the scalar products among the three unit directions are ±1/2. Both hub–origin squares and the hub–hub square are 4.

Let x=5−2√3. For each of e and e+f, the respective squared distances from P to u,4u are x,4x, because P·u=√3. The same holds for Q at f and e+f. To the perpendicular rays the hub squares are instead 5 and 20. Consequently four pairs give x and four give 4x; all remaining 28 squares are integers. The number x is positive and irrational, so the two levels form an entire relatively irrational class. Replacing both P and Q by their negatives conjugates x to 5+2√3 and fixes every other squared length. This realizes precisely the frozen-hub type in the nine-site sieve. Its two hubs have two private leaves each and two shared leaves; the origin is isolated.

## Complete spectrum at nine sites

| Squared distance | Unordered pairs |
|---|---:|
| 1 | 5 |
| 3 | 1 |
| 4 | 3 |
| 5 | 2 |
| 9 | 3 |
| 13 | 4 |
| 16 | 5 |
| 20 | 2 |
| 21 | 2 |
| 48 | 1 |
| 5−2√3 | 4 |
| 20−8√3 | 4 |

The multiplicities sum to 36, and all twelve distances are rare at nine sites. This example is sharp for the structural classification, not for the minimum number of rare distances among arbitrary nine-site sets.

The same construction with outer factor T=4^k and hub radius 2^k works for every integer k≥1. The marked squares are then x_k=1+T−2^k√3 and T x_k, each with four occurrences. Taking simultaneous conjugates preserves all remaining squared distances and makes the two changed levels arbitrarily far apart. The accompanying replay uses only integer coefficient pairs in the basis (1,√3). Its stock Lean arithmetic table and actual Euclidean evaluation are separate modules.
