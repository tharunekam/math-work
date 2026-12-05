# Covered near-regular graphs with every edge count from 128 to 132 in the six-cube

The five masks in `near_regular_intervals.py` represent subgraphs of \(Q_6\) in axis-major order, then increasing lower endpoint. At edge counts \(128,129,130,131,132\) they have respectively \(0,2,4,6,8\) vertices of degree five. All remaining degrees are four. Every square has one, two or three retained sides.

| Edges | Squares with one retained side | With two | With three |
| ---: | ---: | ---: | ---: |
| 128 | 20 | 40 | 180 |
| 129 | 8 | 59 | 173 |
| 130 | 9 | 52 | 179 |
| 131 | 8 | 49 | 183 |
| 132 | 8 | 44 | 188 |

The 128-, 129- and 130-edge masks were obtained by searching with prescribed vertex degrees and forbidding a full square. For the 131-edge mask the lower and upper five-cube facets are `e679bd1ed6bd6fdb79bd` and `97fe6bfdb56b79a7eff1`, with crossing sites `e79e79e6`, from the marked 131-edge census. The 132-edge mask is the degree-four/five extremal class in `q6_extremal_orbits.md`. The certificate for each assertion is its explicit mask.

## Four-layer construction

Choose four such graphs independently as the four six-cube layers of \(Q_8\). At every old vertex \(x\), retain both parallel edges in the first new direction when \(x\) has even Hamming weight, and in the other new direction when \(x\) has odd weight. These edges form a perfect matching with 128 edges. A face contained in an old layer inherits its sides. A face using both new directions has exactly two sides, and a face using one old and one new direction has exactly one retained new-direction edge. Every face therefore stays covered and square-free. Each vertex gains exactly one edge.

The attainable counts include every integer from 640 to 656, with degrees five and six. Write the desired count as \(640+4q+r\), \(0\le r<4\), and use \(r\) layers of size \(129+q\) and \(4-r\) layers of size \(128+q\). At the upper endpoint all four layers have size 132.

More generally, any integer interval \([a,b]\) of counts for covered square-free \(Q_n\) graphs of degrees \(d,d+1\) yields the interval \([4a+2^{n+1},4b+2^{n+1}]\) in \(Q_{n+2}\), of degrees \(d+1,d+2\), by the same construction. Iterating from dimension six gives every integer from \(2^{n-1}(n/2+1)\) through \(2^{n-1}(n/2+1)+2^{n-4}\) in every even dimension \(n\ge6\).

Running `python3 -B near_regular_intervals.py` reproduces `near_regular_intervals.json`. The standalone checker constructs actual endpoint pairs, computes every degree, and traverses all 240 faces of each six-cube and all 1,792 faces of each eight-cube. The receipt includes all 22 masks, face histograms and degree histograms.
