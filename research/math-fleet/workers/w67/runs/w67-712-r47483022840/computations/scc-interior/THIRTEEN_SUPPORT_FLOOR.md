# A five-vertex part has mass below eight thirds, and every counterexample has at least thirteen vertices

Work at a finite positive support-minimal stationary counterexample to the threshold-one coefficient-eight square-cover inequality. Its score P=3D+8M is below one and both part masses exceed one. By HEAVY_ATOM_CODES.md all weights are at most one and in each part at most one exceeds 3/4. VARIANCE_DUAL.md, equation (1), gives for 0<a,b<6

    P ≥ H(a,b) − ½Σ_A p(a−(8−b)p)_+ − ½Σ_B q(b−(8−a)q)_+,
    H(a,b)=(a+b)/2−a²/[6(6−b)]−b²/[6(6−a)].

The earlier statement sums only over selected sources; including all vertices weakens the lower bound because every summand is nonnegative. Each side is finite, so sending b to zero gives P≥a/2−a²/36−½Σ_A p(a−8p)_+. There is no restriction on the size or total mass of B in the next assertion.

## Five vertices cannot carry mass 8/3

Sort five A weights p₁≥⋯≥p₅, padding by zeros if necessary. We have p₁+p₂≤7/4. Suppose their sum is at least 8/3. If p₃≥13/32 choose a=13/4. At most two weights contribute, each at most a²/32 by completing the square. Therefore P≥a/2−a²/36−a²/32=4615/4608>1.

If p₃≤13/32 use a=59/20. The largest two weigh in total at least 8/3−39/32>1+a/8, so both exceed a/8. The three others have total at least 11/12. Among those three let h count the weights above a/8. When h≤1, their 3−h contributing peers have total s at least 11/12−h·13/32. Cauchy bounds their total penalty by as−8s²/(3−h), decreasing throughout the allowed interval. For h≥2, bound the 3−h remaining contributions by a²/32 each. For h=0,1,2,3 the resulting exact lower scores are, respectively,

    43267/43200,   115367/115200,   50563/46080,   17759/14400.

All exceed one. This contradiction proves that every side of size at most five has mass strictly below 8/3. By UNRESTRICTED_27_10.md the larger-mass side must consequently have at least six vertices.

## Bounding each price on larger supports

If a side has at most n vertices, pad by zeros and let k be the number with weight at least α=a/c, where c>0. Their total mass is at most h_k=(3k+1)/4 for k>0 and h_0=0. If the side mass is at least X, the t=n−k remaining weights have total s≥X−h_k and s≤tα. Their penalty is at most as−cs²/t by Cauchy. For t>0 substitute s=max(ta/(2c),X−h_k) into this expression; if s>tα the case is impossible. For t=0 the penalty is zero and X≤h_k is necessary. Taking the largest bound over all k handles every assignment. Call the bound U(n,X,a,c).

The table uses X=27/10 on the indicated larger-mass side, and X=1 on the other. Substitute c=8−b on A and c=8−a on B. Every number below is the exact value H−[U_A+U_B]/2.

| Larger-side size bound | Other size bound | a | b | Lower bound on P |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 6 | 21/10 | 13/10 | 1748269/1672119 |
| 7 | 5 | 8/5 | 17/10 | 38613769/38142720 |
| 6 | 7 | 11/5 | 11/10 | 871955131/863968000 |

Every lower score exceeds one. SIX_MARKS_CLOSED.md supplies at least four generic marks in each side. A side of size four would have only marked rows and hence zero excess, yet its mass is at most four and EXCESS_STABILITY.md requires positive excess in such a part. Both sides thus have size at least five. With at most twelve vertices in total the only terminal shapes are five by seven or six by six, including their subshapes. The five-vertex bound and the first two rows exclude all of them. The third row further excludes the six-by-seven case when the six-vertex part carries the larger mass. Therefore at least thirteen positive vertices are necessary. This proof also closes the entire former FIVE_SIX_CAPACITY_FRONTIER.md and FIVE_SIX_HEAVY_PRICES.md without any cube enumeration.

There is a particularly short check through eleven total vertices. At least nine distinct sources have weight strictly below 1/4 by the symmetric 8/5 price in VARIANCE_DUAL.md. Thus at most two vertices can weigh at least 1/4 overall. If both sides have size at most five, at most one such atom on ten vertices gives every side mass at most two. In the five-by-six case, a side of size five with at most two such atoms has mass at most 5/2, while one of size six with at most one has mass at most 9/4. To exceed 27/10 therefore both must belong to the six-vertex side. The masses are then at most 11/4 and 5/4, contradicting (A−1)(B−1)>1/2 because the product is at most 7/16.

Run `node verify_thirteen_support_floor.mjs`. The exact BigInt replay checks the five-vertex rational cases, all per-side integer values of k in the three price rows, and the final strict scores. The conclusion concerns the stationary block reduction; it does not settle the unrestricted density theorem.