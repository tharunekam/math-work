# Exact half densities at all original uniform support weights

For each of the 8,191 nonempty induced supports \(T\) of the original 13-vertex Vega graph, let \(u_T\) assign each of its \(n\) vertices mass \(1/n\). Exactly 66 of these weightings have minimum unordered half energy \(1/50\). They are the uniform weightings on the 66 literal induced five-cycles. Among the other 8,125 centers the largest energy is \(3/169\), attained only by the full original uniform weighting. Among the 119 proper supports of the 120 not mapping to an Andrásfai graph, the largest is \(1/72\).

At an endpoint selector, an even support size uses \(n/2\) full vertices. An odd support size uses \((n-1)/2\) full vertices \(S\) and a half-capacity pivot \(p\). Thus the numerator with common denominator \(2n^2\) is \(2e(S)\) in the even case and \(2e(S)+|S\cap N(p)|\) in the odd case. The endpoint reduction applies to arbitrary original real selectors.

| Support size | Number of supports at each numerator, in the form numerator × count |
| ---: | --- |
| 1 | 0 × 13 |
| 2 | 0 × 78 |
| 3 | 0 × 286 |
| 4 | 0 × 715 |
| 5 | 0 × 1,221; 1 × 66 |
| 6 | 0 × 1,716 |
| 7 | 0 × 1,292; 1 × 424 |
| 8 | 0 × 1,220; 2 × 67 |
| 9 | 0 × 260; 1 × 432; 2 × 23 |
| 10 | 0 × 182; 2 × 104 |
| 11 | 2 × 70; 3 × 8 |
| 12 | 4 × 13 |
| 13 | 6 × 1 |

## Strict neighborhoods, including weights on additional vertices

On a triangle-free graph the full-simplex transfer estimate gives \(|m(w)-m(u_T)|\le\eta(t)\) for \(t=\|w-u_T\|_1/2\), where \(\eta(t)=t(1/2-t)\) up to \(t=1/4\) and is \(1/16\) afterwards. Combining it with the exact table shows that \(m(w)<1/50\) throughout every closed total-variation ball of radius \(1/225\) about the 8,125 non-cycle centers. Indeed \(\eta(1/225)=223/101250<19/8450=1/50-3/169\). At every one of the 119 proper residual centers a larger closed radius \(1/80\) works, since \(\eta(1/80)=39/6400<11/1800=1/50-1/72\). These statements allow mass at any of the thirteen vertices. The exact open radius from this estimate for a center of gap \(g=1/50-m(u_T)>0\) is \(1/4-\sqrt{1/16-g}\).

## Independent integer computations

One traversal evaluates all 1,172,197 original endpoint selectors. The second uses a subset-minimum transform. For odd \(n\), first take a \((n+1)/2\)-set \(K\). Reducing a vertex from full capacity to half capacity removes its degree from the numerator \(2e(K)\). The best pivot for this \(K\) therefore gives \(2e(K)-\Delta(K)\). Minimize this number over \(K\subseteq T\) of the given size. The two traversals agree on every support. The checker also confirms degree two at all five vertices of each equality mask against the original adjacency record.

Run the adjacent `verify_critical_and_uniform.mjs` with Node. Its verdict includes the six residual templates' optimal endpoint counts, one original witness per template, and all 66 equality masks. The real local-maximum argument is in `Sharp-local-maxima.md`. The transfer inequality is proved in `Full-simplex-transport.md`.
