# The exact integer answer for every regular cyclic blow-up order

For \(N\ge1\), take all proper finite blow-ups of all cyclic indices \(C_k\) with \(6N\) vertices and minimum degree at least \(2N\). Let \(F(N)\) be their largest minimum number of edges in a set of \(3N\) vertices. Every such blow-up has the same positive integer \(a_i\) at each of the six sites of column \(i\). Conversely all positive integer column profiles \((a_1,\ldots,a_k)\) with \(\sum a_i=N\) give \(2N\)-regular graphs. Thus \(1\le k\le N\), and every minimum and maximum in this question is attained.

The following recurrence gives the exact finite integer answer at every order. Use \(F(0)=F(1)=0\).
\[
 F(N)=
 \max_{\lceil N/2\rceil\le a\le N}
       \min\{aN,\ 3a(N-a)+F(N-a)\}.
\]
It produces both an edge count and an attaining ordinary graph. The full sequence through order \(6N\) can be computed with \(O(N\log N)\) integer comparisons and \(O(N)\) stored values.

| Vertices | Maximum possible number of edges in a sparsest half | One profile of six-site column multiplicities |
|---:|---:|---|
| 12 | 2 | \(1,1\) |
| 18 | 6 | \(2,1\) |
| 24 | 9 | \(3,1\) |
| 30 | 15 | \(3,1,1\) |
| 36 | 24 | \(4,1,1\) |
| 42 | 32 | \(5,1,1\) |
| 60 | 69 | \(7,2,1\) |
| 600,000 | 6,972,200,000 | \(69722,21110,6392,1935,586,178,54,16,5,1,1\) |

## Why the integer recurrence is exact

If a column has multiplicity \(a\ge N/2\), delete it and let \(h\) be the actual minimum edge count in a half of the remaining graph. The [physical composition theorem](Sharp-cyclic-spectrum.md), after scaling by \(36N^2\), gives the exact original count
\[
                   \min\{aN,\,3a(N-a)+h\}.
\]
The count is integral even if one proves the formula with arbitrary real selectors: at most one cluster need be partially occupied, and its required occupancy is the difference of integers. For a specified heavy \(a\), maximizing over the exterior gives exactly the displayed recurrence term, including the one-column case with empty exterior.

Every maximizing graph has such a heavy column. Indeed if \(m=\max a_i<N/2\), then the cyclic prefix half has a partially used phase of normalized mass at most \(m/(3N)\); its excess above \(1/72\) is at most \(m^2/(72N^2)\). The original minimum is consequently at most \((N^2+m^2)/2<5N^2/8\). For \(N\ge16\), put \(a=\lfloor2N/3\rfloor\). Then \(N/2\le a\le2N/3\), so the exact composition gives \(aN\), irrespective of the exterior. Since \(a\ge2N/3-2/3\ge5N/8\), this beats every sub-half column profile.

For \(3\le N\le15\), let \(m=\lfloor(N-1)/2\rfloor\). The following are, respectively, the doubled upper bounds \(N^2+m^2\) for sub-half profiles and the doubled attainable maxima from the recursion:
\[
\begin{array}{c|rrrrrrrrrrrrr}
 N&3&4&5&6&7&8&9&10&11&12&13&14&15\\
 N^2+m^2&10&17&29&40&58&73&97&116&146&169&205&232&274\\
 2F(N)&12&18&30&48&64&80&108&138&156&192&234&258&300 .
\end{array}
\]
Each strict comparison is an induction step, starting with the one-column graph at \(N=1\) and the two unit columns at \(N=2\). Neither base order admits a positive profile with every column smaller than \(N/2\).

For an arbitrary positive profile at a given order, this gives a precise maximizer test. Its largest multiplicity \(a\) must be one of the maximizing heavy choices in the recurrence. Its exterior must have true half count at least \(F(N)-3a(N-a)\). These conditions suffice since the first entry \(aN\) already meets the required maximum. An optimal exterior is always an admissible choice, though integer ties can allow other exteriors. Choosing an optimal exterior recursively constructs a maximizing graph with at most \(1+\lfloor\log_2 N\rfloor\) columns.

## Locating the heavy multiplicity with two candidates

The sequence \(F\) is nondecreasing. Adjoin a column of six single vertices to a graph attaining \(F(N)\). Any half of the larger regular graph or its complement uses at most three of those six vertices, and these two selections have equal edge count. At least \(3N\) old vertices are selected in that orientation, so trimming to \(3N\) old vertices gives at least \(F(N)\) edges in the original half. Thus \(F(N+1)\ge F(N)\).

On \([\lceil N/2\rceil,N]\), \(aN\) strictly increases, while \(3a(N-a)+F(N-a)\) strictly decreases. The maximum of their minimum lies at one of the two consecutive integers neighboring their crossing (or at an endpoint). Binary search finds them. Keeping both ties is necessary: at \(N=21\) the heavy choices \(14\) and \(15\) both attain the maximum.

## Quantitative finite approximation

Write \(t=(5-\sqrt{13})/2\). For every \(N\ge1\),
\[
                    tN^2-N<F(N)<tN^2 .
\]
The strict upper bound follows from the [fixed-index spectrum](Sharp-cyclic-spectrum.md), since only the finite set of indices through \(N\) is available. For the lower bound choose \(a=\lfloor tN\rfloor\) when \(N\ge2\). It lies in \([\lceil N/2\rceil,N]\). Then \(aN>tN^2-N\), and \(b=N-a\) lies between \((1-t)N\) and \(N/2\). The function \(3Nx-(3-t)x^2\) is increasing on this interval and has value \(tN^2\) at \(x=(1-t)N\), by the fixed-point equation for \(t\). By induction,
\[
  3ab+F(b)>3Nb-(3-t)b^2-b\ge tN^2-b\ge tN^2-N .
\]
The case \(N=1\) is immediate. Thus the error in the normalized real-limit edge density is strictly less than \(1/(6n)\) at every realizable order \(n=6N\).

[The integer verifier](verify_cyclic_finite_orders.py) checked 100,000 consecutive orders, including comparison against the full linear scan of 1,050,623 candidate heavy multiplicities through \(N=2048\). It also verifies the exact radical bounds by squaring with signs checked, records profiles of actual attaining graphs, and hashes every optimum together with every tied maximizing heavy choice. [Exact original arithmetic receipt](cyclic-finite-orders.json)
