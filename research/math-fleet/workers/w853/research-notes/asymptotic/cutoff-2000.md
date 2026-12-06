# Unrestricted band-permutation minimum from order 2000

Write \(D_{ij}=|i-j|\), \(A_{ij}=f(|i-j|)\) for a distance-label permutation fixing zero, \(L=\sum_d(f(d)-d)^2\), \(q=L/n^2\). For every \(n\ge2000\),
\[
 \log(\operatorname{per}A/\operatorname{per}D)\ge q/256.
\]
For \(1400\le n<2000\) this argument also gives the same bound whenever \(q\le .065\).

## Natural scale and the capacity range

The extrapolated 4096-point profile satisfies \(|gI-1|<.000001254\) with discrete row residual below \(.000001254+2.55(29)/(8n^2)\). For \(n\ge1000\), the inverse norm bound 5.77 of natural-profile/natural-radial-strata.md closes a log-scale barrier .0001 (the residual divided by one minus the residual, times 5.77, is below .000061). Thus \(a_i=nh_i\) at natural scaling lies between \(e^{-.0001}g(x_i)\) and \(e^{.0001}g(x_i)\). The established profile moment plus midpoint error gives \(n^{-1}\sum a_i^2<(3.643854+.002448+116/(8n^2))e^{.0002}<3.65\). The endpoint bound 1.10 and the three bounds \(1.075<a_i<2.56,\ n|\Delta a_i|<4.14,\ n\max S_0<1.78\) follow from small-grid.md and the extrapolated endpoint value 1.082089.

For \(n\ge1000\), global-scale-order21.md and the Newton bound \(H_n<1.210013\) give the required comparison at \(q\ge .495\). In the static oscillation argument of capacity-displacement-024.md, the raw overlap also has the lower bound
\[
 .38-2.56\left(\sqrt{2(3.65)q/n}+4.14 q/n\right).
\]
Indeed the negative mass of the perturbation in each raw row is at most half of \(a_i(\sqrt{2(3.65)q/n}+4.14q/n)\) by the signed-prefix and row norm estimates of cutoff-3000.md. Losing the negative masses of the two rows suffices. The exact ladder capacity-displacement-018.js consequently proves the gain for \(q\ge .18\) at every \(n\ge1000\), and for \(q\ge .176\) at every \(n\ge1500\).

## Integrate the estimates at the scale of the actual interpolation

It suffices to treat \(2000\le n\le3000,\ q\le z=.176\) and separately \(1400\le n\le3000,\ q\le z=.065\). The previous proof supplies all larger orders. Use \(A(t)=D+t(A-D)\). Partition the parameter interval into eight equal intervals. On each \([a,b]\) use the geometry of the perturbation through parameter \(b\). The total displacement \(q\), its prefix masses and the signed direction \(A-D\) used to differentiate remain the original ones.

Specifically, in the static scale enclosure use lower raw row sum \(1-b(2.56)(4.14)z/N\) and upper row sum \(1+b[(2.56)(4.14)z/N+2(2.56)(1.10)(.656)(z/N)^{2/3}]\). On each coarse pair of cells the subtracted negative row masses have an extra factor \(b\); the entry upper bound uses \(\min(1,\text{cell distance upper}+b\sqrt z)\). The bounds use \(1-.0002\), \(1/(1-.0002)\), and \(1/(1-.0001)\) on the profile factors; spatial quadrature loses \((4(2.55)+2.55^2)/(4N)\). These calculations give the eight rigorous raw entry bounds and raw overlaps in interpolation-ledger.json. They apply on each entire parameter interval and for every integer dimension in the relevant range.

Use the static scale extrema from those bounds to compute \(l,m,e,s,\alpha,V,\sigma\) on each interval. The perturbation terms in the row second-moment estimate, in the numerators and denominators of the two spatial scale-difference inequalities, and in the depth-dependent deleted row mass all acquire the same factor \(b\), since the corresponding entries of the matrix on the interpolation are exactly \(t\delta_d\), \(0\le t\le b\). In particular the removed mass is bounded in units \(1/n\) by
\[
 \min\{sr,\ v_{\max}^2(1.78r+b\,2.56^2\sqrt{2rz})\}.
\]
The two-edge injection starts at depth 140 with order upper bound 3000. All entries and minor bounds are rounded outwards. At each depth the centered and uncentered bounds follow the exact recurrences of cutoff-3000.md.

In the five-minor polynomial for the directional derivative use the original \(\rho=\sqrt{z/N}\), \(\beta=\sqrt{1.312}(z/N)^{1/3}\) and explicit powers \(t^i\). Each coefficient now uses only the uniform constants on its parameter interval. Integrate a term with coefficient \(c_i\) as \(c_i(b^{i+1}-a^{i+1})/(i+1)\). The exterior charges in cutoff-425000.md are pointwise bounds for the same derivative: variation of the exterior scale multiplying the residual, the endpoint omitted from the spatial sum, the recovered column-square-norm term, and the two positive recovered bands. Integrate their constant majorants on each interval with factor \(b-a\). The nonnegative perturbative corrections discarded in the latter two bands have their sign for every \(t\in[0,1]\). The separate capacity gain uses the scale lower bound at the final endpoint, with no time averaging.

| Lower order \(N\) | \(z\) | Integrated error at most | Endpoint scale squared at least |
|---:|---:|---:|---:|
| 2000 | .176 | 1.0641343 | 1.1169167 |
| 1400 | .065 | 1.1083789 | 1.1317659 |

Both differences exceed \(1/256\). Combining the first row with the capacity range proves the unrestricted assertion. Replay with `node capacity-displacement-018.js` and `node interpolation-ledger.js natural-profile/profile.json`. This is a mathematical proof with executable rational inequalities. The registered infinite Lean theorem still includes the lower orders.
