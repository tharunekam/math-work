# Transporting exact sparse-half certificates for the pentagon-light Vega graph

This checkpoint concerns the registered H1 step whose pentagon has mass at most one half. The input is a nonnegative mass vector of total one. In vertex order p0 through p4 and t0 through t7 write Q(s) for the sum of s(i)s(j) over ordered adjacent pairs. For a given w, define m(w) as the minimum of Q(s) over 0 ≤ s ≤ w with sum s = 1/2. The H1 conclusion is m(w) ≤ 1/25. The following bounds also hold without the symmetry, density and independence conditions in H1.

## Exact pointwise minimum

The feasible slice is nonempty and compact. Take a minimizer with the fewest coordinates strictly between their bounds. If i and j are two such coordinates, vary them by +u and −u until an endpoint is reached. The coefficient of u² in the energy is −2 when i and j are adjacent and zero otherwise, by symmetry and absence of loops. Some endpoint thus has energy at most the original value and fewer strictly interior coordinates. This contradiction proves that at most one coordinate is fractional. For each subset F of saturated coordinates and one outside coordinate j, the entire candidate is determined: set s=w on F, set s(j)=1/2−w(F), and set all other entries to zero. Keep precisely those candidates with 0≤s(j)≤w(j). A candidate with every coordinate at an endpoint is included using an unused zero selection. Since the chosen mass is one half and the capacity one, a positive-capacity unused coordinate exists in that case.

The program endpoint.py therefore returns the global minimum at each rational input using only integers; doubling all integer capacities makes a half-mass witness integral even for an odd total. The adjacency function encodes the registered 13-vertex graph. The score uses the ordered-pair convention throughout. Independently verify the displayed witness using its numerator vector and denominator.

## A certificate for a whole neighborhood

Let s attain m(w) and v be any other nonnegative unit mass vector. Keep a(i)=min(s(i),v(i)) and write d=1/2−sum(a). The discarded mass is at most the total variation distance TV(w,v)=sum(max(w(i)−v(i),0)). The remaining capacities v−a have total 1/2+d. Fill t=a+b with b=d(v−a)/(1/2+d), so t is feasible at v.

The two cross terms in Q(a+b) are each at most (1/2−d)d, and Q(b)≤d². Nonnegative coefficients give Q(a)≤Q(s). Consequently m(v)≤m(w)+d−d²≤m(w)+TV(w,v). Swapping w and v proves the absolute difference bound. Any rational center with m(w)<1/25 therefore certifies an entire closed ball of radius 1/25−m(w). Checking the distance requires only linear inequalities after choosing the signs. The formal Lean transport lemma in this directory targets the one-sided inequality with the actual clipped deficit.

## Three explicit neighborhoods

| Center, before normalization | Energy | Certified total variation radius |
| --- | ---: | ---: |
| Five 8s followed by eight 5s | 9/320 | 19/1600 |
| Thirteen 1s | 6/169 | 19/4225 |
| Five 1s followed by eight 2s | 11/441 | 166/11025 |

The first center has pentagon mass exactly 1/2. At this center an optimal numerator vector over 160 is (0,0,16,16,0,10,0,10,10,0,10,8,0). Its sparse-half certificate also covers strictly pentagon-light points at positive distance from the boundary. The remaining H1 domain is open research. No finite collection of the displayed balls has been shown to cover it.

Run `python3 endpoint.py` to reproduce all four control examples, including the independent exterior support with pentagon weight zero. The latter is a control for the code, since the registered H1 domain requires p4>0.
