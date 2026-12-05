# Recovering opposite-parity word lengths in the original graph

Delete the horizontal edges of the rooted graph (edges between vertices at equal distance from its origin). In each direction of a remaining edge use cost zero for an increasing step and one for a decreasing step. For a vertex $x$, let $k(x)$ be its least path cost from an endpoint of any horizontal edge. Then the least word length of parity opposite to the ordinary distance $h(x)$ is
$$ h(x)+1+2k(x). $$

Given a minimizing certificate starting at a horizontal endpoint $w$, take a shortest word to its same-height neighbor $v$, follow $vw$, and continue along the certificate. If there are $u$ ascents and $k$ descents in the continuation, then $h(x)=h(w)+u-k$. The length is $h(x)+1+2k$. Conversely any opposite-parity word has a horizontal edge since every other step switches height parity. Cut just after the last horizontal edge and replace the prefix before it by a shortest path to the same point. The result still has the required parity and has weakly smaller length. Its final vertical path is an admissible certificate. In particular the vertices having alternate delay exactly one are the upward closure of the horizontal endpoints. More generally each pair of additional letters corresponds to a necessary descent in this calculation. The argument works in arbitrary connected undirected graphs wherever both word parities are available.

For every odd original signed modular group the odd girth is exactly $g(1)$ and the first horizontal edge occurs at height $(g(1)-1)/2$. The former equality follows by vertex transitivity; a shortest closed odd walk contains an odd cycle. A horizontal edge at height $d$ closes an odd walk of length $2d+1$. Conversely on a shortest odd cycle through the identity, the two half-paths leading to the endpoints of its middle edge both minimize distance (otherwise one of the two resulting shorter closed walks is odd). All alternate delays are at most $g(1)$ by prepending the odd relation.

## Physical replay

The C++17 source enumerates each determinant-one matrix by its four entries, builds all four signed right-neighbor transitions, and computes separate BFS distances in the original graph and its parity double cover. A third calculation uses only the original distances and horizontal endpoints in a zero-one shortest-path search. For 1,540,440 original matrices and 3,080,880 cover vertices at all 29 odd levels from 3 to 59 inclusive, the independent parity-cover result equals $1+2k(x)$ point by point. Every directed translation cycle passes its parity count. Every sphere coefficient passes both the crossing formula and the cumulative transport formula. Finally the sum of cumulative discrepancies equals the difference in first moments and equals the total of $(g(x)-1)/2$.

The smallest observed delay-one fraction is $17/72$ at level 15. The largest normalized transport cost is $671/360$, also at level 15. The rows in measurements.csv give all exact integer numerators and denominators. The empirical table SHA-256 is 5097c3d181fc1ffba85a68775f7e188c18ca73283c094eab47378fabc17423af. The uniform exponential theorem in README.md uses congruence expansion independently of these finite computations.

```sh
g++ -std=c++17 -O2 -Wall -Wextra -Werror verify.cpp -o verify
./verify 59 > measurements.csv
```
