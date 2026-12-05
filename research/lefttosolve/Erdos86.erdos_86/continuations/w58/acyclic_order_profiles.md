# One-shore order bounds and degree tails on the acyclic cube

Orient retained cube edges from even to odd and missing edges from odd to even. Let \(G\) be square-free and suppose this orientation is acyclic. For an odd vertex \(v\), and a total order on the odd shore induced by a topological order, define \(J_v\) on the \(n\) coordinate directions. Join \(i,j\) if \(v\oplus e_i\oplus e_j\) occurs before \(v\). Its retained directions form a clique. Indeed, if \(v\)'s two incident edges in a square are retained, both even corners come before \(v\). At least one of their edges to the other odd corner is missing, placing that odd corner before an even corner and hence before \(v\). Thus summing \(\omega(J_v)\) bounds the number of retained edges.

Maximizing the clique sum over **every** odd-shore order gives exactly 8, 20 and 48 in dimensions 3, 4 and 5. Each equals the actual acyclic graph optimum. This provides an independent finite upper calculation for dimension five using just 65,536 states. Given a subset of preceding odd vertices \(S\), the value \(h_v(S)=\omega(J_v)\) is the largest size of an axis set whose pairwise translated odd vertices all lie in \(S\). Enumerate all axis sets, tabulate their required subsets and take subset maxima. The optimum \(C(S)\) is zero for the empty set and otherwise the maximum of \(C(S\setminus\{v\})+h_v(S\setminus\{v\})\) over \(v\in S\). The recurrence follows by removing the last vertex.

Write \(D(v)\) for retained degree and \(k>(n+1)/2\) for an integer. Call \(v\) high if \(D(v)\ge k\) and low if \(D(v)\le n+1-k\). The exact table gives the maxima of three signed counts over acyclic square-free graphs. The columns count high minus low on all vertices, on odd vertices alone, and high odd vertices minus low even vertices, respectively.

| \(n\) | \(k\) | All | Odd | Cross |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 0 | 0 | 0 |
| 4 | 3 | 0 | 0 | 0 |
| 4 | 4 | 0 | 1 | 0 |
| 5 | 4 | 0 | 0 | 1 |
| 5 | 5 | 0 | 1 | 0 |

For the signed counts use the safe prefixes from *acyclic_prefix_dp.md*. When an odd vertex is placed, its degree equals its number of even neighbors already placed. When an even vertex is placed, its degree equals the number of its odd neighbors still to be placed. Each objective is therefore additive on prefix transitions, and invariant under cube isometries preserving both shores. Maximizing by the last step gives each table entry. The implementation adds one to each vertex's signed contribution, keeping every reachable score nonnegative, then subtracts \(2^n\) from the final score.

The witnesses in the receipt include complete vertex orders. Directions occupy consecutive blocks, with the direction bit omitted from the lower endpoint in each block.

- The square-free, acyclic four-cube with mask **6bd69bcd** retains five edges in each direction. This rules out induction requiring a direction with at most half its edges.
- The four-cube with mask **83c99381** has 13 retained edges. The empty face with edge IDs \(26,1,27,5\) remains empty in every square-free supergraph. In the same order, the faces with edge IDs \((24,8,26,12)\), \((8,0,9,1)\), \((27,19,31,23)\) and \((22,5,23,7)\) already have their three other sides. This rules out completion of all acyclic square-free graphs to graphs meeting every square.
- The four-cube **d6d2ea97** has one more high than low odd vertex at \(k=4\). The five-cube **e996e9166bb6c336966e** has one more high odd vertex than low even vertex at \(k=4\). These disprove the two separate one-shore versions of the total degree-tail inequality.

Run `node acyclic_order_profiles.js` and compare stdout with *acyclic_order_profiles.json*. All numbers are integers. Neither finite table proves a bound for larger dimensions.
