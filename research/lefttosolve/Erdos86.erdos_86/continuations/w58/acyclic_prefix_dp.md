# Acyclic parity orientations of square-free cubes through dimension five

Let \(Q_n\) be the graph on binary \(n\)-tuples. Orient a retained edge from even to odd parity, and orient a missing edge from odd to even. Among square-free edge sets with an acyclic orientation, the maximum numbers of retained edges are

| Dimension | Cube edges | Maximum retained | Safe labeled prefixes | Safe prefix orbits |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 12 | 8 | 193 | 26 |
| 4 | 32 | 20 | 27,535 | 348 |
| 5 | 80 | 48 | 432,265,849 | 261,356 |

Here and below, acyclicity means acyclicity of the orientation of **all** cube edges. No unique-sink condition is assumed.

## Orders and the recurrence

Every topological order of an acyclic orientation determines its retained edges exactly. A cube edge is present if and only if its even endpoint precedes its odd endpoint. A square is full if and only if both its even corners precede both odd corners. This is equivalent to some prefix containing both even corners and neither odd corner. Thus an order is admissible exactly when every prefix avoids that pattern.

Write \(V_0,V_1\) for the two parity shores. For \(E\subseteq V_0\) and \(O\subseteq V_1\), call \((E,O)\) safe if no square has both even corners in \(E\) and both odd corners outside \(O\). A safe state is reachable by placing \(O\) before \(E\). Its optimum \(F(E,O)\) counts retained edges between the vertices processed so far, with every previous state required safe. Its value is zero at the empty pair. For every other safe pair the optimum is the maximum over its safe predecessors.
\[
 \max\left(\{F(E\setminus\{v\},O):v\in E\}
 \cup\{F(E,O\setminus\{w\})+|E\cap N(w)|:w\in O\}\right).
\]
Adding an even vertex retains none of its edges to earlier odd vertices. Adding an odd vertex retains exactly its edges to earlier even vertices. Induction on the prefix length proves the recurrence.

For a fixed even set, put an edge between the two odd corners of each square whose even corners both belong to the set. Safety is equivalent to independence of \(V_1\setminus O\) in this graph. The executable tabulates independence by deleting the least set bit. The group of coordinate permutations and even translations has order \(2^{n-1}n!\) and preserves every transition and gain. Enumerate the least numeric even mask in each orbit and the least odd mask in each stabilizer orbit and transport both shores together. Deleting one even vertex lowers the minimum representative even mask, since the raw mask decreases from a minimum representative. Deleting one odd vertex at fixed representative even mask lowers the minimum stabilizer representative for the same reason. For a representative even mask every transporter taking it to itself lies in the stabilizer. These facts justify the evaluation order. At dimension five there are 151 even-mask orbits. The full-label checks in dimensions three and four separately enumerate all \(2^{2^n}\) vertex subsets, inspect every face directly and apply the unquotiented recurrence.

## Witnesses and bounds

The receipt lists one maximizing order and edge mask in each dimension. Coordinates are numbered from zero starting with the least significant vertex bit. Direction \(i\) occupies a block of \(2^{n-1}\) bits. The lower endpoint with coordinate \(i\) removed indexes each block. The verifier recovers the witness graph from its order, counts edges, tests every square, and runs a topological sort of its parity orientation. The witnesses also admit a closed form in every dimension \(n\ge2\). List the pairs of vertices with common higher \(n-1\) bits in descending numerical order and place the even vertex first within each pair. This retains every edge in direction zero and half the edges in each other direction. Indeed in a positive direction \(j\), the endpoint with bit \(j=1\) precedes its neighbor regardless of all other bits, so its parity determines retention. Flipping any other bit reverses that parity, and the two parallel \(j\)-edges of any square cannot both be retained. Every square has a positive direction. This gives \((n+1)2^{n-2}\) edges. The upper bound here is established only through dimension five.

For any square-free graph on \(Q_n\), \(n\ge5\), take a uniform coordinate five-face. Its expected number of retained edges is \(80p\), where \(p\) is the edge density. An acyclic restriction has at most 48 edges (the local parity convention may reverse every arc). The published finite five-cube bound and the W58 five-cube catalogue give 56 in general. Hence the probability that the restriction contains a directed cycle is at least \(\max(0,10p-6)\). Any set of arcs meeting every directed cycle must have density at least \(\max(0,10p-6)/80\), since its expected size on the random face is 80 times its density. This last consequence uses the separate upper bound of 56 for unrestricted square-free five-cubes.

## Replay

Compile and compare the complete output as follows.

```sh
c++ -O3 -std=c++20 -Wall -Wextra -pedantic acyclic_prefix_dp.cpp -o acyclic_prefix_dp
./acyclic_prefix_dp > actual.json
cmp actual.json acyclic_prefix_dp.json
```

The optimum is an exhaustive computer calculation. As a separate check, testing every parity orientation in the existing catalogue of 39,747 classes with 54 edges, 546 with 55, and 11 with 56 found a directed cycle in each class. That check only concerns those three sizes. A separate implementation of the symmetry-reduced recurrence agreed on every table entry reported above and every witness.
