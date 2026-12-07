# Both endpoint separations are necessary

On fifteen labels, dropping either endpoint-separation hypothesis of the registered Erdős 107 H2 statement permits a table for which no negative-five terminal pair reaches any positive-four terminal pair. These examples keep the complete one-change packet law, the four fixed middle signs, both chain-length exclusions and a genuine negative five-chain. Reachability uses all three original edge families, with no bound on path length.

| Omitted separation | Negative-five terminal pairs | Pairs reachable from those seeds | Positive-four terminal pairs | Violating chain pairs |
|---|---:|---:|---:|---:|
| Positive three and negative five | 9 | 25 | 17 | 68 |
| Positive four and negative four | 3 | 18 | 15 | 29 |

Labels start at zero. In the first example the positive chain (0,7,10) and the negative chain (0,1,2,3,10) share endpoints. In the second example the positive chain (0,6,10,14) and the negative chain (0,1,11,14) do so. The surviving separation hypothesis holds for every pair of chains in its example.

Run `node separation-examples.mjs` to check the two 455-bit tables. The verifier enumerates their chains from the literal orientations, checks every packet and reconstructs all directed edges before breadth-first search. The statements and the three edge families are the work of the authors of the canonical reduction. [Canonical parent](https://github.com/lefttosolve2/open-math-agents/blob/c9e499348f293a46a04f8d76c677b780306c2cf3/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.lean)
