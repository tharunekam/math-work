# What the terminal criterion detects in four congruence quotients

For both even moduli tested, the first tail in which every component satisfies $\tau\le1$ begins **after** the quotient and full-group peak. At level 40 the threshold is seven steps after the peak. At level 194 it is four steps after. In two of the four computations an individual tail component actually grows on the first step of global descent.

| Modulus | Quotient peak radii | Full-group peak radii | First $\max_C\tau(C)\le1$ | First $\max_C\tau(C)=0$ | First suffix with summed Euler bounds $\le0$ | First suffix with all local Euler bounds $\le0$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4–6 | 4 | 7 | 8 | 7 | 7 |
| 40 | 17 | 17 | 24 | 24 | 23 | 24 |
| 193 | 28 | 28 | 33 | 33 | 30 | 37 |
| 194 | 28 | 28 | 32 | 32 | 29 | 30 |

The bound at radius $d$ applies to $h_{d+1}-h_d$. Every suffix threshold ranges over all nonempty tails beginning at $d\ge1$. At even level the homology criterion proves descent to the end once every component satisfies $\tau\le1$. Rank zero gives strict quotient descent and the full-group corollary. At odd level the two rank columns are measured thresholds. An odd-level deduction from the Euler bound must retain $J$. [Terminal criterion](../deep-theory/terminal.md) · [Full-group lift formulas](../deep-theory/layers.md)

## Local growth during global descent

At $n=40$, the largest component of $U_{17}$ contains 2,289 vertices of $L_{17}$ and 2,386 of $L_{18}$. It grows by 97. The other 201 components have combined change $-214$, giving the global change $-117$. Its rank after filling native hexagons is 1,716. All horizontal counts vanish.

At $n=193$, the largest component of $U_{28}$ contains 553,654 vertices of $L_{28}$ and 555,918 of $L_{29}$. It grows by 2,264. The other 20,232 components supply a change of $-26,155$, giving the global change $-23,891$. The largest component has $\tau=197,693$. These examples exclude a componentwise nonincrease argument for the peak steps of the two quotients.

At $n=194$, every component already has nonpositive actual change at the peak $d=28$. The computed sum of Euler upper bounds is still $127,288$, whereas the actual change is $-73,879$. The largest component has $\tau=92,764$.

## Horizontal covered pairs at odd level

At $n=193,d=28$, the 46,847 horizontal $s$-pairs in $L_{29}$ include 41,639 covered by complete native faces of $U_{28}$. The summed Euler upper bound is $430,053$. Subtracting the numerical value of $J$ still leaves $388,414$, so a better estimate of horizontal coverage alone cannot establish this step through the displayed bound. At $d=30$ the summed bound becomes negative throughout the remaining suffix, even with 21,686 covered horizontal pairs on that step.

At $d=33$ all components have $\tau=0$, and 143 of 169 horizontal pairs in $L_{34}$ are covered. Three components still have positive local upper bounds. One of them has $(V,E,F)=(20,21,2)$, $\tau=0$, $J=4$, and boundary sizes $10\to8$. The Euler bound is $+1$. Positive local bounds remain through $d=36$ while the summed bound stays negative. At $n=5$ the quotient maximum is a plateau at radii 4–6, with respectively 1, 2, and 2 covered horizontal pairs in the following layer. Both the first rank-one radius and the first suffix of nonpositive Euler bounds occur at 7.

## Graph, face and component conventions

Each graph uses $Q=\mathrm{SL}_2(\mathbb Z/n)/\{I,-I\}$ and the undirected right generators $s,t,t^{-1}$. Node order is the reviewed primitive-column quotient order. The unsigned byte at offset $v$ in the decompressed distance file gives the length of node $v$. The column rank is $\lfloor v/n\rfloor$ and its section parameter is $v\bmod n$. For every radius from zero through the quotient diameter, the program explicitly follows the edges whose two endpoints belong to $U_d$ and visits every connected component.

Put $r=st$. The three representatives $v,vr,vr^2$ in a left coset of $\langle r\rangle$ define one face with these three vertices and their right $s$-neighbors. The program counts the face once using the smallest of the three node indices. All six vertices must lie in the tail for the face to be complete. The two faces at the undirected pair $\{v,vs\}$ correspond to $v\langle r\rangle$ and $vs\langle r\rangle$. A pair is covered if either face is complete, and shared if both are complete. It contributes to $J$ if it is covered and both endpoints lie in $L_{d+1}$. The implementation verifies six distinct corners, exactly one incident face per $t$-edge and two per $s$-edge over the whole graph. This is the native-face convention of the terminal criterion throughout, including at the composite levels.

For each component the calculation checks $\beta=E-V+1$, $\tau=\beta-F\ge0$, and $\#\mathrm{covered}=3F-e_A$, where $e_A$ is the number of shared $s$-pairs. It also checks the exact degree identity in the terminal note. The reported upper bound for each nonzero radius is

$$
B_C=2\tau+e_A-F-2+b_0+J.
$$

Here $e_A-F=\beta_A-k$. The program verifies $|L_{d+1}\cap C|-|L_d\cap C|\le B_C$ in every component at every $d\ge1$. Radius zero is included to verify whole-graph sizes and face incidences. Its boundary has no predecessor, so its stored bound fields have no inequality interpretation.

## Reproduction and data

From this directory run the following command with a fresh output directory. It rebuilds the executable, runs exactly the four displayed moduli, and verifies both distance and component checks. The computation used a 512 MiB address-space limit per diagnostic process. The maximum child RSS, including compilation, was 116,804 KiB.

```bash
python3 run.py --output reproduced
```

The reference crosscheck contains the saved quotient histogram, both exceptional-fiber histograms, and the full-group histogram for each modulus. The C++ code checks all four before analyzing components. The Python driver also reconstructs the quotient histogram directly from the persisted bytes and checks it against the reference. It verifies nonincreasing maximal rank under successive tail inclusions. The full-group reference had already been compared against direct full-group BFS. [Reference receipt](../quotient/receipt.json)

Each radius JSON row contains exact aggregate counts and the multiset of component signatures. Distinct components with the same tuple share one row carrying their multiplicity. The `component_class_keys` array in the receipt records the complete tuple schema. Component vertex memberships can be reproduced from the distance table, reviewed indexing and induced adjacency.

- [Component and peak summaries](results/summary.json) · [Run receipt with checksums](results/receipt.json)
- [Per-radius counts for 5](results/radii-5.jsonl) · [40](results/radii-40.jsonl) · [193](results/radii-193.jsonl) · [194](results/radii-194.jsonl)
- [Distance tables for 5](results/distances-5.bin.gz) · [40](results/distances-40.bin.gz) · [193](results/distances-193.bin.gz) · [194](results/distances-194.bin.gz)
- [Runner](run.py) · [Graph and tail calculation](tails.cpp) · [Reviewed quotient indexing](quotient_index.hpp)

These four finite cases give explicit gaps and local counterexamples to componentwise descent at a peak. The registered assertion for general modulus remains open in this investigation.
