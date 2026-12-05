# Which quotient metrics can detect the original diameter?

For a finite group $G$ with a symmetric marking, let $D$ be its word diameter and $F$ its complete sphere of radius $D$. The smallest size of a transitive $G$-set whose Schreier metric has diameter $D$ is
\[
 \frac{|G|}{\max\{|H|:H\le G,\ \exists g\in G,\ gH\subseteq F\}} .
\]
Indeed fixing a starting point $x$ and an endpoint $y=gx$, the full set of group elements carrying $x$ to $y$ is the right coset $gG_x$. Their shortest group length is exactly the Schreier distance from $x$ to $y$. Its value is $D$ precisely when the entire coset belongs to $F$. Every candidate subgroup occurs as the stabilizer of the identity coset in $G/H$. This proves both directions. The same obstruction applies to a family of actions, however many are used, if the maximum of their projected distances is intended to detect a farthest matrix.

If $F$ itself is a coset of a subgroup, the formula simplifies to $|G|/|F|$. In the original signed modular marking, the complete sphere data give the following values.

| Level | Diameter | Size of last sphere | Largest admissible stabilizer | Minimum number of action states |
|---:|---:|---:|---:|---:|
| 5 | 9 | 2 | 2 | 60 |
| 6 | 8 | 4 | 2 | 72 |
| 10 | 12 | 6 | 2 | 360 |
| 33 | 22 | 6 | 4 | 7,920 |
| 109 | 32 | 8 | 2 | 647,460 |
| 257 | 40 | 2 | 2 | 8,487,168 |
| 552 | 46 | 2 | 2 | 55,959,552 |
| 840 | 50 | 4 | 4 | 92,897,280 |
| 984 | 50 | 4 | 4 | 158,699,520 |
| 1105 | 53 | 4 | 4 | 320,785,920 |
| 1155 | 51 | 2 | 2 | 638,668,800 |
| 1320 | 54 | 2 | 2 | 729,907,200 |

At levels 552, 1155 and 1320 the two farthest matrices are a central sign pair, so the only possible nontrivial stabilizer is $\{\pm I\}$. At 840 and 984 the four farthest matrices constitute a coset of a central Klein four subgroup. At 1105 they form a coset of a noncentral cyclic group of order four. Taking $A=441I$ and $B=268\operatorname{diag}(1,-1)$ gives $F=\{\pm A,\pm B\}=A\langle A^{-1}B\rangle$, and $(A^{-1}B)^2=-I$. At 109 the last sphere has eight matrices, but no subgroup of order exceeding two fits inside any of its translates. The exhaustive finite subgroup check starts with the identity and repeatedly closes under multiplication after adjoining each available element. It discards each branch that leaves the current translate. Since any subgroup of a finite group can be built by adjoining its elements, the search tests the maximal order exactly.

These examples complement the signed small-frame theorem, which reconstructs every truncated word distance at earlier prime-level radii using multiple actions on $O(p^2)$ states. At the displayed diameters the stabilizer obstruction forces much larger individual actions. All entries in the table concern the original, two-sign group.

[Complete signed matrices and witnessing subgroups](https://github.com/tharunekam/math-work/blob/de3f4a915e047a9fedb4948b1cb8cbd452931480/research/math-fleet/workers/w248/enumeration/terminal-stabilizer-certificates.json) · [Subgroup maximality checker](https://github.com/tharunekam/math-work/blob/d198ed91eb3fad8b5bd9f80f115afaf126cb9f9f/research/math-fleet/workers/w248/geometry/terminal_stabilizers.py) · [Original data for the six smaller levels](https://github.com/tharunekam/math-work/blob/f46c7de27eb7c2784fde074ec45cecbca0989102/research/math-fleet/workers/w248/enumeration/wide-six-original-runs.json) · [Large terminal spheres](https://github.com/tharunekam/math-work/blob/57479500801ce171a0567e1a1bd395122f8fe4b8/research/math-fleet/workers/w248/geometry/complete-terminal-spheres.md) · [Levels 984, 1176 and 1320](https://github.com/tharunekam/math-work/blob/37c64196e3d62ada3ffafa1f61dae7d495d11fbf/research/math-fleet/workers/w248/receipts/47520664295/mixed-1-original-archive.json) · [Earlier-radius signed frame theorem](https://github.com/tharunekam/math-work/blob/99af825ae767272fc976388c1417005ab4f5a99e/research/math-fleet/workers/w248/geometry/signed-prime-frame-distances.md)
