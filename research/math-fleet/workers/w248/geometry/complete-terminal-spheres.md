# Complete last spheres at levels 1105 and 1155

Write $D=\operatorname{diag}(1,-1)$, and use the original four signed generators for all distances. The full Cayley graph at $1105=5\cdot13\cdot17$ has 1,283,143,680 vertices. Its unique maximum sphere size occurs at radius 39 and its diameter is 53. At $1155=3\cdot5\cdot7\cdot11$ the corresponding numbers are 1,277,337,600 vertices, peak radius 39, and diameter 51.

The last sphere at level 1155 consists exactly of $76I$ and $-76I$. At level 1105 the last three spheres have an explicit description. Write $H_d$ for its signed sphere, $N(A)$ for all four one-step neighbours of the elements of $A$, and $I$ for the identity matrix.

| Radius | Complete signed sphere | Cardinality |
|---:|---|---:|
| 53 | $\{\pm441I,\ \pm268D\}$ | 4 |
| 52 | $N(H_{53})\ \cup\ \{\pm242D\}$ | $12+2=14$ |
| 51 | $\big(N(H_{52})\setminus(H_{52}\cup H_{53})\big)\ \cup\ \{\pm463D\}$ | $30+2=32$ |

Each of $\pm242D$ and $\pm463D$ is a strict four-direction local maximum; neither member of either pair can extend to the global diameter along a geodesic starting at the identity. The complete description combines the two genuine finite breadth-first censuses with the exact projection/lift argument. A shortest projective word for any mixed scalar or displayed diagonal class has a rotation, since its class is outside the cyclic translation subgroup. Flipping that rotation reaches the opposite signed lift at the same length. In particular their two signed radii agree exactly with the recorded projective ones.

At 1105 the mixed scalar 441 was measured at 53, and the three antidiagonal classes with parameters 268, 242 and 463 have rotation neighbours of radii 53, 52 and 51, respectively. These rotation neighbours are the classes of the corresponding diagonal matrices. At 1155 the mixed scalar 76 likewise has radius 51. The full histograms give the terminal and penultimate cardinalities independently. Direct integer matrix multiplication gives the counts of distinct neighbours in the table. In any graph a neighbour of a radius-$d+1$ vertex has radius at least $d$; after deleting complete higher spheres, it must have radius exactly $d$. The extra pairs are distinct from these neighbourhoods. Thus the numbers exhaust the displayed spheres.

At level 1105 the same exhaustion process identifies 58 vertices in radius 50 against the 66 in the genuine full histogram. Its remaining eight members require additional data. Below are the 50 elements of the three completed spheres as explicit four-entry matrices modulo 1105; the enumeration follows the radius-descending construction above.

[Full level-1105 census with all mixed scalar and negative-unity cells](https://github.com/tharunekam/math-work/blob/57efde00458af2c057a4607fd48943dc714469d7/research/math-fleet/workers/w248/enumeration/odd-1105-full-and-root-cells.json) · [Full level-1155 census](https://github.com/tharunekam/math-work/blob/a14911f13a56c6e938c926e6d3d7e9cf79b56db4/research/math-fleet/workers/w248/enumeration/high-composite-1155-physical.json) · [Explicit four-entry matrix data](https://github.com/tharunekam/math-work/blob/b4a48c0125fc9e2cb99af4bae44cd3b0fc27e6bd/research/math-fleet/workers/w248/enumeration/1105-three-last-spheres.json)

## Two further complete last spheres from the independent hosted computation

The untouched workflow archive for four even levels contains full and projective sphere counts and separately measured distances of every mixed scalar class. Each original histogram was reconstructed independently from the archived projective and correction profiles and checked against the exact group order.

| Level | Group order | Peak radius | Diameter | Entire signed terminal sphere |
|---:|---:|---:|---:|---|
| 552 | 111,919,104 | 34 | 46 | $\{\pm139I\}$ |
| 840 | 371,589,120 | 37 | 50 | $\{\pm349I,\ \pm391I\}$ |

At both levels the central pairs displayed exhaust the measured terminal count, by the same rotation sign-flip argument. The same job found $\pm99I$ in the eight-member diameter-44 sphere at level 280 and $\pm125I$ in the eight-member diameter-48 sphere at level 744.

[Untouched original ZIP in a content-verified envelope](https://github.com/tharunekam/math-work/blob/9efa28423eb44ed203ad337498dcc4994b111ef2/research/math-fleet/workers/w248/receipts/47520664295/mixed-0-original-archive.json)
