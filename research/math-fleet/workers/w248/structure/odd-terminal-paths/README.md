# Connected deficient paths arbitrarily far from the origin

The physical integral-matrix replay in verify.py uses the projective cubic Cayley graph of the modular group with rotation $s$ and translations $T,t=T^{-1}$. Center a path on its middle vertex by left translation. All the entries of all its vertices and their one-step neighbors have absolute value at most five for both paths below.

| Letters from the first vertex | Vertices | Distinct exterior neighbors | Exterior neighbors reached twice |
|---|---:|---:|---:|
| sTsTTTsTstst | 13 | 12 | 3 |
| TsTststtttstsTsT | 17 | 15 | 4 |

In both paths the induced graph has degrees $1,2,\ldots,2,1$. Each exterior vertex has a neighbor outside the closed neighborhood of the path. More strongly, the checked multi-source BFS through distance ten verifies that every vertex in each of its first ten layers has a successor leading by successive increases in distance all the way to layer ten. The second word is palindromic and centered at a vertex. The exact matrix involution $\theta:g\mapsto JgJ$, $J=\mathrm{diag}(1,-1)$, reverses this embedded path setwise. This example has connected support, no complete native hexagon, and the reflection symmetry of an actual sphere.

The entire one-neighborhood embeds unchanged modulo every $n>10$. Indeed two integral representatives in the box can become equal projectively only if one choice of sign makes all entry differences divisible by $n$, which forces equality over the integers. The congruence Cayley graph is a quotient by exactly the scalar signs in this projective comparison. For odd $n$ translate the second path on the left by $b_n=\mathrm{diag}(2,2^{-1})$. This commutes with $J$, preserving the rooted reflection symmetry. Any integral representative of its signed or projective class has lower-right entry of absolute value at least $(n-1)/2$, whereas a word of length $L$ has operator norm at most $\phi^L$, $\phi=(1+\sqrt5)/2$. All path vertices therefore have distance at least $\log_\phi((n-1)/2)-8$ from the identity. This supplies arbitrarily distant connected reflection-stable deficient patches in the actual projective congruence graphs at odd level.

The patches are local configurations; no claim is made that they are complete distance spheres about the identity. In particular inversion symmetry of the whole rooted sphere must be addressed. The separate signed simultaneous-conjugacy theorem in inversion-terminal-localization.md imposes a restriction on mixed-generator inverse-stable terminal sets.
