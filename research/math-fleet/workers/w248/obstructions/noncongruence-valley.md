# The modular group relations allow a strict valley in the same full group at level 13

Let $H=\mathrm{SL}_2(\mathbb F_{13})$ and $S=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$. The registered upper unipotent $T$ and the two alternative matrices below give the following results for the undirected generating set $\{S,S^{-1},T,T^{-1}\}$ or its indicated replacements.

| Translation matrix | Order | Layer 13 | Layer 14 | Layer 15 | Full histogram |
|---|---:|---:|---:|---:|---|
| Registered $\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ | 13 | 102 | 24 | 4 | Unimodal |
| $V=\left(\begin{smallmatrix}6&10\\9&0\end{smallmatrix}\right)$ | 14 | 254 | 252 | 254 | Strict valley |
| $W=\left(\begin{smallmatrix}7&10\\9&0\end{smallmatrix}\right)$ | 7 | 254 | 252 | 254 | Strict valley |

Each marking generates all $2184$ elements of $H$. In each case $S^2=-I$ and $(S V)^3=-I$ or $(S W)^3=-I$ as appropriate. More explicitly, the determinant of either alternative is $-90\equiv1\pmod {13}$ and the trace of the respective product with $S$ is one. Its characteristic polynomial is $X^2-X+1$, implying its cube is $-I$ by Cayley–Hamilton. These are genuine finite quotients of the marked modular group.

The exhaustive check starts at $I$, right-multiplies every current-layer matrix by each of the four generators, and records each previously unseen matrix once. A separate loop enumerates all possible four entries and checks that every determinant-one matrix was reached. An independent calculation used a three-coordinate field chart and different matrix indexing. For $V$, the entire sequence from radius zero is

$$
1,4,11,20,32,40,52,72,92,124,158,212,254,254,252,254,228,120,4 .
$$

For $W$, its radii four and five instead have $30,42$. The original signed distances of all matrices for each of the three markings are preserved separately. [Matrix-set enumerator](https://github.com/tharunekam/math-work/blob/26f8b8946b54cf0fc08d8b3b84ec748d02184611/research/math-fleet/workers/w248/obstructions/altered-generators-at-13.js) · [Complete original distance labels and histograms](https://github.com/tharunekam/math-work/blob/890b6a7a5210c81a17aea7b18c79488fff376118/research/math-fleet/workers/w248/obstructions/altered-generators-at-13.json)

## The alternative markings are noncongruence quotients

Suppose the projective modular representation with $T$ mapping to the class of $V$ or $W$ factored through some $\mathrm{SL}_2(\mathbb Z/N)$. Its image is the nonabelian simple group $\mathrm{PSL}_2(\mathbb F_{13})$. By the Chinese remainder theorem the source is a direct product of prime-power factors. Their images are commuting normal subgroups of the simple target; exactly one is surjective, and the rest are trivial. In the surjective factor of level $p^e$, the kernel of reduction modulo $p$ is a $p$-group, so its normal image in the target is trivial. The center also maps trivially, leaving a surjection from $\mathrm{PSL}_2(\mathbb F_p)$. The cases $p=2,3$ have group order too small. For $p\ge5$, simplicity implies an isomorphism. The order $p(p^2-1)/2$ forces $p=13$. The image of the standard $T$ would therefore have projective order $13$, since its reduction modulo $13$ is a nontrivial unipotent. Both alternatives instead have projective order seven. [Simplicity of the finite projective special linear groups](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf)

Thus even a marking on exactly the expected abstract group, satisfying the modular group presentation and retaining its distinct central signs, may exhibit an interior strict valley. The registered unipotent marking at level $13$ has the first row of the table.
