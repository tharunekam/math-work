# Retaining common cut edges in the global-extremizer comparison

Fix a square-free global edge maximizer $H\subseteq Q_n$, with $n\ge1$,
$N=2^n$, density $\rho=2e(H)/(Nn)$, and $F(x)=d_H(x)-\rho n$.
The two-facet vertex-phase splice from the companion fleet investigation
gives a sharper arbitrary-cut comparison. For $U\subseteq V(Q_n)$ let
$a=e_H(U)$ and $b=e_Q(U)$ count internal edges, and let
$c=e_H(U,U^c)$ and $h=e_Q(U,U^c)$ count crossing edges.

Take an independent, uniformly random automorphic copy $H'$ of $H$.
Use $H'[U]$ and $H[U^c]$ inside their respective parts. Across the cut,
keep edges that belong to both $H$ and $H'$ and whose lower endpoint
has Hamming-weight parity equal to a single fair random bit. The lower
endpoint of a cube edge has smaller Hamming weight than its upper endpoint.
Opposite parallel edges of any square have opposite lower-weight parities.

This construction is square-free for every choice of the copy and the bit.
A face entirely within one part inherits square-freeness from that part.
In a one-versus-three split a full face would lie in the graph used on the
three-vertex side, because both crossing edges must be common. In a
two-versus-two split with the two vertices of each part adjacent, the
crossing edges are opposite and the parity rule keeps at most one.
If the vertices of each part are diagonal, all four edges cross and every
retained edge is common, precluding a full face.

The expected numbers of internal and crossing trial edges on the replaced
part and its boundary are $\rho b$ and $\rho c/2$, respectively. Global
maximality implies $a+c\ge \rho b+\rho c/2$. Applying the same comparison
to $U^c$ and using the known total edge count yields
$a\le \rho(b+h)-\rho c/2$. Substitution in
$\sum_{x\in U} F(x)=2(a-\rho b)+c-\rho h$ now gives

\[
\boxed{\left|\sum_{x\in U}F(x)\right|
\le \rho h+(1-\rho)c.}
\]

The coarea and cube-Laplacian argument in
global-extremizer-cut-fourier-bound.md applies with capacity $1$ on the
retained edges and $\rho$ on the others. The sum of squared capacities is
$(Nn/2)[\rho+(1-\rho)\rho^2]$. In uniform-normalized Walsh coefficients,

\[
\sum_{S\ne\varnothing}\frac{\widehat d_H(S)^2}{|S|}
\le n[\rho+(1-\rho)\rho^2].
\]

Together with the general top-order incidence bound, this bounds the
variance on orders $1\le |S|\le\lfloor\varepsilon n\rfloor$ or
$|S|\ge n-\lfloor\varepsilon n\rfloor$ by
$\varepsilon n^2(2\rho-\rho^3)$ for $0<\varepsilon<1/2$. The middle-order
variance and the unrestricted square-defect estimate remain unresolved.
