# Square products at actual critical order

Let the two Ramsey-critical factors have side \(N=R(k,k)-1\). Colors on their row and column pairs may be arbitrary. Color each remaining unordered pair independently and uniformly. A red set of \(2k\) cells with distinct rows and columns prevents a successful product, regardless of all prescribed edges.

For a fixed labeled transversal and a random second one, write \(J\) for the number of shared cells. Let \(a_j\) count simple labeled graphs on \(j\) vertices with no isolated vertex, including \(a_0=1\). By restriction to the vertices incident to an edge, \(2^{\binom J2}=\sum_j\binom{J}{j}a_j\). The probability of containing a fixed \(j\)-subset of cells in the first transversal is \((t)_j/[(N)_j(M)_j]\), where \(t\) is the transversal order. Thus the exact relative variance for the red-transversal count equals

\[
V=\sum_{j=2}^t a_j\binom tj\frac{(t)_j}{(N)_j(M)_j}.
\]

The zero-hit probability is at most \(V/(1+V)\) by Cauchy–Schwarz. Each positive summand decreases as either dimension grows, so any certified lower bound for a critical side gives an upper probability bound. The script reconstructs \(a_j\) and the entire rational variance with integer arithmetic. It independently checks 29 small matching profiles by enumeration and all five colorings families in the rectangle sizes \(2\le N,M\le3\), including all 262,144 fair assignments on the \(3\times3\) square for each \(t=2,3\). At \(t=3\), exactly 117,649 assignments contain no red transversal.

With \(t=2k\) and the finite Erdős first-moment and alteration input values staged at commit 3c4a7533157c3903de72d1d426a4519e4c3d85d9, the resulting upper bounds are \(2^{-11}\) at \(k=10\), \(2^{-55}\) at \(k=32\), \(2^{-119}\) at \(k=64\), and \(2^{-247}\) at \(k=128\). The JSON contains every index from 2 through 128 and flags rectangles too small for a transversal. The exact-overlap script is an independent computational check. Its input family and the separate Lean uniform estimate have their own strict compilation gates.

For the uniform estimate, split the overlap size at \(t/2\). When \(j\ge t/2\), \(\binom tj\le2^t\le4^j\). For smaller \(j\), the bound \(\binom tj\le t^j\) is absorbed by the saving in the correlation exponent since \(t\le4\cdot2^{\lfloor t/4\rfloor}\). This gives \(\binom tj2^{\binom j2}\le(4\cdot2^{\lceil t/2\rceil})^j\). The staged integer second-moment estimate implies, for every \(k\ge2048\),

\[
\Pr[\text{the completed critical square avoids a monochromatic }2k\text{-clique}]
 \le 8(1024/k)^2 .
\]

This tends to zero uniformly in the fixed row and column colors. The estimate leaves open both existence of exceptional completions and the effect of correlated edge assignments. The parent limit and its value remain open.
