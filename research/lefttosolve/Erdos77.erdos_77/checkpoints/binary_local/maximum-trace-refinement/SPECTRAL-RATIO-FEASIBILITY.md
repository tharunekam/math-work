# Spectral feasibility when the ratio bound is attained

Suppose $q\ge3$, $D>0$ and $q^2D=(q-1)m$ in the exact ratio budget. Both sums in that budget must vanish. Thus $M_{uv}=D$ off the diagonal, and every vertex saturates a degree ceiling in at least one color. Reversing the poles in $M_{uv}$ shows that all red degrees have the same value $d$. Reversing the colors if necessary gives $d=qD$. If vertices $u,v$ are adjacent they have $d-D-1$ common red neighbors, while nonadjacent pairs have $d-D$. The graph is strongly regular with these parameters.

Let $A$ be the adjacency matrix and restrict to the $m$-dimensional orthogonal complement of the all-ones vector. The common-neighbor counts give $A^2+A=DI$ on this subspace. Its real symmetric operator $2A+I$ therefore has eigenvalues $\pm\sqrt{4D+1}$. If their multiplicities are $f,g$, then its trace gives
\[
m-2d=(f-g)\sqrt{4D+1}.
\]
Here $m-2d=-q(q-2)D/(q-1)$ is nonzero, so the square root is rational and therefore an odd integer $h$. These are the standard strongly regular graph eigenvalue and multiplicity constraints, applied to the two-color counts. [Brouwer and Haemers, *Spectra of Graphs*, §9.1](https://aeb.win.tue.nl/2WF02/spectra.pdf#page=126).

Since $\gcd(q-1,q^2)=1$, the relation $(q-1)m=q^2D$ gives $D=(q-1)e$ for an integer $e$. Now $h\mid q(q-2)e$. Also $\gcd(h,D)=1$ because $h^2-4D=1$, and hence $\gcd(h,e)=1$. It follows that $h\mid q(q-2)$ and $4D+1\le q^2(q-2)^2$.

For $q=34$, the only nontrivial odd divisor of $q(q-2)=1088$ is 17, giving $D=72$, which is not divisible by $33$. Thus exact equality is impossible at this ceiling for every positive $D$. For $q=25$, the divisor and multiplicity tests leave the single candidate $h=575$, $D=82656$, $N=2152501$. Feasibility of its integer parameters does not supply the graph. For $q=3$ the remaining parameters are $D=2,N=10$ with degrees 3 and 6, realized by the Petersen graph and its complement.
