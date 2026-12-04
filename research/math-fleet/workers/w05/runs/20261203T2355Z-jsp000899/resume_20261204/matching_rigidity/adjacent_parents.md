# Degree sums for two adjacent diameter vertices

Let $A,B$ be opposite endpoints of a diameter of a finite planar set with $d$ distinct positive distances, and put $u=\deg(A)-1$, $v=\deg(B)-1$. Assume $u,v\ge1$. Let $s=1$ if $A$ and $B$ have a common diameter neighbor and $s=0$ otherwise. Then
\[
                         d\ge u+v-s .
\]
If $\max(u,v)\ge5$ and $\min(u,v)\ge3$, equality is impossible, so $d\ge u+v-s+1$.

Normalize $A=(0,0), B=(1,0)$ and the diameter to one. Any other diameter neighbor $P$ of $A$ and $Q$ of $B$ lie in the same open half-plane of $AB$. Indeed if distinct then the diameter segments $AP,BQ$ cross; opposite open half-planes make crossing impossible. If $P=Q$ then the assertion holds directly. Points at distance one from $A$ and at most one from $B$ lie within polar angles $[-\pi/3,\pi/3]$ about $AB$. The only one on the line $AB$ is $B$. The same conclusion holds with $A,B$ reversed. Fixing one neighbor on each side of the bipartite families therefore places both entire families in the same half-plane. Reflect to use the upper one.

Use increasing angle lists $\theta_1,\ldots,\theta_u$ and $\phi_1,\ldots,\phi_v$ in $(0,\pi/3]$ for the respective neighbors $P_i=(\cos\theta_i,\sin\theta_i)$ and $Q_j=(1-\cos\phi_j,\sin\phi_j)$. The squared cross distances are
\[
 G(\theta,\phi)=3-2\cos\theta-2\cos\phi+2\cos(\theta+\phi).
\]
They are strictly decreasing in each argument on this rectangle. For example $\partial_\theta G=-4\sin(\phi/2)\cos(\theta+\phi/2)$ is strictly negative except possibly at the terminal corner. Also $G(0,\phi)=1$, so all listed cross values are less than one. The only possible coincident sites are the shared equilateral vertex at $\theta=\phi=\pi/3$, giving the entry zero at the terminal corner exactly when $s=1$. A monotone path through the full matrix from its first to last entry has $u+v-1$ distinct values, of which $u+v-1-s$ are positive. The diameter is an additional length, proving the bound.

If equality holds, every such path exhausts all available squared lengths below one, including zero if present in the matrix. Consequently entries on any one antidiagonal are constant, since their rank on a path depends only on the sum of their indices. Put $x(t)=(1-\cos t,\sin t)^T$ and $J=\operatorname{diag}(1,-1)$. The identity
\[
                  G(\theta,\phi)-1=2 x(\theta)^T J x(\phi)
\]
gives $x(\theta_{i+1})^TJx(\phi_j)=x(\theta_i)^TJx(\phi_{j+1})$ whenever both successors exist. Assume $u\ge5,v\ge3$ after exchanging the parents if necessary. The two vectors $x(\phi_1),x(\phi_2)$ are independent because their first-to-second coordinate ratios $\tan(\phi_j/2)$ are distinct. Thus the equations for $j=1,2$ identify a single real linear map $T$ with $x(\theta_{i+1})=T x(\theta_i)$ for all $1\le i<u$. Its image contains the independent vectors $x(\theta_2),x(\theta_3)$, so $T$ is invertible.

The vector $x(t)$ belongs to the circle of center $b=(1,0)$ and radius one, which also contains the origin. The function $H(t)=|T x(t)-b|^2-1$ is a trigonometric polynomial of degree at most two. Its zeros include zero and $\theta_1,\ldots,\theta_{u-1}$, at least five different angles modulo $2\pi$. Since $e^{2it}H(t)$ is an ordinary polynomial in $e^{it}$ of degree at most four, $H$ vanishes identically. The image of the whole circle under $T$ is a full circle with center $b$: alternatively write $x=b+w$ for $|w|=1$. Subtract the identities for $w$ and $-w$ to get $(Tb-b)^TTw=0$ for all unit $w$; invertibility forces $Tb=b$. Then $|Tw|=1$ for all unit $w$, making $T$ orthogonal. A planar orthogonal map fixing the nonzero vector $b$ is the identity or the reflection in its axis. Both fix the first coordinate. The first coordinates $1-\cos\theta_i$ strictly increase along the source list, giving a contradiction.

## Consequences at eighteen sites

Suppose eighteen sites with no three collinear had just eight distances. From the previously proved diameter-degree bound for a minimum counterexample, each diameter vertex has degree at most $\lfloor(2d+4)/3\rfloor=6$. A diameter triangle has at most four leaves at each parent, as each parent already has two cycle edges. For two parents with $a,b$ leaves the present theorem gives $a+b\le7$, and equality would require a pair $4,3$, where the strict improvement applies. Thus each pair satisfies $a+b\le6$ and there are at most nine leaves. Equality in this last total forces exactly three at each parent. Counting the triangle itself, at most twelve nonisolated diameter vertices are possible in this branch.

For any odd diameter cycle of length at least five with leaves, two adjacent cycle parents share no diameter neighbor, since that would create a triangle in addition to the cycle. Writing $a,b$ for their leaf counts gives $a+b\le6$ at $d=8$. Equality with $\max(a,b)\ge4,\min(a,b)\ge2$ is excluded. These restrictions do not eliminate all such cycles or any general configuration with only small degrees.
