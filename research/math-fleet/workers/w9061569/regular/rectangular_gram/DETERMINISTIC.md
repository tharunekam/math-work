# A deterministic family separating the rounded cut bound from Gram positivity

Fix a positive integer $a\equiv2\pmod4$. For every sufficiently large binary prime power $q=2^t$, set $k=q-a$ and $N=q^2$. We construct a connected regular prescribed leave $L$ of degree $N-1-k(k-1)$ on $N$ vertices. It has $\lambda_2(L)=k-1$ and a rectangular zero-one incidence matrix $B$ satisfying
\[
BB^T=(k-1)I+J-L.
\]
Nevertheless, one cut violates the necessary rounded inequality for a genuine leave by $N^2/4$ in its scaled form.

## Additive directions

Use the additive group $V=\mathbb F_q^2$. Choose $k$ distinct finite slopes $u\in\mathbb F_q$. Each chosen direction has the form $U_u=\{(x,ux):x\in D_u\}$ for a binary linear subspace $D_u\subseteq\mathbb F_q$. Distinct directions intersect only in zero. Fix a binary two-dimensional plane $W$ and a linear projection $\phi:\mathbb F_q\to W$ acting identically on $W$. Choose each $D_u$ to contain $W$.

For $a\ge6$, write $a^2$ as a sum of exactly $a$ powers of two of size at least four. Indeed $a^2/4=(a/2)^2$ lies between $a$ and $2^a-1$, so its binary expansion uses at most $a$ terms. Splitting a power of two into two equal powers increases the count one at a time until there are $a$ terms. Multiply all terms by four. Use these $a$ sizes for $a$ truncated directions and use size $q$ for the other $k-a$. Any prescribed power-of-two size between $4$ and $q$ is attained by a subspace containing $W$. For large $q$ the required sizes and number of slopes are available. The total is
\[
\sum_u |U_u|=(k-a)q+a^2=k^2.
\]
For $a=2$ and $q\ge8$, use the three sizes $4,q/2,q/2$ and $k-3$ full directions. Their total is again $(q-2)^2$.

## The leave and its cut

Let $H$ join two vertices whose nonzero difference is in a chosen direction, and let $L$ be its simple complement. The degree of $H$ is $\sum_u(|U_u|-1)=k(k-1)$. Use all cosets of each $U_u$ as columns of $B$, with a one at each point of the coset. Every point lies in one coset per direction. Two distinct points share a coset exactly when their difference belongs to a direction, and then they share exactly one. Consequently $BB^T=kI+H=(k-1)I+J-L$. On the zero-sum space of $L$ this proves the eigenvalue bound $\lambda\le k-1$. Its degree exceeds $k-1$ by $N-k^2>0$, so $L$ is connected.

Take $S=\{(x,y):\phi(x)=0\}$, of size $m=N/4$. Every coset has exactly one quarter of its points in $S$, because each $D_u$ maps onto $W$. Thus $f=1_S-\tfrac14\mathbf1$ satisfies $B^Tf=0$ and $Lf=(k-1)f$. This gives equality in the spectral bound, and the Laplacian energy of $f$ is the cut size $b$. In particular
\[
N b=(N-k^2)m(N-m).
\]
For an actual simple $k$-regular $C_4$-free graph, W103's rounded cut inequality adds $r(N-r)$ to the right, with $r=km\bmod N$. Here $k\equiv 2\pmod4$, so $r=N/2$ and the missing term is $N^2/4$. The columns of this rectangular Gram representation have different sizes. The necessary inequality uses the integer counts of original neighbors in $S$.

W103 previously proved the rounded inequality and its unrounded spectral consequence in Lean. Its accompanying note also treats edge expansion and bipartite leaves. [W103 cut theorem](https://github.com/tharunekam/math-work/blob/b5edec9482d89d10e85eec5fe331bc15922c546c/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/excess-spectral/LeaveCutEnergy.lean#L94) · [W103 note](https://github.com/tharunekam/math-work/blob/b5edec9482d89d10e85eec5fe331bc15922c546c/research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/factor-h2/excess-spectral/LEAVE_BAND.md)

## Order and examples

For the star parameter $n=N-k$ and $c=a-1/2$ one has
\[
N=k^2+2ak+a^2,\qquad
\sqrt n-k-c=\frac{a-1/4}{\sqrt{q^2-q+a}+q-1/2}>0.
\]
The difference tends to zero. In particular $\lfloor\sqrt n-c\rfloor=k$ for large $q$ at each such fixed offset. These are families of excluded prescribed leaves, so the unrestricted Ramsey statement remains open.

The Python verifier constructs all cosets for $(q,a)=(8,2),(16,6),(32,10)$. It checks every entry of the integer Gram matrix, each coset's share in $S$, and the actual cut count. At $q=8$ it gives $k=6$, $N=64$, a $64\times72$ incidence matrix and $b=336$. The necessary rounded bound is $352$.
