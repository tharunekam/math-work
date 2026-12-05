# Exact finite optimization of the neighbor-rank inequalities

Let \(G\subseteq Q_n\) be square-free, and orient the retained edges from even to odd and the missing edges from odd to even. Suppose this orientation is acyclic. Write \(D(x)=\deg_G(x)\) and \(\mu_d=\Pr[D(x)=d]\) for a uniform vertex. No unique sink condition is needed.

Choose a topological order. For an even vertex \(u\), order all its odd neighbors from earliest to latest. If \(uv\) is retained, the rank of \(v\) in this list is at least \(D(v)\). Indeed each other retained neighbor \(u'\) of \(v\) determines another odd corner \(w\) of their square. One of \(wu,wu'\) is missing, so \(w\) precedes \(u\) or \(u'\), and both precede \(v\). These \(D(v)-1\) vertices \(w\) are distinct. The retained neighbors of \(u\) occupy the last \(D(u)\) ranks. The identical argument at odd roots uses the reversed order.

For any nondecreasing test \(\phi:\{0,\ldots,n\}\to\mathbb R\), sum over retained edges in each direction between the shores to obtain
\[
 \sum_d d\phi(d)\mu_d
 \ \le\ \sum_d\mu_d\sum_{r=n-d+1}^{n}\phi(r).                                     \tag{1}
\]
In particular all upper-tail indicators satisfy (1). Conversely, those \(n\) indicator inequalities imply (1), since constants give equality and successive increments are nonnegative.

## The exact optimum

Put \(N=n+1\), \(C=n(n+1)/2\), and choose \(b\) to be the largest integer with \(b(b-1)\le C\). Then \(b(b-1)\le C\le b(b+1)\) and \(a=N-b\ge1\). The largest mean degree among **all probability laws satisfying (1)** equals
\[
                L_n=2n+1-b-\frac{C}{b}.
\]
Consequently \(G\) has at most \(\lfloor 2^{n-1}L_n\rfloor\) edges. In particular its normalized density is at most \(2-\sqrt2+O(1/n)\). Attainment by a probability law does not give a graph attaining the bound.

For the lower certificate in the linear program, let \(\mu_d=1/b\) for \(a\le d<b\), put \(\mu_b=a/b\), and use zero elsewhere. The probabilities sum to one and direct summation gives the claimed mean. The threshold \(k\) version of (1) is
\[
             \sum_{d<k}d\mu_d \ \ge\ \sum_d(d+k-N)_+\mu_d.
\]
There is equality for \(k\le a\). From \(k\) to \(k+1\) the two sides gain \(k\mu_k\) and \(\Pr(D\ge N-k)\) respectively. These are both \(k/b\) for \(a\le k<b\). For \(k>b\) the original left side of (1) at that upper-tail indicator is zero. This proves feasibility.

For the upper certificate take \(n\ge2\). Set \(\phi_d=0\) for \(d<a\), \(\phi_d=1\) for \(d\ge b\), and
\[
 \phi_a=\frac{C-b(b-1)}{ab},\qquad
 \lambda_k=\phi_k-\phi_{k-1}
       =\frac{C-k(k-1)}{k(k-1)(N-k)}
                \quad (a<k\le b).
\]
Here \(a<b\) for \(n\ge2\). The increments and \(\phi_a\) are nonnegative. To check the endpoint \(\phi_b=1\), sum the identity
\[
 \lambda_k=\tfrac N2\left(\frac1{k-1}-\frac1k\right)
            +\tfrac12\left(\frac1k-\frac1{N-k}\right).
\]
The result is \((N-1)(1/a-1/b)/2=1-\phi_a\).

Write \(q_k=k\lambda_k\) on \(a<k\le b\). Direct substitution gives \(q_k+q_{N+1-k}=2\) and \(q_{k+1}-q_k=-\lambda_k-\lambda_{N-k}\) whenever both \(q_k,q_{k+1}\) are defined. Also \(\phi_a=(b-1)\lambda_b\). Starting at \(k=a+1\) and taking differences now gives
\[
                    q_k=1-\phi_{k-1}+\phi_{N-k}
                       \qquad(a<k\le b).
\]
Indeed at the first index the right side is \(2-b\lambda_b=2-q_b=q_{a+1}\).

Define \(g(d)=d-d\phi_d+\sum_{r=n-d+1}^n\phi_r\). For \(1\le d<a\) its increment is 2. At \(d=a\) the increment is \(2-a\phi_a=b+1-C/b\ge0\). On \(a<d\le b\) the displayed recurrence makes its increment zero, and for \(d>b\) it remains zero because \(\phi_d=\phi_{d-1}=1,\ \phi_{N-d}=0\). Hence
\[
             g(d)\le g(a)=2a-a\phi_a=2n+1-b-C/b .
\]
Applying (1) gives \(\mathbb E D\le\mathbb E g(D)\le L_n\). The case \(n=1\) has \(L_1=1\) directly.

The scaled optimal laws have a simple limit. For \(b_0=1/\sqrt2\), \(a_0=1-b_0\), the law of \(D/n\) converges to density \(1/b_0\) on \([a_0,b_0]\) and an additional atom of mass \(a_0/b_0\) at \(b_0\). Its mean is \(2-\sqrt2\).

## Reproduction

Run `python3 acyclic_rank_lp.py` beside *pole_tournaments.py* and compare stdout with *acyclic_rank_lp.json*. The replay checks the edgewise ranks and both directed shore inequalities on all acyclic square-free orientations through dimension three. For each linear program it uses exact rational probabilities, test values and objectives.
