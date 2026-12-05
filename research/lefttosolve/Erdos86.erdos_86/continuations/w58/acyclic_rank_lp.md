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

## A local bound for unrestricted square-free graphs

The finite bound extends to a quantitative statement with no global acyclicity assumption. At a root \(x\) write \(R=\{i:x\text{ is retained to }x_i=x\oplus e_i\}\). Form a digraph on \(R\) with the arc \(j\to i\) whenever \(x_i\) is retained to \(x\oplus e_i\oplus e_j\). It has at most one arc per unordered pair by square-freeness. Define \(B_x\) to be the minimum number of backward arcs over all orders of this digraph. A directed cycle of \(\ell\) arcs lifts to a cycle of \(2\ell\) alternating retained and missing cube edges on \(\ell\) axes in the first two distance layers about \(x\).

Order first the unretained directions at \(x\), then \(R\) in order achieving \(B_x\). If \(i\) has rank \(r\) within \(R\), all but at most \(n-|R|+1\) of the retained edges at \(x_i\) supply incoming arcs at \(i\). At most \(r-1\) of those arcs come from earlier vertices. Thus
\[
 D(x_i)\le n-|R|+r+b_i,\qquad \sum_{i\in R}b_i=B_x,
\]
where \(b_i\) counts backward arcs ending at \(i\). For the increasing test in the upper certificate, put \(\Lambda_n=\max_{1\le j\le n}(\phi_j-\phi_{j-1})\). Sum over \(i\in R\), charging at most \(\Lambda_n b_i\) above the test at its full rank \(n-|R|+r\). Averaging over \(x\) counts \(D(y)\phi(D(y))\) at each \(y\), and gives
\[
               p(G)\le L_n/n+(\Lambda_n/n)\mathbb E_x B_x.                        \tag{2}
\]
In particular the bound \(L_n/n\) needs only acyclicity of every retained-direction link. The finite dual also gives \(n\Lambda_n\le8\) for \(n\ge2\). In fact \(0\le q_k\le2\) by its reflection identity, and \(\phi_a\le2/a\) by \(C\le b(b+1)\). Moreover \(a>n/4\), since \(b\ge3n/4+1\) would imply \(b(b-1)>C\).

Two explicit sampling consequences give bounded-dimensional witnesses. For \(2\le k\le n\), take a uniform root \(x\) and uniform \(k\)-set \(S\) of axes. The rooted link in this face is the induced subgraph of the original link on \(R\cap S\). A random order puts at most half its arcs backward on average, so its minimum is at most \(k(k-1)/4\). Apply (2) on each face and average, using preservation of mean edge density under random coordinate restriction. For \(\Lambda_k>0\) this gives
\[
 \Pr_{x,S}[\text{the induced link contains a directed cycle}]
 \ \ge\ \frac{4(p(G)-L_k/k)_+}{(k-1)\Lambda_k}.                                 \tag{3}
\]

Alternatively, roots whose links already have large \(B_x\) permit a direct sample. Suppose \(B_x\ge t n^2\), \(t>0\). Successively remove any vertex of current indegree less than \(tn/2\). If every vertex were removed, the removal order would have fewer than \(tn^2/2\) backward arcs. Hence a nonempty core remains with at least \(tn/2\) vertices and minimum indegree at least \(tn/2\). Take \(k\) with \(k(1-t/2)^{k-1}<1/2\) and \(n\ge4k/t\). In a uniform sample of \(k\) distinct core vertices, given one sampled vertex, the probability no other sample is an in-neighbor is at most \((1-t/2)^{k-1}\). This follows by sampling without replacement and using that the total core size is at most \(n\). With probability at least \(1/2\) the induced subgraph has positive minimum indegree and contains a cycle. A uniform \(k\)-set of all axes lies entirely in the core with probability at least \((t/4)^k\), by bounding each successive fraction using the core size and \(n\ge4k/t\).

For instance suppose \(p(G)\ge2-\sqrt2+\varepsilon\) and \(n\) is sufficiently large for \(L_n/n\le2-\sqrt2+\varepsilon/2\). Equation (2) gives \(\mathbb E[B_x/n^2]\ge\varepsilon/16\). Since \(B_x/n^2\le1/4\), at least an \(\varepsilon/8\) fraction of roots have \(B_x\ge tn^2\) for \(t=\varepsilon/32\). For the \(k,n\) above the joint probability of finding such a local alternating cycle in the sampled face is at least \((\varepsilon/16)(t/4)^k\). The cycle length is at most \(2k\).

## Reproduction

Run `python3 acyclic_rank_lp.py` beside *pole_tournaments.py* and compare stdout with *acyclic_rank_lp.json*. The replay also checks minimum feedback counts in all retained-direction links of all square-free cubes through dimension three, including the rooted sampling inequality (3). It checks the edgewise ranks and both directed shore inequalities on all acyclic square-free orientations through dimension three. For each linear program it uses exact rational probabilities, test values and objectives.
