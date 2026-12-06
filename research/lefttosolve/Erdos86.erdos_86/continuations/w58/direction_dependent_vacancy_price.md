# A sharp empty-square price for direction-dependent ordered counts

Fix any order on the $n$ axes and any base vertex, identified with zero. In direction $i$, let the edge indicator be $g_i(a,b)$, where $a$ and $b$ count the ones strictly before and strictly after $i$. The tables $g_i$ can be unrelated. Let $p,v,f$ be normalized edge density, empty-square density and full-square density, respectively.

If $f=0$, then $2p+v\le 1+O(n^{-1/3})$, with an absolute constant uniform over all the tables. Every point $2p+v=1$ with $0\le p\le1/2$ is attained in the limit by the common-table examples in `ordered_vacancy_price.md`. The proof below works on each central exterior Hamming layer. In particular any square-free sequence of these profiles with asymptotic density $1/2$ has vanishing vacancy.

## Layer estimate

Write $p_{i,t}$ for the mean of row $i$ on the $t$-subsets of the other $n-1$ axes, and put $p_t=n^{-1}\sum_i p_{i,t}$. For a square in directions $i<j$, select the set of its $t$ one-bits on the $M=n-2$ other axes uniformly. Denote the resulting chance of an empty square by $v_{ij,t}$ and its uniform average over $i<j$ by $v_t$.

Suppose $M/3\le t\le2M/3$, $n\ge8$, and $16\le d\le n$. Then
$$
p_t+p_{t+1}+v_t
\le1+\frac{16}{\sqrt d}+\frac{64n}{d^2}+\frac{16(d+1)}{n-1}. \tag{1}
$$

Put $\theta=t/M$. Index directions from $1$ to $n$. For a row put $u_i(z)=g_i(z,t-z)$ and $w_i(z)=g_i(z,t+1-z)$, extending the tables by zero off their domains. If the other marked direction is later, the two edges have indicators $u_i(Z_i),w_i(Z_i)$. If it is earlier, they have indicators $u_i(Z_i),w_i(Z_i+1)$. Here $Z_i$ counts ones before $i$ off both marked axes. Use $s=0$ for later and $s=1$ for earlier. The corresponding mean of $Z_i$ is $\theta(i-1-s)$.

Call orientation $s$ occupied at $i$ if $u_i(z)w_i(z+s)=1$ for some integer within $d/8$ of $\theta(i-1-s)$. Keep internal axes $i$ with $i-1,n-i\ge d$. For internal $i<j$ with $j-i-1\ge d$, occupancy of $0$ at $i$ and $1$ at $j$ would give a full square. Indeed write $A=i-1,B=j-i-1,C=n-j$ for the three unmarked interval lengths. If $(k,l)$ witness the two occupancies, the required counts in these intervals are $k,l-k,t-l$. They differ from their respective means $\theta A,\theta B,\theta C$ by at most $d/8,d/4,d/8$. All are feasible simultaneously.

Take $c$ to be the largest internal axis occupied in orientation $1$, or $0$ if none exists. Assign orientation $s_i=0$ to internal axes before $c$ and $s_i=1$ to those after $c$. Discard the endpoints and the internal axes $c-d,\ldots,c$. There are at most $3d+1$ discarded axes. With $c=0$, use orientation $1$ throughout the internal axes. Every remaining axis is unoccupied in its assigned orientation. For each remaining separated pair $i<j$ at least one actual orientation agrees with its assigned orientation. The fraction of pairs touching discarded axes or with $j-i-1<d$ is at most $8(d+1)/(n-1)$.

## Moving one count while leaving the other fixed

For a remaining separated pair let $K_A,K_B,K_C$ be the ones in the three intervals above, so $(Z_i,Z_j)=(K_A,K_A+K_B)$. This joint law changes in total variation by at most $9/\sqrt d$ when either one of its two coordinates is shifted by one.

To shift $Z_j$, mark one designated bit from each of intervals $B,C$. Conditional on all interval counts, the chance of observing $(1,0)$ at those bits is $W=(K_B/B)(1-K_C/C)$. Its mean is $\theta(1-\theta)M/(M-1)\ge2/9$. Each interval fraction has standard deviation at most $1/(2\sqrt d)$ under hypergeometric sampling. Consequently $\mathbb E|W-\mathbb EW|\le2/\sqrt d$, by first comparing $W$ with $\theta(1-\theta)$. The joint count law conditioned on $(1,0)$ is within $9/(2\sqrt d)$ of its original law by the density $W/\mathbb EW$. The same holds for $(0,1)$. Swapping the designated bits bijects these two conditional laws while shifting $Z_j$ by one and keeping $Z_i$ fixed. The triangle inequality proves the claim. Designated bits in $A,B$ similarly shift only $Z_i$.

For row $i$ let $H_i=\mathbf1_{\{u_i(Z_i)=w_i(Z_i+s_i)=0\}}$ be its assigned zero pair, whether or not its assigned orientation is the one in the actual square. Unoccupancy implies its assigned double-one probability is at most $64n/d^2$. Indeed the actual mean of $Z_i$ differs from the assigned center by at most one, its variance is at most $n/4$, and $d/8-1\ge d/16$.

The lower edge $u_i(Z_i)$ has mean within $1/\sqrt d$ of $p_{i,t}$. The actual upper edge likewise has mean within $1/\sqrt d$ of $p_{i,t+1}$. To see either bound, in the row-level sample on $n-1$ coordinates condition the other marker to be zero or one in its respective level. Within the block before or after $i$ the row is symmetric. If that block has size $q\ge d$, the covariance of a row flag with the bit equals its covariance with the block fraction. It has magnitude at most $1/(4\sqrt q)$. Each conditioning event has probability at least $1/4$ for the central levels above. Replacing the actual upper argument by $Z_i+s_i$ costs at most another $9/\sqrt d$, by the joint shift estimate. Hence
$$
\mathbb E H_i\le1-p_{i,t}-p_{i,t+1}+11/\sqrt d+64n/d^2.            \tag{2}
$$

Suppose the actual orientation of $i$ agrees with its assignment, and denote the actual orientation of $j$ by $s'_j$. For binary indicators the pointwise bound
$$
2\mathbf1_{\{u_j(Z_j)=w_j(Z_j+s'_j)=0\}}
\le 1+H_j+w_j(Z_j+s_j)-w_j(Z_j+s'_j)
$$
follows from $2\mathbf1_{\{a=b=0\}}\le2-a-b$ and $1-a-b\le\mathbf1_{\{a=b=0\}}$. Multiply by $H_i$ and average. Since $H_i$ depends only on $Z_i$, the difference of the two upper-bit terms costs at most $9/\sqrt d$ by the joint shift. Since $H_iH_j\le H_j$, this gives $2v_{ij,t}\le\mathbb E H_i+\mathbb E H_j+9/\sqrt d$. The case that the actual orientation of $j$ agrees uses the opposite coordinate shift.

For good pairs, insert (2) for both axes. For discarded or close pairs use $2v_{ij,t}+\sum_{h=i,j}(p_{h,t}+p_{h,t+1})-2\le4$. Averaging and dividing by two proves (1).

## Global, perturbed and windowed forms

For a uniformly sampled square $T\sim\mathrm{Bin}(n-2,1/2)$ and $v=\mathbb E v_T$. Also $2p=\mathbb E(p_T+p_{T+1})$, since an edge of a uniform square is a uniform host edge. The probability that $T$ is noncentral is at most $9/(n-2)$ by Chebyshev. Thus (1) bounds $2p+v$ with an additional error $18/(n-2)$. Choosing $d=\lceil n^{2/3}\rceil$ gives the asserted rate for sufficiently large $n$. On any central interval of $w$ consecutive layers the mean of $2p_t+v_t$ obeys (1) with an additional $1/w$ by telescoping the endpoint terms.

Direction-dependent ordered profiles are closed under coordinate restrictions: fixing outside coordinates shifts the two arguments of each remaining table by constants depending on that axis. Define $\varepsilon(b)$ as the absolute layer and noncentral errors above with $d=\lceil b^{2/3}\rceil$, or use the trivial error $2$ in small dimensions. On a uniform $b$-face the chance of any full square is at most $\binom b2 2^{b-2}f$, and both $p$ and $v$ are unbiased under restriction. It follows, for $2\le b\le n$, that
$$
2p+v\le1+\varepsilon(b)+2\min\{1,\binom b2 2^{b-2}f\}.             \tag{3}
$$
In particular $f\to0$ is enough for the sharp limiting price along growing dimensions. For a square-free graph differing on a fraction $\eta$ of host edges from such profiles, apply (3) to the approximants with $f\le4\eta$ and add $6\eta$ for the two density terms. Taking $b\to\infty$ slowly gives $2p+v\le1+o(1)$ whenever $\eta\to0$.

The result uses the same ordering for every row. No density-preserving restriction to this class is known for unrestricted square-free graphs.

Run `node direction_dependent_vacancy_price.js` and compare stdout with `direction_dependent_vacancy_price.json`. The replay checks the two conditioning bijections on 1,487 three-interval laws and enumerates all direction-dependent count tables through the four-cube. The finite census permits nonzero finite-size error in the asymptotic price.
