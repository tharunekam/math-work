# Independent review of the saturated quadratic bound

The proof in `saturated-quadratic.md`, SHA-256 `38b478ee327057058b2e985545fe4b9b008442207e65dc1e6f1f25771b16b5a2`, establishes the full conjectured *disk* for the subfamily $n=k$, $m>k$ satisfying $(1+k/(m-k))^k<2$, and for its transpose. It uses the previously derived matching-cost queue identity. The mathematical argument is sound.

For $n=k$, all $w_i=(1-u)^{-1}=w$. At $i\ge d$, multiplying the normalized recurrence by $i$ and subtracting $iQ_d(i-1)$ gives
$$
 (T+d(w-1))Q_d=(w/m)\{d\,iQ_d+i(i-d+1)Q_{d-1}\},
 \qquad (Tf)(i)=i(f(i)-f(i-1)).
$$
Both sides vanish at $i<d$. At $i=d-1$ the injection factor $i-d+1$ is zero, including $i=0,d=1$. At $i=0$ the difference term is defined as zero. The separately defined $Q_0$ equals one on the entire grid.

The $k+1$ falling factorials $p_\ell$ interpolate every function on $\{0,\ldots,k\}$. The diagonal of their triangular evaluation matrix is $\ell!$. Successive interpolation at $0,\ldots,d-1$ shows that the coefficients with $\ell<d$ vanish for $Q_d$. Direct subtraction gives $Tp_\ell=\ell p_\ell$. The product identity $ip_\ell=p_{\ell+1}+\ell p_\ell$ includes $\ell=k$, since $p_{k+1}$ vanishes identically on this exact grid. For $\ell\ge d-1$, $(i-d+1)p_\ell$ has nonnegative coefficients, and its potential degree-$d-1$ term vanishes. Thus the right side lies in the subspace on which the inverse is taken. All these claims hold for $d=k$.

For a multiplication polynomial $r$ with nonnegative coefficients in its action on the relevant basis vectors, let $g^\#=\sum_\ell |b_\ell|p_\ell$ when $g=\sum_\ell b_\ell p_\ell$. Nonnegativity of the multiplication matrix gives $N(rg)\le (rg^\#)(k)=r(k)N(g)$. Apply this to $r=i$ and to $r=i(i-d+1)$ on the stated supports. For $\ell\ge d$,
$$
 |\ell-d+dw|^2-d^2|w|^2=(\ell-d)^2+2d(\ell-d)\Re w\ge0.
$$
Hence the weighted coefficient norm of $w(T+d(w-1))^{-1}$ is at most $1/d$. Absorbing $(k/m)N_d$ on the left is legitimate at $m>k$, and yields $N_d\le [k(k-d+1)/(d(m-k))]N_{d-1}$. Iterating from $N_0=1$ gives the binomial factor. Evaluating at $k$ and summing leaves the deviation from 1 bounded by $(1+k/(m-k))^k-1$. The no-death reference factor has positive jump probability and finite nonzero $w^k$.

The inequality imposed in the reviewed text is strict. Its simple sufficient cutoff $m\ge k+2k^2$ implies $(1+k/(m-k))^k\le(1+1/(2k))^k<e^{1/2}<2$, so equality in that dimension cutoff is covered. The more precise threshold can also be written inclusively for *integer* dimensions. If $k\ge2$, $2^{1/k}$ is irrational, whereas $1+k/(m-k)$ is rational. Equality is then impossible. At $k=1$ the independent exponential minimum has a zero-free transform for all dimensions, including the possible equality $m=2$. A binomial upper bound equal to one by itself would not imply strict domination.

This establishes a sufficient dimension threshold of order $k^2$ for the saturated family. The general-$n$ transformation and a formal verification of the matching integral require additional work. No new compiler or catalog verdict is asserted.
