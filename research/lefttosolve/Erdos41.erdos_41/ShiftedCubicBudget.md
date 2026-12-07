# A cubic rank offset of one site per 1,200

For every integer $d\ge2^{20}$, every increasing ordinary B₃ row of $1200d$ nonnegative integers has some one-based index $j$ with
$$
 a_j>(j+d)^3 .
$$
It already suffices to test the deadlines at the 1,200 ranks $d,2d,\dots,1200d$: if they all held, monotonicity would give the physical caps used below. The conclusion applies to finite rows and to prefixes of infinite rows. This is an exact integer energy certificate with a mathematical scaling proof.

Two consequences use the displacement directly.

* If $m\ge524288$, apply the theorem to the row following its first $m$ sites with $d=2m$. At some $m<j\le2401m$ one has $a_j>(j+m)^3$.
* Suppose $a_i-a_1\le2i^3$ at every rank of a finite row, with $n\ge1201\cdot2^{20}=1259339776$. For **every** $q\ge2$ and every residue class, more than $n/1201$ sites are outside that residue. To see this, if $m$ sites remain and $k=n-m$ are omitted, their scaled, translated row satisfies $b_i\le(i+k)^3$. For $m\ge1200\cdot2^{20}$ use $d=\lfloor m/1200\rfloor$: the theorem forces $k>d$, hence $m<1200k$. If $m<1200\cdot2^{20}$ then $k>2^{20}$ by the hypothesis on $n$, which also gives $m<1200k$. See [the Fourier consequence](PrincipalPeakResidues.md).

## Exact model and dilation

Use the signed pair-sum energy inequality and its decreasing-test lower bound in [ClampedCubicWindows.md](ClampedCubicWindows.md). Set $N=1200$, smoothing length $H=1$ at unit scale and physical cap $B(i)=(i+1)^3$. The integer charge and symmetric ordered-pair weight are
$$
 \lambda_i=\min\left(10^{16},
  \left\lfloor 10^{16}\frac{8(N-i)^4}{iN^4}\right\rfloor\right),\qquad
 v_{ij}=\left\lfloor\sqrt{\frac{\lambda_i+\lambda_j}{2}}\right\rfloor .
$$
Thus $v_{ij}^2\le(\lambda_i+\lambda_j)/2$. Use $L=\sum_i\lambda_i$, $Z=\sum_{i,j}v_{ij}^2$, $R=\max_i\sum_j v_{ij}^2$ and $X=(4R-2L)_+$. Place each ordered pair's mass at the integer $B(i)+B(j)+1$. Starting at endpoint 1, successively add $\lceil x/2048\rceil$ to the current endpoint $x$ until all masses are covered. Pool adjacent buckets until their densities are decreasing. If their masses and widths are $M_j,W_j$, let $F=\sum_j\lfloor M_j^2/W_j\rfloor$.

Under the endpoint deadlines, at dilation $d$ each base slot represents $d$ sites bounded above by $d^3B(i)$. Repeat every pair weight accordingly and smooth on $1,\dots,d^3$. Every physical endpoint expands by $d^3$ and every pair multiplicity by $d^2$, so the same pooled decreasing test bounds the smoothed energy $E$ below by $E/d\ge F$.

For the upper bound use the first $d$ sites as anchors; their maximum is at most $d^3B(1)=8d^3$. Each positive genuine gap of size at most $d^3$ supplies at least $d-1$ uncancelled signed anchor labels in $[1,9d^3]$, and at most two gap-anchor choices share a label by B₃. Multiplying the resulting gap count by the two orientations and the maximum normalized kernel weight $1/d^3$ gives $G_d\le36/(d-1)$. The zero discrepancy contributes at most $2Z/d^2$ to $E/d$. Hence
$$
 F\le E/d\le 2L+2Z/d^2+36X/(d-1).
$$
Both corrections decrease with $d$. At $d=2^{20}$ the two integers in the strict comparison are given by
$$
 F=625013801941751914,\qquad
 2L+2Z/d^2+36X/(d-1)=
 \frac{718709400869756078016353606092971150}{1152920405095219200}.
$$
The lower bound is larger by 2,618 parts per million relative to the upper bound, rounded down. This contradiction proves the theorem for all larger integer dilations.

The [standalone verifier](verify_shifted_cubic_budget.js) visits all 1,440,000 ordered pairs, computes square roots by exact integer Newton iteration and obtains the lower bound from the least concave majorant of cumulative mass. It matched all charges, the total mass, the 1,150 final pool count, both comparison integers and the margin from the separate existing grouped-rank model. [Integer receipt](receipts/shifted-cubic-budget.json). The numerical model and its scaling argument have not been integrated into the Lean kernel.
