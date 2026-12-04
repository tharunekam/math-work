# Polynomial test for sparse Singer arcs

Fix a prime power $q$, let $v=q^2+q+1$, and choose a generator $[\alpha]$ of $\mathbb F_{q^3}^{*}/\mathbb F_q^{*}$. Write $\zeta=\alpha^{q-1}$. This has order $v$, since the kernel of the $(q-1)$st power map on the nonzero extension field is exactly $\mathbb F_q^{*}$. Define

$$S(Z)=1+Z+\cdots+Z^q,\qquad \Phi(Y)=Y^{q+1}-Y^q+1.$$

## The pencil as polynomial fibers

Over $\mathbb F_q$ one has the exact identity

$$\Phi(S(Z))=1+Z+\cdots+Z^{v-1}. \tag{1}$$

Indeed $S^q=\sum_{j=0}^q Z^{qj}$ by Frobenius and $S-1=\sum_{k=1}^q Z^k$. The exponents $qj+k$, $0\le j\le q$, $1\le k\le q$, enumerate $1,\ldots,v-1$. The identity follows from $\Phi(S)=S^q(S-1)+1$. Its right-hand side has distinct roots since $v$ is prime to the characteristic. Also $\Phi'(Y)=Y^q$ and $\Phi(0)=1$.

For $1\le j<v$ put $x=\alpha^j$, so $x\notin\mathbb F_q$. The label

$$y_j=S(\zeta^j)=\frac{x^{q^2}-x}{x^q-x}$$

is invariant under replacing $x$ by $a+bx$ with $a,b\in\mathbb F_q$ and $b\ne0$. Thus it is constant on the $q$ noncentral projective points of the line through $[1]$ and $[x]$. Different pencil lines give different labels. In fact a fixed value $y$ can occur for at most $q$ of the $v-1$ inputs because $S(Z)-y$ has degree $q$ and $\zeta^j$ are distinct. Each of the $q+1$ pencil lines therefore has one distinct label, and (1) shows these are precisely the roots of $\Phi$ in $\mathbb F_{q^3}$. The field and fiber assertions are independent of a choice of basis; scaling the representative $\alpha$ leaves $\zeta$ unchanged.

## The criterion for each unit generator

Let $1\le H<v$, $0\le b<q$, and define the polynomial

$$F_{u,H}(Y)=\prod_{j=1}^{H}\left(Y-S(\zeta^{uj})\right),\qquad u\in(\mathbb Z/v\mathbb Z)^{*}.$$

For the Singer ordering with generator $[\alpha^u]$, every arc of $H$ consecutive indices has at least $b+1$ marks if and only if

$$\Phi(Y)^{b+1}\mid F_{u,H}(Y)\quad\hbox{in }\mathbb F_{q^3}[Y]. \tag{2}$$

A root's multiplicity on the right is exactly the number of noncentral points of its pencil line in the prefix $[\alpha^u],\ldots,[\alpha^{uH}]$. The maximum-spacing equivalence in `spacing-rank-moment.md` says those $q+1$ counts are at least $b+1$ precisely when every $H$-arc has that many marks. Since $\Phi$ splits into distinct linear factors, comparing multiplicities proves (2). When division fails, any root with insufficient multiplicity identifies a deficient anchored arc. A proof for one multiplier certifies all translations for that multiplier. The uniform obstruction requires (2) for every unit $u$ at the specified growing lengths and thresholds.

There is also an exact expression by a resultant. With $P_{u,H}(Z)=\prod_{j=1}^H(Z-\zeta^{uj})$, the monicity of $P_{u,H}$ gives

$$F_{u,H}(Y)=\operatorname{Res}_Z(P_{u,H}(Z),Y-S(Z)).$$

The complete interval $H=v-1$ has $F_{u,v-1}=\Phi^q$, independently of $u$. The prefix estimate for $H\asymp qr$, $r=o(q)$ requires information about factors of the incomplete resultant.

## Scope of the stop-loss and cocycle information

Positive integer gaps $g_i$ summing to $v$ reconstruct a cyclic mark configuration. Under the cocycle $G_i(k+j)=G_i(k)+G_{i+k}(j)$ its distances are $G_i(k)=\sum_{t=0}^{k-1}g_{i+t}$. Write $T(L)=\sum_{k=1}^{n-1}\sum_i(G_i(k)-L)_+$. At each $1\le d\le v-1$, $T(d-1)-2T(d)+T(d+1)$ is exactly the number of occurrences of the distance $d$. Hence $T(L)=\sum_{d=1}^{v-1}(d-L)_+$ at all integer $0\le L\le v$ is equivalent to samplewise perfect differences for the reconstructed cycle. The loss of information when using those identities at only a single length is visible in their total Jensen gap. With $\theta=\mu-\lfloor\mu\rfloor$ and $Z$ sampled at a uniform start, it is

$$\sum_{k=1}^{n-1}\bigl[\sum_i(G_i(k)-L)_+-v(k-\mu)_+\bigr]=\tfrac v2\bigl[\operatorname{Var}(Z)-\theta(1-\theta)\bigr].$$

Indeed for integers $z$, $\sum_{k=1}^{n-1}(k-z)_+=(n-z)(n-z-1)/2$. Its linear interpolation at $\mu$ exceeds the same quadratic at $\mu$ by $\theta(1-\theta)/2$. Apply the spacing identity (1) of the companion note. Localizing the overshoots to low ranks remains the unresolved part of the moment estimate.
