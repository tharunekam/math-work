# Ordered differences and Sidon sets

Let $a_0<\cdots<a_{K-1}$ be integers in an interval of diameter $N$. For a Sidon set the $M=K(K-1)/2$ positive differences $D_{i,d}=a_{i+d}-a_i$, indexed by $1\le d<K$ and $0\le i<K-d$, are distinct integers in $[1,N]$. Translating the interval changes no difference. The formal problem uses $[1,L]$, whose diameter is $L-1$.

## The entire linear relaxation has an exact threshold for affine marks

The relaxation retains all identities $D_{i,d}=a_{i+d}-a_i$ over the reals. It also requires the vector $D$ to belong to the convex hull of all injections from the $M$ pair indices into $[1,N]\cap\mathbb Z$. This includes arbitrary weighted sums and every simultaneous choice of weights and index subsets. It does not retain constraints on joint products or require every sampled injection to arise from one set of marks.

For $K\ge 3$ and $1\le h<K$, put

$$
s_h=\frac{h(2K-h-1)}2,\qquad T_h=\frac{h(h+1)(3K-2h-1)}6,
\qquad R_h=\frac{s_h(s_h+1)}{2T_h},\qquad \Lambda_K=\max_h R_h.
$$

**Theorem.** Set $\lambda=\lceil\Lambda_K\rceil$ and $N=\lambda(K-1)$. The marks $a_i=\lambda i$ give a feasible point of the relaxation. Furthermore,

$$
\Lambda_K=K-\frac{2}{\sqrt3}\sqrt K+O(1),\qquad
K=\sqrt{N}+\left(\frac1{\sqrt3}+o(1)\right)N^{1/4}.
$$

**Proof.** A vector $D$ lies in the indicated hull when, for every $s$ indices, the sum of the corresponding entries lies between $s(s+1)/2$ and $s(2N-s+1)/2$, provided $N\ge M$. Necessity follows by ordering distinct integers. For sufficiency, fix any real linear functional. On its positive coefficients, sort in descending order and write the weighted sum as a positive combination of upper subset sums. On its negative coefficients, sort by decreasing absolute value and use lower subset sums in the same way. The resulting bound is attained by assigning the largest labels to the positive coefficients, the smallest to the negative coefficients, and unused labels to zero coefficients. A separating hyperplane therefore cannot distinguish $D$ from the hull.

For the proposed affine marks, the ascending order statistics consist of $K-d$ repetitions of $\lambda d$ for $d=1,\ldots,K-1$. The cumulative number and sum of entries through block $h$ are $s_h$ and $\lambda T_h$. Inside each block the cumulative sum is affine in $s$, whereas $s(s+1)/2$ is convex. Thus every lower subset bound is equivalent to $\lambda\ge\Lambda_K$. In particular the $h=1$ bound gives only $\lambda\ge K/2$.

For the upper bounds, reverse the order and study the complementary label $N+1-D$. The block numbered $r=K-d$ has $r$ copies of $1+\lambda(r-1)$, ending at rank $r(r+1)/2$. For $r\ge2$, that value is at least the ending rank whenever $\lambda\ge(r+2)/2$. If $K\ge4$, then $R_2=(2K-3)(K-1)/(3K-5)>K/2$, because $(K-2)(K-3)>0$. Hence the integer $\lambda\ge(K+1)/2$. For $K=3$, $\lambda=2$ also suffices. Consequently the complementary label at every rank is at least that rank, proving every upper bound. The inequality $N\ge M$ follows from $\lambda\ge K/2$.

Write $h=h_K$ for an optimizing index. Direct algebra gives

$$
K-R_h=\frac K{h+1}+\frac{h+1}3-\frac4{3(h+1)}
-\frac{(h-1)(h^2-h+6)}{12(h+1)(3K-2h-1)}.
$$

The last term in absolute value is at most $h/12$. Indeed $3K-2h-1\ge h+2$ and $h^2-h+6\le h(h+2)$ for $h\ge2$; the numerator vanishes for $h=1$. Thus $K-R_h\ge K/(h+1)+h/4-1/3$. Taking $h+1$ nearest $\sqrt{3K}$ first gives an upper bound $O(\sqrt K)$ for $K-R_{h_K}$. The previous lower bound forces $h_K\asymp\sqrt K$. In that range the final two terms in the identity are $O(1)$, uniformly. Applying the arithmetic-geometric mean inequality to the first two terms gives the lower bound $2\sqrt{K/3}-O(1)$; the same nearest integer choice attains $2\sqrt{K/3}+O(1)$. The formula for the diameter follows by squaring or rationalizing $K-\sqrt N$.

It follows that affine additivity together with **every linear consequence of injective difference labels** cannot give $K\le\sqrt N+o(N^{1/4})$. The coefficient is a lower bound on what this relaxation can admit, not a claimed optimum over non-affine relaxed marks. This result imposes no lower bound of this size on true Sidon numbers.

## A necessary quadratic condition for actual Sidon marks

**Theorem.** For every Sidon sequence of $K\ge2$ integers and every $u,\lambda\in\mathbb R$,

$$
 \sum_{i=0}^{K-1}(a_i-u-\lambda i)^2
 \;\ge\;\frac{(K-1)(K-2)(K+1)}{48}.
$$

This holds in every consecutive block of $K$ indices of a longer Sidon sequence, with an independently chosen affine fit in each block.

To see this, take $r$ distinct integers $z_1<\cdots<z_r$. Then $z_j-z_i\ge j-i$, and

$$
\sum_i(z_i-\bar z)^2=\frac1r\sum_{i<j}(z_j-z_i)^2\ge\frac{r(r^2-1)}{12}.
$$

For lag $d$, apply this to the $r=K-d$ distinct differences. Write $\mu_d$ for their average and $y_i=a_i-\lambda i$. Centering at $\lambda d$ gives the stronger inequality

$$
K\sum_i(y_i-\bar y)^2
=\sum_{i<j}(y_j-y_i)^2
\ge\sum_{d=1}^{K-1}\left\{\frac{(K-d)((K-d)^2-1)}{12}+
(K-d)(\mu_d-\lambda d)^2\right\}.
$$

The sum of the first terms is $K(K-1)(K-2)(K+1)/48$. Dropping the second terms and using the fact that the mean minimizes squared error proves the claim. In particular a genuine Sidon ruler has root mean square deviation at least $(1/\sqrt{48}+o(1))K$ from every arithmetic progression fit in index order. The relaxation above allows that deviation to vanish. This separates an explicit additional constraint from the entire linear relaxation. It does not give a new bound on the maximum size of genuine Sidon sets.

The classical upper bounds obtained from sums of differences of low order are described in [Balogh, Füredi and Roy (2021)](https://arxiv.org/abs/2103.15850). The exact relaxation and affine-deviation bounds here have been checked algebraically and by the accompanying finite verifier. No claim of literature priority is made.
