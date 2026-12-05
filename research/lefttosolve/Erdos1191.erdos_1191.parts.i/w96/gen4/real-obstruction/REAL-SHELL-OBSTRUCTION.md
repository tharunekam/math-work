# A real Sidon set that passes the discrete energy bounds

This example tests the two shell reductions `R3.H2.R2.H2` and `R3.H2.R1.H1` of Erdős 1191(i). It satisfies the relevant counting and energy hypotheses at actual, additive real locations. It explains which discrete information a proof still needs. It does not refute either theorem over natural numbers.

Put $K=128$, $a=192K$, and, for every integer $m\ge1$, define
$$
 \ell_m=1+\lfloor\log_2m\rfloor,\quad y_m=Km^2\ell_m,\quad
 x_m=y_m+2^{-m-2},\quad X=\{x_m:m\ge1\}.
$$
All old and new cutoffs below are integers, while the marks themselves are real. The integer cores increase and lie at least $K$ apart. The fractional part of a pair sum records the two indices uniquely: unequal indices produce two binary digits and a doubled index produces one binary digit. Thus $X$ is strictly increasing and Sidon, including doubles.

For $A(z)=|X\cap[1,z]|$ one has
$$
 A(z)\sim \sqrt{2/K}\sqrt{z/\log_2 z}.
$$
Indeed $x_m\sim Km^2\log_2 m$, $x_{m+1}/x_m\to1$ and $\log_2 x_m\sim2\log_2 m$. Evaluating between consecutive marks gives the displayed inversion. In particular, writing $c(j)=A(2^j)$,
$$
 a c(j)^2j/2^j\longrightarrow384.
$$
Hence all sufficiently large $j$ satisfy both the weak upper test with coefficient $512$ and the strict lower test with coefficient $256$.

## Capacity of positive differences at every integer cutoff

Fix an integer $r\ge1$. If $i<k$ and $x_k-x_i\le r$, then
$$
 K(k-i)k\ell_k\le K(k^2\ell_k-i^2\ell_i)<r+1.
$$
Thus with $H=(r+1)/K$ the total number of such pairs is at most $\sum_{k\le H}\min(k,H/(k\ell_k))\le3H$. For $k\le\sqrt H$ the sum of the $k$'s is at most $H$. In the remaining range, with $L=\lfloor\log_2 H\rfloor$, the dyadic blocks have indices $\lfloor L/2\rfloor,\ldots,L$. On block $j$ the sum of $1/(k\ell_k)$ is at most $1/(j+1)$; there are at most $2(\lfloor L/2\rfloor+1)$ blocks. If $H<1$ the sum is empty. Consequently
$$
 \#\{(i,k):i<k,\ x_k-x_i\le r\}\le6r/K\le r. \tag{1}
$$
In particular the capacity holds for arbitrary subsets and jointly over all nested cutoffs. The estimate counts pairs themselves.

## The finite all-windows inequality

Take integers $u,L\ge0$, $r\ge1$, any finite $E\subseteq X\cap[u,u+L)$, and any finite set $W$ of integer window starts. Put $e=|E|$ and $Q=\sum_{w\in W}\binom{|X\cap(w,w+r]|}{2}$. A pair in a window has gap at most $r$, and lies in at most $r$ different windows with integer starts. Therefore $Q\le6r^2/K$ by (1). The restriction $w\ge u+L$ in the registered inequality is allowed.

If $e\ge2$, the first and last indices differ by at least $e-1$. By the previous gap estimate the interval length exceeds $K(e-1)^2-1$, so the integer $L$ is at least $K(e-1)^2$. Hence $(re)^2/(L+r-1)\le4r^2/K$. For $r\ge2$, $(4+12)r^2/K\le r(r-1)$. If $e\le1$ and $L\ge1$, $(re)^2/(L+r-1)\le re$, while $2Q\le r(r-1)$. If $L=0$, $E$ is empty and the inequality follows directly, including when $L+r-1=0$. For $r=1$ every window has at most one mark and $e\le L$ by separation. This proves exactly
$$
 (re)^2+(L+r-1)2Q\le (L+r-1)\big(re+2\tbinom r2\big).
$$
Also, $s(j)=c(j+4)-c(j)$ satisfies $s(j)/c(j)\to3$, so $a s(j)^2(j+4)/2^j\to3456>1024$. All sufficiently large $j$ are good in the weak upper test. For $q=0$ the number of good $j\equiv q\pmod4$ in $[R,2R]$ is at least $R/8$ for all sufficiently large $R$. Thus the real example satisfies the four hypotheses displayed for `R3.H2.R1.H1`, while retaining actual Sidon uniqueness.

## The capped close-pair expression stays positive

At $h=2^{4n}$ and $5n\le j<6n$ take the $b_j$ marks of $X$ in $[2^j,2^{j+1})$. None is an endpoint, so all are in the registered outer window $(2^{5n},2^{6n}]$. Let $P_{n,j}$ count the registered positive close pairs with first mark in this shell, second mark in the outer window, and gap strictly less than $h$. The shell partitions into $2^j/h$ half-open cells of width $h$. Cauchy–Schwarz applied to their populations gives
$$
 P_{n,j}\ge\tfrac12\big(hb_j^2/2^j-b_j\big).
$$
Set $q=(\sqrt2-1)\sqrt{2/K}$. By the counting asymptotic, $b_j\sim q\sqrt{2^j/j}$. Uniformly for $5n\le j<6n$ and large $n$, $b_j\ge(q/2)\sqrt{2^j/j}$ and $b_j=O(2^{3n})$. Therefore $P_{n,j}\ge q^2h/(96n)>h/(384Kn)$ for all sufficiently large $n$, since $q^2>1/(4K)$. Consequently the actual capped mass obeys
$$
 M_n=\sum_{j=5n}^{6n-1}\min(h,nP_{n,j})> nh/(384K).
$$
Taking $t=512K$ defeats $tM_n\le nh$ at every sufficiently large $n$.

The quantifier comparison is exact if the class is taken to be **all finite subsets of this one real set**. For every starting $J$ choose a fixed $j\ge J$ large enough that the weak upper test holds for $X$; it then holds for every finite subset at that same $j$. Conversely, fix $J,N$ sufficiently large for the strong tests and the close-pair bound. For every $K'\ge J$ take $S=X\cap[1,2^{K'}]$. Every required test at $4r\in[J,K']$ holds. Every eligible $n\ge N$ with $J\le5n$ and $6n\le K'$ sees precisely the outer window of $X$ and fails the small-mass test. If the allowed range of $n$ is empty the existential conclusion already fails. In this way the obstruction respects both the universal/finite and the local shell quantifiers. It makes no assertion about the corresponding antecedent for *all* real Sidon sets.

## Where integer spacing is lost

For every $l\ge5$, take $v\in[2^l,2^l+2]$ with $v\equiv2\pmod3$ and $u=(5v+8)/3$. Then $v,v+5,u,u+3$ all lie in $[2^l,2^{l+1})$ and $u>v+5$. Since $(u+3)^2-u^2=(v+5)^2-v^2$, the core gaps agree. Their two true gaps have strictly positive separation
$$
 (x_{u+3}-x_u)-(x_{v+5}-x_v)
 =(1-2^{-5})2^{-v-2}-(1-2^{-3})2^{-u-2}
 <2^{-2^l-2}.
$$
Thus among the first $2^{l+1}$ marks the minimum spacing between distinct positive gaps is at most the displayed bound. For every fixed positive integer multiplier $D$, $\lfloor Dx_m\rfloor=Dy_m$ eventually. Consequently integer dilation followed by flooring actually reproduces this collision on every sufficiently late dyadic index block.

There is a direct equivalence for the original zero-lower-limit question. A positive critical counterexample in the integers exists exactly when there is a positive critical real Sidon set $Y\subset[0,\infty)$ for which $\{0\}\cup\{y-y':y,y'\in Y,\ y>y'\}$ has some uniform separation $\delta>0$. The forward direction takes $\delta=1$. In the converse choose $\lambda\delta>2$ and round the marks down after dilation by $\lambda$. This is injective, and equality of two rounded positive differences forces $|\lambda(g-g')|<2$ for the source gaps. Uniform separation forces $g=g'$, and Sidon uniqueness then identifies the same ordered pair. This proves the ordinary sum-Sidon property as well. The rounded count differs from the source count at $x/\lambda$ by $O_{\lambda,\delta}(1)$, using the spatial separation of the marks at the two endpoints. The critical lower limit is therefore divided by $\sqrt\lambda$ and stays positive. In the explicit example even the stronger all-windows inequalities coexist with exponentially small gap spacings, whereas integer Sidon sets require separation at least one.
