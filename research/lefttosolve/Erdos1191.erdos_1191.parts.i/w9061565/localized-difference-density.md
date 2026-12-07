# Positive differences of a uniformly dense infinite Sidon set

Let $S\subseteq\mathbb N$ be Sidon, including uniqueness of sums with repeated summands. Write $A(t)=\#(S\cap[0,t))$ and use the natural logarithm. Suppose that for some $c>0$ and all sufficiently large real $t$,

$$
A(t)\ge c\sqrt{t/\log t}.
$$

An eventual bound on integer $t$ suffices for the proof. For $0\le\tau<\sigma<1$ and an integer $W>1$, let $D_{\tau,\sigma}(W)$ count the distinct positive integers $z<W$ admitting coordinates $a,b\in S$ with

$$
W^{1+\tau}\le a<b<W^{1+\sigma},\qquad b-a=z.
$$


**Theorem.**

$$
\liminf_{W\to\infty}\frac{D_{\tau,\sigma}(W)}{W}
\ \ge\ \frac{c^2}{6\log 4}\log\frac{1+\sigma}{1+\tau}.
\tag{1}
$$

The lower limit ranges over all integer widths. In particular the set of all positive represented differences has lower asymptotic density at least $c^2/12$. These are necessary conditions for the uniform counting lower bound.

## Finite blocks and distinct differences

If $a<b$ and $u<v$ are in $S$ and $b-a=v-u$, then $b+u=v+a$. The Sidon property gives $a=u$ and $b=v$. The alternative matching would give $a=b$. Thus all increasing pairs give distinct positive differences. Applied in $[0,T)$, for integral $T\ge 1$ this gives $\binom{A(T)}2\le T-1$, hence

$$
A(T)\le 1+\sqrt{2T}.
\tag{2}
$$


Fix $W$, and put $s=\lceil\tau\log W/\log4\rceil$, $R=\lfloor\sigma\log W/\log4\rfloor$, $T_r=W4^r$. For sufficiently large $W$, $s<R$. The half-open band $[T_s,T_R)$ lies inside the band in (1). Partition it into half-open blocks $[iW,(i+1)W)$. Let $f_i$ be the occupancy, $B=A(T_R)-A(T_s)$, and $D$ the number of distinct positive differences smaller than $W$ with both coordinates in this restricted band. Then

$$
\sum_i f_i^2=B+2\sum_i\binom{f_i}2\le B+2D.
\tag{3}
$$

Every pair counted in the middle sum contributes one different positive difference below $W$. Equation (2) gives $B\le 1+\sqrt{2}W^{(1+\sigma)/2}=o(W)$, uniformly in the starting scale for fixed $\sigma<1$.

## Retaining the complete range of shells

Put $I_r=A(T_r)/2^r$. For $s\le r\le R$ put $J_r=(A(T_r)-A(T_s))/2^r$, so $J_s=0$. For $s<r\le R$ let $w_r=(A(T_r)-A(T_{r-1}))/2^r$. Then $J_r=J_{r-1}/2+w_r$. The elementary inequality $2(x/2+y)^2\le x^2+4y^2$, summed over the recurrence, yields

$$
\sum_{s<r\le R}J_r^2+J_R^2\le 4\sum_{s<r\le R}w_r^2.
$$

Shell $r$ contains exactly $4^r-4^{r-1}=3\cdot4^{r-1}$ blocks. Cauchy–Schwarz and (3) give

$$
\sum_{s<r\le R}J_r^2
\le 4\sum_{s<r\le R}\frac{3\cdot4^{r-1}}{4^r}
          \sum_{i=4^{r-1}}^{4^r-1} f_i^2
\le 3B+6D.
\tag{4}
$$


For large $W$ the lower density assumption gives

$$
I_r\ge h_r:=c\sqrt{W/(\log W+r\log4)}.
$$

The discarded prefix contributes $e_r=2^{s-r}I_s$ to $I_r$, with $J_r=I_r-e_r$. The nonnegativity of $(J_r-h_r)^2$ and $J_r\ge h_r-e_r$ imply $J_r^2\ge h_r^2-2h_re_r$. From (2), $I_s\le2^{-s}+\sqrt{2W}$, while $h_r\le c\sqrt{W/\log W}$. All shells can therefore be retained, since

$$
0\le\sum_{s<r\le R}2h_re_r
\le 2c\sqrt{W/\log W}\,(1+\sqrt{2W})
    \sum_{j=1}^{\infty}2^{-j}
=o(W).
\tag{5}
$$


## The harmonic factor

Write $b=\log W$, $\ell=\log4$. Since $t\mapsto1/(b+\ell t)$ decreases,

$$
\sum_{r=s+1}^{R}\frac{1}{b+r\ell}
\ \ge\ \int_{s+1}^{R+1}\frac{dt}{b+\ell t}
=\frac1\ell\log\frac{b+(R+1)\ell}{b+(s+1)\ell}.
$$

The right side tends to $\ell^{-1}\log((1+\sigma)/(1+\tau))$. This inequality also follows by summing $\log(1+\ell/(b+r\ell))\le\ell/(b+r\ell)$ without integration. By (4) and (5),

$$
6D \ \ge\ c^2W\sum_{r=s+1}^{R}\frac{1}{b+r\ell}-o(W).
$$

Because $D\le D_{\tau,\sigma}(W)$, division by $W$ gives (1). For unrestricted positive differences take $\tau=0$, then let $\sigma$ increase to 1 after the lower-limit estimate. This yields $c^2\log 2/(6\log4)=c^2/12$. The limit in $W$ must be taken with $\sigma<1$, since the bound for $B$ at $\sigma=1$ is only $O(W)$.

## A restriction on where individual differences first occur

For each represented $z>1$, let $a_z$ be the unique lower endpoint. For $1<\alpha<\beta<2$, define

$$
E_{\alpha,\beta}=\{z>1:\ z\text{ is represented and }z^\alpha<a_z<z^\beta\}.
$$

Then

$$
\underline d(E_{\alpha,\beta})\ge\frac{c^2}{6\log4}\log\frac{\beta}{\alpha}.
\tag{6}
$$

Indeed take $\alpha<\alpha'<\beta'<\beta$ and fix $0<\eta<1$. Apply (1) to $\tau=\alpha'-1$, $\sigma=\beta'-1$, and discard the differences $z<\eta W$, at a cost at most $\eta W+1$. For all large $W$, the surviving differences have $z^\alpha<W^{\alpha'}\le a_z<W^{\beta'}<(\eta W)^\beta\le z^\beta$. Let $\eta$ tend to zero and then let the interior exponents approach the desired endpoints. In particular, any construction in which every sufficiently large represented difference $z$ has a lower endpoint $O(z^\gamma)$ for a fixed $\gamma<2$ cannot give this uniformly dense Sidon set. Coverage of all positive differences alone does not establish (6).

If the counting hypothesis is given through $L=\liminf_{t\to\infty} A(t)\sqrt{\log t/t}>0$, apply the argument to each $0<c<L$ and take the supremum. The Lean file DifferenceDensityProfile.lean establishes the finite quadratic profile and logarithmic comparisons. The finite counting injection is formalized in SidonBlockCounting.lean. The asymptotic limits and exponent-density statement above are given here as a mathematical proof.

## Comparison with the earlier W69 estimate

W69 obtained the stronger unrestricted bound $c^2\log(2)/8$, including a uniform estimate on difference multiples. That result permits fixed lower cutoffs on the coordinates of the pairs. The assertion (1) here restricts both coordinates to a moving polynomial band, and (6) constrains the unique lower endpoint relative to its own difference. Neither global positive density nor coverage of every positive difference suffices to prove the original problem.

[W69 difference-multiple estimate](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/MODULAR-DIFFERENCES.md) · [W69 lower-density constructions on long intervals](https://github.com/tharunekam/math-work/blob/38ecde28295185987a03138499d10d1555ffb12c/research/lefttosolve/Erdos1191.erdos_1191.parts.i/LOCALIZED-BLOCKS.md)
