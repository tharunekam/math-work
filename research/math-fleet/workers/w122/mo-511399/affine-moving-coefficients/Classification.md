# Affine integral sections with two moving coefficients

Let $b=kt+l$, $c=1+(t+1)b$ with $k>0$ and $k,l\in\mathbb Z$. For $m>0$ and $m,n\in\mathbb Z$, put $x=mt+n$. The polynomial $(1+x)(1+bx)(1+cx)$ is a square in $\mathbb Q(t)$ exactly in the following cases.

| $k$ | $l$ | $x$ |
|---:|---:|---|
| arbitrary | arbitrary | $t$ |
| 12 | 7 | $4t+1$ |
| 18 | 11 | $9t+4$ |
| $4s^2$ | $4(s^2-\epsilon s+1)$ | $s^2t+s^2-\epsilon s$, $s\in\mathbb Z_{\ge1}$, $\epsilon=\pm1$ |

The original Sadowski family supplies the second row. The result classifies affine abscissas with integer coefficients as identities over the rational function field. No choice of $k,l$ has two distinct positive-slope affine sections besides $x=t$. The rows with $s=1,\epsilon=1$ and $x=t$ coincide. A positive constant input has a nonzero product of odd degree three, so gives no additional constant section.

## Necessity

The product has leading coefficient $k^2m^3$ as a polynomial in $t$. A rational-function square that is a polynomial is a polynomial square over $\mathbb Q$. Comparison of leading coefficients gives $m=s^2$ for an integer $s\ge1$. Change variable from $t$ to $x$ and write

$$
 K=k/m,\quad L=l-Kn,\quad r=m-n,\qquad f=1+bx=1+Lx+Kx^2.
$$

Then $F=1+cx=1+x+(x+r)(f-1)/m$. In particular

$$
 mF=(x+r)f+(m-1)x+n.
$$

The factor $x+1$ in the product has odd multiplicity unless $f(-1)=0$ or $F(-1)=0$. These conditions give, respectively, $L=K+1$, or $(r-1)(K-L)=0$. This gives three cases.

If $r=1$, then $F=(1+x)(1+(f-1)/m)$. For $m=1$ this gives the universal section. If $m\ne1$, the two quadratics $f$ and $1+(f-1)/m$ are relatively prime since their linear combination is the nonzero constant $m-1$. Each must be a square, because their constants are 1 and their product is a square. Write $f=(1+hx)^2$, $1+(f-1)/m=(1+jx)^2$ with $h\ne0$. The linear and quadratic coefficients give $j=h/m$ and $j^2=h^2/m$, a contradiction.

If $L=K$, then $f=1+Kx(x+1)$ and $F=(1+x)(1+Kx(x+r)/m)$. The two resulting constant-one quadratics are either equal or both individually squares. Indeed, a nonsquare quadratic with constant 1 has two simple roots over an algebraic closure, and these must also be roots of the other quadratic. Equal quadratic and linear coefficients imply $m=r=1$, which is the universal section. Otherwise their discriminants must both vanish. This yields $K=4$ and $r^2=m$. Thus $n=s^2-\epsilon s$, $k=4s^2$, and $l=4(n+1)$.

If $L=K+1$, then $f=(1+x)(1+Kx)$ and $(1+Kx)F$ is a square. The cubic $F$ has the factor $1+Kx$, and after division the remaining quadratic is a square with constant 1. Write $F=(1+Kx)(1+hx)^2$. At $x=-1/K$, the displayed relation for $mF$ gives $nK=m-1$. Comparing cubic and quadratic coefficients gives

$$
 h^2=1/m,\qquad 1+r=2mh.
$$

For $\epsilon=\operatorname{sign}(h)$, we obtain $n=(s-\epsilon)^2$. If $s=1$, the condition $nK=0$ forces $n=0$ and $x=t$. For $s>1$ we have $K=(s+\epsilon)/(s-\epsilon)$. As $k=s^2K$ is an integer and $\gcd(s,s-\epsilon)=1$, the positive integer $s-\epsilon$ divides 2. This forces $\epsilon=1$ and $s=2$ or $3$, giving $(k,l,m,n)=(12,7,4,1)$ or $(18,11,9,4)$.

## Sufficiency

The universal identity is $1+ct=(1+t)(1+bt)$. A square root for the $(12,7)$ and $(18,11)$ rows is $(1+x)(1+Kx)(1+x/s)$ with $(K,s)=(3,2),(2,3)$ respectively. A square root on the infinite row is $(1+x)(1+2x)(1+2\epsilon x/s)$. These identities follow by multiplication. All listed sections give positive integer inputs for every sufficiently large positive integer parameter.
