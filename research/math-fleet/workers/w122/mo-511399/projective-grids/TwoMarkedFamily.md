# A two-mark family and its exceptional fixed heights

Let $u>0$, $s>1$ and $h>0$ be rational. Set $r=s^2$, $k=(r-1)h^2\ne1$, $m=2sh/(k-1)$ and $n=m(1-r)(k+1)/(2rk)$. Define the coefficients by

$$1+ua=z,\qquad 1+ub=kz,\qquad 1+uc=k(mz+n)^2.$$

The product $(1+ax)(1+bx)(1+cx)$ is a rational square at $x=u$ and $x=ru$. For the second input the precise identity is $1+ruc=(m/s)^2(1+rua)(1+rub)$. Integral coefficients and integral inputs therefore give integer squares. If $ua,ub,uc$ are positive integers, division by their greatest common divisor $g$ gives a primitive triple with marks $g$ and $rg$. The second mark is integral exactly when the denominator of $r$ divides $g$.

For any fixed relative height $d=x/u>0$, put $W=(d-1)/d$. Up to the constant $d^3$, the square condition is the quartic

$$(z-W)(kz-W)(k(mz+n)^2-W).$$

The linear factors share a root only at $W=0$. The quadratic has a repeated root only at $W=0$. Its common-root conditions with the first two factors are $k(mW+n)^2=W$ and $k(mW/k+n)^2=W$. Both equations admit $W_0=(r-1)/r$. Their other roots are $W_1=W_0(k+1)^2/(4k^2)$ and $W_2=W_0(k+1)^2/4$. The only additional fixed heights that can occur at infinitely many positive integral $z$ therefore have $d=1/(1-W_i)$ with $W_i<1$. Every other height gives a nonsingular genus-one quartic and Siegel's theorem gives finitely many integral points. Here the left-hand square can have a fixed rational denominator, which can be cleared once for the chosen parameters.

Consider the slice $s=p/q$ in lowest terms, $k=(p+q)/(p-q)$, $u=lq^2$ and $ru=lp^2$. Here $1+uc=k(1+sua)^2$, and $(p-q)b-(p+q)a=2/(lq)$ forces $lq\mid2$. At the additional relative height $(s+1)/2$, the remaining square condition becomes

$$2(4p+lq(p+q)^2a)(2p+lp^2(p+q)a)=y^2.$$

The integer-grid run evaluated 365,679,984 admissible pairs with $a\le30,000,000$ and $2\le p\le250$ in 373 progressions. It checked the original product and all signed sums of the origin and the three marked points of radius four, including the rational two-torsion translates. Fourteen rows pass the square condition. Five recover Dujella's four-input fibers at $p=2,q=1,l=2$ and $a=28,160,15708,271788,26632480$. The other nine produced three positive integral inputs in those group searches.

For Dujella's original family $a>0$, $b=3a+1$, $c=24a^2+12a+1$, the inputs $2,8,288a^2+192a+26$ work for every $a$. The height $x=3$ works precisely when $6a+1$ and $9a+4$ are squares. The two factors are coprime except possibly at $5$, and the possible common squarefree factor $5$ is ruled out modulo $3$. Among the 4,587,520,000 pairs with $a\le70000$ and $1\le x\le65536$, the additional inputs outside those four were $(a,x)=(2,17),(22,362),(3107,477),(5468,1366)$. The finite searches found no six-input witness.

Run the two companion scripts with Node to reproduce the progressions and the rectangular search.
