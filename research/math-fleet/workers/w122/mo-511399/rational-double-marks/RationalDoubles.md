# Integral marks in the image of rational doubling

On a primitive normalized model, a positive integral mark that is twice a rational point forces at least two coefficients to be perfect squares. If the three coefficients lie in the same rational square class, there can be at most one such positive mark. These statements place no bound on the coefficients, the integral input or the rational point being doubled.

## The two square coefficients

Put $D=abc$ and write the monic coordinate as $X=Dx$ on the curve with roots $-ab,-ac,-bc$. Rational halving is equivalent to all three branch differences being rational squares. At the mark these differences are positive integers. For a coefficient $s$ the corresponding difference is $(D/s)(1+sx)$. If $d$ is the squarefree part of $D$, this is square precisely when $s(1+sx)=d y_s^2$ for an integer $y_s$. Since $s$ and $1+sx$ are coprime, the squarefree part of each $s$ divides $d$.

Fix $x,d$ and put $N=xd$. Each coefficient yields the positive Pell point
$T=2xs+1$, $Z=2y_s$, with $T^2-NZ^2=1$. The integer $N$ cannot be a square, by factoring the difference of squares. Write $\epsilon=t+z\sqrt N$ for the fundamental positive solution. Every $T+Z\sqrt N$ is a power of $\epsilon$. [Pell unit theorem](https://kconrad.math.uconn.edu/math3240s20/handouts/pelleqn1.pdf)

If its index is even, say $2k$, the real component satisfies $T-1=2N Z_k^2$ for $\epsilon^k=T_k+Z_k\sqrt N$. Thus $s=dZ_k^2$. If its index is $2k+1$, the identity

$$\frac{T-1}{t-1}=\left(\sum_{j=-k}^{k}\epsilon^j\right)^2$$

follows by expanding $(\epsilon^{2k+1}-1)/(\epsilon-1)$ and using the norm-one conjugate. The symmetric sum is an integer. All odd-index coefficients therefore have the same rational square class, namely that of $(t-1)/(2x)$. The three coefficients lie in at most two classes, one of which is $d$. Their product has class $d$. Hence they are either all of class $d$, or have classes $h,h,d$ for a positive squarefree $h$ different from $d$. In the first case primitivity gives $d=1$. In the mixed case $h$ divides $d$ by the first paragraph. It divides all three coefficients, so primitivity gives $h=1$.

Equivalently, after permutation the primitive coefficients are $A^2,B^2,dC^2$. A positive integral input $x$ is rationally doubled on that curve exactly when the three equations $dU^2-xA^2=1$, $dV^2-xB^2=1$, and $W^2-dx C^2=1$ have integral solutions. This criterion includes $d=1$.

## The common square class

Suppose the coefficients are $kA^2,kB^2,kC^2$, with $A,B,C$ distinct positive integers. Their pairwise products are squares. Halving at $x$ is therefore equivalent to $1+kxA^2$, $1+kxB^2$, and $1+kxC^2$ all being squares. If two positive integral inputs $x,x'$ were both doubled, the three distinct integers $A,B,C$ would supply three positive common solutions in the variable $z$ of

$$u^2-kx z^2=v^2-kx' z^2=1.$$

Theorem 1.2 of Bennett, Cipu, Mignotte and Okazaki bounds the number of positive solutions by two for all distinct positive integer parameters. Thus at most one positive integral mark lies in the image of rational doubling on such a curve. [Acta Arithmetica 122 (2006), 407–417](https://personal.math.ubc.ca/~bennett/BeCiMiOk.pdf)

In the primitive case all three coefficients are squares and $\gcd(A,B,C)=1$. The three roots are second coordinates of positive integral solutions to $Y^2-xZ^2=1$. The second coordinate of any Pell solution is divisible by that of the fundamental solution. Therefore the fundamental second coordinate is one and $x=n^2-1$ for an integer $n\ge2$. Conversely, for any such $n$, choose three distinct second coordinates among the powers of $n+\sqrt{n^2-1}$, including the first coordinate value $Z=1$. Their squares form a primitive coefficient triple with the doubled mark $x=n^2-1$. This attains the upper bound.

## Complete computation on 381 source curves

A broader finite calculation includes every positive integral mark where even one of the three **monic branch differences** is an integer square. The square product implies that the other two differences have the same squarefree part $h$. For distinct roots $e_i<e_j$, write $X-e_i=h u^2$ and $X-e_j=h v^2$. Then

$$h(u-v)(u+v)=e_j-e_i.$$

Enumerate the squarefree divisors $h$ of this gap. For each divisor pair of the quotient, recover $u,v$ by parity, then check $X>0$, $D\mid X$ and the original cubic. The finite calculation covers all integral inputs on the fixed model, with no height cutoff.

Over the [381 marked curves](../marked-curve-ranks/MarkedCurveRanks.md), 326 have no positive mark with any square monic branch difference. Each of the other 55 has exactly one. The only point with all three differences square occurs at $(a,b,c;x,y)=(1,36,1225;8,5049)$. Its three square roots are 594, 595 and 630. The [verifier](verify.py) independently regenerates the full [55-point ledger](positive.json) from the original curve list and checks every original integral ordinate.
