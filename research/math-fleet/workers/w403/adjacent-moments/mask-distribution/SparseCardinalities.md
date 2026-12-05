# Logarithmically sparse cardinalities at every fixed gap

Let $s,t$ denote the ordinary and exceptional cardinalities, and let $p=\min(s,t+2)$. Suppose $|s-(t+2)|=2k>0$. For every possible equality of these moments with a common minimum dyadic weight $M\ge2$, if $k\ge2$ and $p\ge4k^2$, or if $k=1$ and $p\ge5$, one must have
$$ p=\lfloor 2^{J/(2k)}\rfloor-k,\qquad 2k\nmid J.$$
Here $J$ is an integer. Thus only $O(k\log X)$ smaller terminal cardinalities $p\le X$ can collide for each fixed gap, even with unrestricted indices on both sides. In particular equal odd cardinalities $m\ge5$ must have $m=\lfloor2^j\sqrt2\rfloor-1$; in the case $s=t+4$ one must have $t=\lfloor2^j\sqrt2\rfloor-3$. The full products have exponents of equal parity in both cases.

For a moment of start parameter $d$ and cardinality $r$, divide by its leading term $(d)_r\prod w_i$ and call the ratio $A$. Write $q=d+r-1$, $X=\sum 1/w_i<2/M$ since the weights are distinct powers of two. The ratio is the sum of $e_j(1/w_i)/[q(q-1)\cdots(q-j+1)]$. Consecutive summands have ratio at most $X/[j(q-j+1)]\le X/q$, by expanding $Xe_{j-1}\ge j e_j$. In particular
$$1+1/(qM)\le A<(1-2/(qM))^{-1}.$$
With $p$ the smaller terminal index, the quotient of either normalized moment by the other is strictly below $p/(p-1)$.

Set $a=p+k$, $P=(p+1)\cdots(p+2k)$. The equality of the two original moments requires $P$ multiplied by one of the two normalized ratios to be a power $2^J$, from the quotient of full products and the exceptional denominator $2$. Pair factors in $P$ as $(a-j)(a+1+j)=a^2+a-j(j+1)$ for $0\le j<k$. If $k\ge2$, $p\ge4k^2$, then $a-j(j+1)\ge3a/4$, so $P/a^{2k}\ge1+3k/(4a)\ge p/(p-1)$. The latter inequality is $(3k-4)p\ge7k$. Also $(a+1)^{2k}/P\ge(1+1/a)^k\ge1+k/a\ge p/(p-1)$. Hence $a^{2k}<2^J<(a+1)^{2k}$, proving the theorem in this range.

For $k=1$, the two terminal orders are $p,p+2$. Denote the corresponding ratios by $A,B$. In either direction the ratio is largest in the stated uniform bound at the smallest $M=2$: writing $x=1/M$, $(1-2x/q)^{-1}/(1+x/q')$ increases in $x$ for $(q,q')=(p,p+2)$ or $(p+2,p)$, asymptotically and throughout $0\le x\le1/2$ since $2q'\ge q$. Thus
$$ A/B < \frac{p}{p-1}\frac{2(p+2)}{2p+5}\le\frac{p+2}{p+1},\qquad B/A<\frac{p+2}{p+1}\frac{2p}{2p+1}<\frac{p+2}{p+1}.$$
The first weak inequality is equivalent to $p\ge5$. Consequently the corrected product lies strictly between $(p+1)^2$ and $(p+2)^2$. This forces $J=2j+1$ and the claimed floor formula. In both orientations $J$ is the difference of product exponents, in one order, plus or minus one, so those exponents have the same parity.

These arithmetic conditions leave a sparse infinite set of candidate terminal cardinalities. They apply independently of the separate finite cardinality and statistical support theorems.
