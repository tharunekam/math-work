# How many marks an optimally placed Bose window can retain

Let $b>2$ be a prime power and $M=b^2-1$. Choose any of the quadratic Bose rulers in the cyclic group of order $M$, in any unit dilation and translation. Suppose $r$ is a positive integer with $K=rb\le M/2$. Write $C(L)$ for the largest number of marks that can be retained in one arc of length $L=M-K$, optimizing over all those choices.

For every such ruler and every placement, let $Y$ be the number removed in the complementary arc. The relative-difference identity gives the same bound on every nontrivial Fourier coefficient for every choice of the quadratic ruler. Dilation permutes the characters and translation multiplies their coefficients by complex numbers of absolute value one. The uniform trapezoid estimate (7) in [the window calculation](bose-window-gain.md) therefore gives

$$
\left|Y-r-\frac rM\right|
\le \sqrt b\left(3+\log\left(3+\frac{2rb\sqrt b}{M}\right)\right).
$$

Along any sequence with $b\to\infty$, $\sqrt b=o(r)$ and $r=o(b)$, put $t=r/\sqrt b$. The error divided by $r$ is at most $(3+\log(3+2t b^2/M))/t$, which tends to zero. Also $r/M=o(r)$. Consequently $Y=r+o(r)$ uniformly in all choices, and

$$
C(M-rb)=b-r+o(r).
$$

The comparison with the required square root can be made without a Taylor expansion. Rationalizing the difference gives

$$
\frac{b-\sqrt{b^2-rb-1}}r
=\frac{1+1/(rb)}{1+\sqrt{1-r/b-1/b^2}}\longrightarrow\frac12 .
$$

It follows that $\sqrt{M-rb}-C(M-rb)=(1/2+o(1))r$. For example the conclusion applies along every unbounded sequence of prime powers with $r=\lceil b^{51/100}\rceil$. Whether the global Sidon maximum $h(M-rb)$ has any deficit at these lengths remains open here. The estimate applies to cropping this quadratic parent family. Changing the parent order or moving marks independently changes the problem. No assertion about the size of gaps between consecutive prime powers is needed.
