# A real interval of pairwise geometrically nonisogenous rational j-invariants

**Theorem.** Two different rational numbers in $(-10^{-9},0)$ are never the $j$-invariants of geometrically isogenous elliptic curves over $\mathbf Q$. Consequently all primitive odd ratio fibers for target 8782 have pairwise nonisogenous Jacobians over $\overline{\mathbf Q}$. This holds simultaneously at all heights and is independent of the rank calculations. The same family conclusion holds for every fixed integer target $|n|\ge50$.

**Real period strip.** Every $j$ in the stated interval is represented by $\mathbf C/\Lambda_y$ with $\Lambda_y=\mathbf Z+(\tfrac12+iy)\mathbf Z$ and
$$\frac{\sqrt3}{2}<y<\frac{13}{15}.$$
Indeed $j(\tfrac12+i\sqrt3/2)=0$. On the vertical ray the Fourier parameter $q=-e^{-2\pi y}$ is real and $j=q^{-1}+744+O(q)$ tends to $-\infty$; continuity gives a representative. For $y\ge13/15$ put $x=e^{-2\pi y}$. Then $x<27/6250$: use $\pi>3.1415$ and the positive Taylor series through degree 16 for $\exp(26\cdot3.1415/15)$. Machin's expression $16\arctan(1/5)-4\arctan(1/239)$ and its alternating series give the stated elementary lower bound on $\pi$.

The Eisenstein series is $E_4=1-240x+2160x^2+\sum_{k\ge3}240\sigma_3(k)(-x)^k$. Since $\sigma_3(k)<2k^3$ and $(k+1)^3/k^3<3$ for $k\ge3$, the absolute tail is less than $12960x^3/(1-3x)$. On $[0,27/6250]$ the quadratic $1-240x+2160x^2$ decreases and this tail bound increases. At $27/6250$ their difference exceeds $1/1000$ by exact rational arithmetic. Also
$$0<|\Delta(q)|\le x\exp(24x/(1-x))<2x<1.$$
Thus $|j|=|E_4|^3/|\Delta|>10^{-9}$ beyond the strip, proving its upper endpoint. [Standard modular function $j$ and the classical modular polynomials](https://math.mit.edu/classes/18.783/2023/LectureSlides19.pdf).

**Isogeny degree and scalar.** A rational $j$ strictly between $-1$ and zero is not a CM $j$-invariant, since CM $j$-invariants are algebraic integers. If two such rational $j$-invariants are geometrically isogenous, take elliptic curves over $\mathbf Q$ realizing them. Their geometric homomorphism group is free of rank one: after tensoring with $\mathbf Q$, composition with a quasi-inverse isogeny identifies it with the rational endomorphism algebra $\mathbf Q$. A primitive generator has cyclic kernel; if its kernel were not cyclic it would contain $E[\ell]$ for some prime $\ell$, making the map divisible by $[\ell]$. Every Galois automorphism sends the generator to itself or its negative. The cyclic kernel is therefore rational, and the Mazur–Kenku classification bounds its order $d$ by 163. [Cremona and Najman, Appendix A on rational $j$-invariants and geometric isogenies](https://web.math.pmf.unizg.hr/~fnajman/Q-curves.pdf). [Mazur–Kenku rational cyclic degree bound, stated in a modern paper](https://doi.org/10.1007/s40993-025-00647-5).

In the period-strip realizations the primitive isogeny is multiplication by a scalar $\lambda$ with $\lambda\Lambda_y\subseteq\Lambda_{y'}$. Both lattices are invariant under complex conjugation. Therefore $\overline{\lambda}$ is another primitive element of the same rank-one group, so $\overline{\lambda}=\pm\lambda$. We can choose the sign so $\lambda$ is positive real or positive imaginary. The index is $d=|\lambda|^2y/y'$. The intersections of $\Lambda_y$ with the real and imaginary axes are $\mathbf Z$ and $2iy\mathbf Z$.

If $\lambda$ is real, write $\lambda=a$ and $\lambda y=by'$ for positive integers $a,b$. Then $d=ab\le163$ and $y'/y=a/b$. The ratio of the largest to the smallest strip height is less than $164/163$, as follows by squaring. If $a\ne b$, the larger of $a/b,b/a$ is at least $164/163$. Hence $a=b$ and the two $j$-invariants coincide.

If $\lambda$ is imaginary, write $\lambda=2iay'$ and $4ayy'=b$ with positive integers $a,b$. Again $d=ab\le163$. But
$$3<4yy'=b/a<(26/15)^2=3+1/225.$$
A fraction with positive denominator at most 163 and strictly greater than 3 is at least $3+1/163$. This case is impossible. That proves the interval theorem.

**The ratio family.** Set $N=24n$ and $\tau=(u+v)^3/(u^3+v^3)\in[1,4]$. The Jacobian invariant is
$$j=-110592\tau / D(\tau),\qquad D(t)=(4-4t-27N^2)^2-432tN^2.$$
For $|n|\ge50$, $|N|\ge1200$ and $D(\tau)\ge729N^4-1728N^2\ge700N^4$. Then $0<-j\le442368/(700\cdot1200^4)<10^{-9}$. Distinct primitive slopes with $0<u\le v$ give distinct invariants. In fact with $z=u/v$, $\tau=(1+z)^2/(1-z+z^2)$, and the numerator of $\tau(z)-\tau(w)$ after clearing denominators is $3(z-w)(1-zw)$. The numerator of $t/D(t)-s/D(s)$ is $(t-s)((4-27N^2)^2-16ts)$, strictly positive when $1\le s<t\le4$. Applying the interval theorem yields the family claim.

The finite denominator-factor checks and good-reduction traces give independent arithmetic certificates for the individual Hasse-failing examples. This unbounded geometric distinction neither requires nor asserts a global rational point or an integral solution on a given ratio fiber.
