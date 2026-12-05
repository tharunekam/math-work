# How many extra marks the finite construction needs at growing horizons

The coefficient-one horizon-ten [certificate](finite/D1-H10.md) starts with 34 fixed extra marks and then uses integer representatives of an affine image of a cyclic Ruzsa Sidon set. When the prime grows and the horizon reaches the rank specified below, the number of extra marks must grow. This includes primes comparable with the final rank. The following bound permits arbitrary choices of lifts, rotation, multiplication by a unit, and deletion of residues.

Let $p$ be an odd prime, $M=p(p-1)$ and $g$ a primitive root modulo $p$. In the Chinese remainder identification of $\mathbb Z/M$ with $\mathbb Z/(p-1)\times\mathbb Z/p$, the modular ruler is the set of pairs $(i,g^i)$ for $0\le i<p-1$. Let $S$ be any affine image of this set with invertible slope. If $0\le x<M$ and $E$ marks in $[0,x]$ lie outside the chosen residue classes, any proposed increasing natural tuple has at most
$$
E+\frac{\lfloor x\rfloor+1}{p}+\sqrt p\,(1+\log M)
$$
marks in $[0,x]$. The assertion below one period even permits repeated use of the same residue at higher periods.

## Interval bound

Every nonzero difference of the ruler has both coordinates nonzero. For a fixed nonzero first coordinate $d$, the second coordinates $g^{i+d}-g^i=(g^d-1)g^i$ run over every nonzero field element exactly once. For any nonprincipal character $\chi=(\chi_1,\chi_2)$, the squared absolute value of the ruler's character sum therefore equals
$$
p-1+\left(\sum_{u\ne0}\chi_1(u)\right)
       \left(\sum_{v\ne0}\chi_2(v)\right).
$$
A nonprincipal factor contributes $-1$, a principal factor contributes its group size minus one. The squared magnitude is thus one of $0,1,p$. Translation and multiplication by a unit preserve the uniform bound $\sqrt p$.

For an interval $I$ of $\ell$ residues, its unnormalized Fourier coefficient at $h\ne0$ has absolute value at most $M/(2\min(h,M-h))$ by the geometric series and $\sin(\pi h/M)\ge2\min(h,M-h)/M$. Fourier inversion and the harmonic sum give $|S\cap I|\le \ell/p+\sqrt p(1+\log M)$. Take $I=[0,\lfloor x\rfloor]$ and count the external marks separately.

## Consequence for all dyadic caps

Fix a positive integer coefficient $D$. For all sufficiently large $p$, put
$$
k=\left\lfloor\log_2\frac{p}{4D(1+\log_2 p)}\right\rfloor,
\qquad x=D(k+1)4^k.
$$
Then $x<M$ and $x/p\le 2^k/4$. If a tuple meets all caps through any $H\ge k$, it must have at least $2^k+1$ marks by $x$. It consequently needs at least
$$
\frac{3p}{32D(1+\log_2 p)}-\sqrt p(1+\log M)
$$
external marks by this cutoff. The lower bound has order $p/\log p$ for fixed $D$. In the finite construction the prime was $1{,}039$. The estimate is asymptotic and gives no obstruction at that specific prime.

The corresponding continuous-profile calculation is sharper in its leading constant. If a sequence of such tuples has at least $c\sqrt{x/\log x}$ marks at $x=\lfloor c^2p^2/(8\log p)\rfloor$ for fixed $c>0$, then the number of external marks there is at least $(c^2/8-o(1))p/\log p$. This follows by inserting that value of $x$ in the interval estimate. The estimate applies when the indicated cutoff is tested. In this range, a construction using a growing family of extra marks must control their mutual and mixed differences.
