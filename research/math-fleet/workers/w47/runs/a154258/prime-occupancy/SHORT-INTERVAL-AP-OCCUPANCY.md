# Fixed arithmetic progressions in every interval of length at least X^0.525

Let $F_j$ denote the Fibonacci numbers with $F_0=0,F_1=1$.
Fix a positive modulus $M$ and a reduced residue $a$ modulo $M$.
There exist constants $c_M>0$ and $X_M$ such that, whenever
$X\ge X_M$, $X^{21/40}\le H\le X$, and $0\le d\le X/2$,
the interval $(X-d,X+H-d]$ contains at least $c_M H/\log X$
primes congruent to $a\pmod M$. The constants are uniform in $H,d,a$
for the given modulus.

## The endpoint 0.525 in every fixed progression

Alweiss and Luo, Theorem 2.3(i)–(iii), construct the same type of prime
minorant with the stronger parameter range $x^{0.525}\le z\le x$ and
$Q\le z x^{-0.525+\epsilon_0}$ for an absolute $\epsilon_0>0$.
The sum of the maximum absolute errors over $q\le Q$ has the same bound
$O_A(z/(\log x)^A)$ and the long-interval minorant sum still has the
lower bound $\gg z_0/\log x$. Take $Q=M$ and
$z=\max(H,x^{0.525})$. For every $X^{0.525}\le H\le X$ and
$0\le d\le X/2$ we have $z\ll H$, so the fixed-modulus deduction below
applies at this endpoint. In particular the count of fixed-seed Sun
inputs in every one of the five residue classes is $\gg_M H/\log X$.
The translated first moment is uniform across all moving Fibonacci-shift
rectangles with $d\le X/2$, in either ordering of the two Fibonacci
bands. No ordinary or squared shift needs to be smaller than $H$.

Ryan Alweiss and Sammy Luo, “Bounded gaps between primes in short
intervals,” *Research in Number Theory* 4 (2018), Theorem 2.3.
[Theorem on pp. 7–8](https://arxiv.org/pdf/1707.05437#page=8).
[Published article](https://doi.org/10.1007/s40993-018-0109-y).

## Kumchev’s original estimate at 0.53

Kumchev's main theorem gives a function $\lambda$ with
$\lambda(n)\le 1_{\mathbb P}(n)$ on $[2,x)$. For
$x/2\le y<x$ and $h_0=x\exp(-3(\log x)^{1/3})$, its sum on
$(y-h_0,y]$ is at least $c h_0/\log x$. In (1.7), the error in summing
$\lambda$ over a class $a\bmod q$ in $(y-h,y]$ is measured against
$h/(h_0\varphi(q))$ times this long sum. Equations (1.9) and (1.10)
bound the sum, over $q\le Q$, of the maximum absolute errors by
$C_A z/(\log x)^A$ for $x^{0.53}\le z\le x$,
$Q\le z x^{-0.53+\delta}$, and $h\le z$.

For this original estimate assume $H\ge X^{0.53}$. Take $y=X+H-d$, $x=y+1$, $h=H$, $Q=M$, and
$z=\max(H,x^{0.53})$. Then $x\asymp X$, $z\ll H$, $H\le z\le x$,
and $Q\le x^\delta\le z x^{-0.53+\delta}$ eventually. Every summand
in the absolute-error estimate is nonnegative. Retaining the single
term at $q=M$ bounds the error in the specified residue by
$O_A(H/(\log X)^A)$. Use $A=2$. For fixed $M$ this error is eventually
less than half the lower bound $c H/(\varphi(M)\log x)$ from the long
sum. The resulting lower bound for $\lambda$ also bounds the prime count
from below by property (i). This deduction applies to each particular fixed
modulus, however large. Its threshold depends on the modulus.

A. Kumchev, “The Difference Between Consecutive Primes in an Arithmetic
Progression,” *Quarterly Journal of Mathematics* 53 (2002), 479–501.
The main theorem, equations (1.7)–(1.10), appears on pp. 2–3 in the
[author's copy](https://tigerweb.towson.edu/akumchev/a12.pdf).
[Published article](https://doi.org/10.1093/qjmath/53.4.479).

## A preprint extension at 0.520

Runbo Li's preprint, version 8, Section 7, Theorem 3, states the
quantitative lower bound $0.004 x^{0.52}/(\varphi(q)\log x)$ for
primes congruent to any reduced $a\bmod q$ in $(x-x^{0.52},x]$, for
$q\le(\log x)^K$. In particular every fixed $M$ is included eventually.
This statement gives an extension of the five fixed-seed counts and the
matching first moments down to $H\ge X^{0.52}$ if one uses the preprint's
computational sieve estimate. Theorem 2 is stated with a positive
exponent margin; Theorem 3 explicitly states the exact endpoint and the
opening of Section 7 explains the author's use of a strict margin in
the parameters.

For the conversion to general $H$, use backward blocks of length
$y^{0.52}$ starting at $y=X+H-d$, leaving at most $(2X)^{0.52}$
length at the left end. If $H>2(2X)^{0.52}$ the blocks already cover
at least half the length. For shorter $H$, the first block has length
comparable to $H$. If that block overshoots the left endpoint, then
$y^{0.52}-H\le (X+H)^{0.52}-X^{0.52}=O(X^{0.04})$ by the mean value
theorem and $H=O(X^{0.52})$. Discarding that many integers still
leaves $\gg_M H/\log X$ primes. Taking integer parts of endpoints
costs at most a constant per block.

[Runbo Li, Section 7, Theorem 3 (arXiv v8)](https://arxiv.org/html/2308.04458v8#S7).

## Application to the five Sun residue classes

Choose $s,t>1$ with at least one of $F_s,F_t$ odd, and put
$D=F_s+F_t^2$. Suppose $a+D\equiv R\pmod M$.
For $X>2D$, translation of the counted primes gives distinct inputs
$n=p+D$ in $(X,X+H]$, with $n\equiv R\pmod M$ and
$n=p+F_s+F_t^2$. All counted primes are odd and all inputs exceed 300
for sufficiently large $X$. Their number is at least
$c_M H/\log X$ in **every** such interval. For each translated
representation, $p=n-D$ holds exactly.

| Kernel-checked residue datum | $s,t$ | $D$ | Proportional window in the associated CRT certificate |
|---|---:|---:|---|
| `Data.original_even_seed` | 6, 8 | 449 | 2228/1000 to 2229/1000 |
| `Data.original_odd_seed` | 7, 10 | 3038 | 1379/1000 to 1380/1000 |
| `StrongSeeds.Even97.reduced_seed` | 4, 9 | 1159 | 1597/1000 to 1598/1000 |
| `StrongSeeds.Odd99.reduced_seed` | 5, 8 | 446 | 1148/1000 to 1149/1000 |
| `StrongSeeds.Odd999.reduced_seed` | 8, 8 | 462 | 261410823/100000000 to 261541659/100000000 |

The rows use their own previously verified $M,a,R$ in
[ResidueData.lean](ResidueData.lean) and [StrongSeeds.lean](StrongSeeds.lean).
The short-interval conclusion holds over the whole positive half-line.
In particular it holds throughout each sufficiently large associated
proportional window and in every subinterval there satisfying the stated
length condition. The CRT exclusions for other witnesses apply on their
respective certified windows and scales.

The same first-moment estimate is uniform for moving shifts
$d=F_s+F_t^2=o(X)$ throughout a rectangular family whose index
classes preserve the fixed reduced residual. Thus it also supplies the
first moment in the existing matching argument on such short intervals.
The argument above uses the published analytic sieve theorem. The local
Lean certificates establish the five residue identities and their
coprimality conditions.
