# Prescribed least offsets on prime shells and a sharp real gap

For $n\equiv7\pmod8$, write

$$
E=\{9^b+25^d,\ 4\cdot9^b+25^d,\ 9^b+4\cdot25^d:b,d\ge0\}.
$$

An offset $t$ succeeds at $n$ if $n-t$ is a sum of two integer squares. Reduction of four squares modulo 8 forces the restricted offset of any Sun representation of $n$ to belong to $E$. Conversely every element of $E$ is allowed by the two smoothness restrictions and is compatible with the required residue of the two free squares. Repeated equal numerical offsets count as a single element.

## Every compatible offset occurs as the exact minimum on infinitely many primes

Fix $s\in E$ and a finite $T\subset E\setminus\{s\}$. There are infinitely many primes $p\equiv7\pmod8$ at which $s$ succeeds and all $t\in T$ fail. Taking $T=E\cap[1,s-1]$ gives the claim about the exact minimum. In particular, the assertion holds for each individual $s$, including offsets of arbitrarily large size.

For each $t\in T$, take a distinct prime $q_t\equiv3\pmod4$ with $q_t\nmid t(s-t)$. We require

$$
p\equiv t+q_t\pmod{q_t^2}.
$$

The target for the norm $x^2+y^2\equiv t+q_t-s\pmod{q_t^2}$ is a unit. Every nonzero residue $u\bmod q_t$ is a sum of two squares. Indeed, the set of squares and $u$ minus that set each contain $(q_t+1)/2$ elements, so they intersect. Some coordinate of a resulting pair is nonzero modulo $q_t$. Adjust that coordinate by a multiple of $q_t$ to lift the solution modulo $q_t^2$. At 8 use $(x,y)=(1,2)$ when $s\equiv2\pmod8$, and $(1,1)$ when $s\equiv5\pmod8$.

By the Chinese remainder theorem obtain $x_0,y_0\bmod M$, with $M=8\prod_{t\in T}q_t^2$, satisfying these norm congruences. Form

$$
F(X,Y)=(MX+x_0)^2+(MY+y_0)^2+s.
$$

All its values are 7 modulo 8. Its constant is a unit modulo $M$, since it is odd and is $t\ne0\pmod{q_t}$ for each $t$. The coefficient of $X^2$ equals $M^2$, so the coefficients have greatest common divisor one. Its positive definite quadratic part precludes a factorization into rational affine linear polynomials. Its two partial derivatives are linearly independent, and $F(X,0)$ attains arbitrarily large odd values. With Iwaniec's notation its discriminants are $\Delta=-4M^4$ and $D=-4M^4s\ne0$. Theorem 1(ii) therefore gives

$$
\#\{p\le N:p\text{ prime},\ p=F(X,Y)\text{ for some }X,Y\in\mathbb Z\}
\gg_F N(\log N)^{-3/2}.
$$

Every one of these primes has the chosen Sun representation (take absolute values of the two free coordinates). For each $t\in T$ its residual has $q_t$-valuation exactly one and so is not a sum of two squares. The bound is for fixed $s,T$; the implicit constant can depend on both. [H. Iwaniec, *Primes represented by quadratic polynomials in two variables*, Acta Arithmetica 24 (1974), Theorem 1, pp. 435–436](https://matwbn.icm.edu.pl/ksiazki/aa/aa24/aa2451.pdf)

## The largest compatible offset has sharp lower ratio 41/100

Let $L(n)=\max(E\cap[1,n])$, ignoring any further arithmetic requirement on $n-L(n)$. For every positive $n\equiv7\pmod8$, one has $L(n)>41n/100$. Moreover, for each fixed $s\in E$ there are infinitely many integers $n\equiv7\pmod8$ with least successful offset exactly $s$ and with

$$
\frac{L(n)}n\longrightarrow\frac{41}{100}.
$$

In particular on this sequence *every* actual Sun representation leaves a binary norm at least $(59/100-o(1))n$. This sharp ratio concerns the largest compatible offset. It does not assert that the largest successful offset has this same limiting ratio.

For the uniform lower bound, take $A,B$ to be the largest powers of 9 and 25 at most $n$. Any of the eligible single terms $9^i,4\cdot9^i,25^j,4\cdot25^j$ of size at most $n$ can be paired with 1. Each is 1 or 4 modulo 8, hence is smaller than $n$. If one is at least $41n/100$ we have finished. Otherwise $4A>n$, since $9A>n$ and $4n/9>41n/100$. Thus $A>n/4$. If $4B\le n$, take $V=4B>4n/25$ by $25B>n$. Otherwise take $V=B>n/4>4n/25$. The compatible offset $A+V$ is greater than $41n/100$ and smaller than $82n/100$, as required.

For sharpness take pairs $k,h\to\infty$ with $4\cdot9^k/25^h\to1$. Such pairs exist since $\log 9/\log 25$ is irrational by unique prime factorization and multiples of an irrational number are dense modulo one. Write $H=\min(4\cdot9^k,25^h)$. In the preceding construction use $T=E\cap[1,s-1]$, hold $Y=0$ fixed, and take the largest sufficiently large $X\ge0$ for which $n=F(X,0)<H$. Consecutive values of this increasing quadratic differ by $O_F(\sqrt H)$ near $H$, whence $n/H\to1$. The same congruences still force $s$ to be the least successful offset. We make no primality assertion in this sharpness construction.

Since $4\cdot9^k>n$, the largest undecorated power of 9 below $n$ is at most $9^k$, and any first term of the form $4\cdot9^b\le n$ is at most $4\cdot9^{k-1}<9^k$. The inequality $25^h>n$ likewise bounds every possible second term by $4\cdot25^{h-1}$. Consequently

$$
L(n)\le9^k+4\cdot25^{h-1}
=\left(\frac14+\frac4{25}+o(1)\right)n.
$$

Together with the uniform lower bound this proves the limit. For the unrestricted sequence of represented inputs one may take the simpler quadratic $n=x^2+6$ with $x$ odd directly below $H$.

These results constrain searches that prescribe small offsets or require the binary residual to have small relative size. They provide no guarantee of a successful offset at an arbitrary prescribed integer.
