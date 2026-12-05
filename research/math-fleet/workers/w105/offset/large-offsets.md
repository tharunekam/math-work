# A stronger lower bound for the restricted offset in Sun's four-square problem

Let the restricted offset of a representation be the integer
\(S=4^a9^b+4^c25^d\). For a represented integer \(n\), let \(m(n)\) be the least such offset in a representation of \(n\). There are an absolute constant \(c>0\) and infinitely many represented \(n\equiv7\pmod 8\) for which
\[
m(n)>\exp\!\left(\frac{c\sqrt{\log n}}{(\log\log n)^{1/4}}\right).
\]
The [earlier W25 construction](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/obstruction/REQUIRED_OFFSET_HEIGHT.md) gives exponent \(1/2\) on the denominator. Here a set of small primes rules out many offsets at once. This bounds the search necessary on some inputs that have a solution. Whether every input has a solution remains open.

## Choosing the offset of a known representation

Fix a sufficiently large integer \(B\). Squares modulo 8 are 0, 1 and 4. Four squares with sum 7 modulo 8 must therefore have residues 1, 1, 1 and 4. The restricted offset in any such representation belongs to one of the families
\[
9^b+25^d,\qquad 4\cdot9^b+25^d,\qquad 9^b+4\cdot25^d.
\]
Let \(\mathcal S\) be all distinct offsets from these families up to \(B\). Put
\[
H=1+\lfloor\log_9 B\rfloor,\quad
K=3H(1+\lfloor\log_{25}B\rfloor),\quad z=K.
\]
Then \(|\mathcal S|\le K\). Choose \(h\) uniformly in \([H,2H-1]\) and write \(S_*=9^h+1\). Every choice satisfies \(B<S_*\le9B^2+1\) and \(S_*\equiv2\pmod8\).

## The small primes

Use all primes \(7\le p\le z\) with \(p\equiv3\pmod4\). For each independently sample two uniform residues \(x_p,y_p\bmod p^2\). For \(s\in\mathcal S\), remove \(s\) if for some such prime
\[
p\mid S_*+x_p^2+y_p^2-s,\qquad p^2\nmid S_*+x_p^2+y_p^2-s.
\]
Any integer congruent to this residual modulo \(p^2\) cannot be a sum of two squares. Indeed \(-1\) is a nonsquare modulo \(p\), so divisibility of a binary norm by \(p\) forces both coordinates to be divisible by \(p\).

If \(s-S_*\ne0\pmod p\), exactly \(p+1\) pairs modulo \(p\) give that norm. This follows from the norm homomorphism on the cyclic group \(\mathbb F_{p^2}^{\times}\), whose kernel has size \(p+1\). At each of the pairs at least one coordinate is a unit, so exactly one in \(p\) lifts hits the prescribed norm modulo \(p^2\). Hence the probability of removal at this prime equals \(1/p-1/p^3\). If \(p\mid s-S_*\), use the upper bound 1 on survival. Conditional on \(h\), independence gives the following bound on the survival probability of \(s\).
\[
\prod_p(1-1/p+1/p^3)\ 
\prod_{p\mid S_*-s,\ p\ \text{used}}\left(1+\frac1{p-1}\right).
\]
The first product is \(O((\log z)^{-1/2})\). Divide each factor by \(1-1/p\), use convergence of the product of the resulting \(1+O(p^{-3})\), and apply Mertens' theorem in the progression 3 modulo 4. [K. S. Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

## Uniform control of the second product

Let \(P\) be the product of the primes used and put \(o(d)=\operatorname{ord}_d(9)\) for \(d\mid P\), with \(o(1)=1\). Expanding the second product gives the sum of \(1/\varphi(d)\) over \(d\mid P\) with \(9^h\equiv s-1\pmod d\). For each \(d\), the congruence either has no solutions or specifies one exponent class modulo \(o(d)\). Its probability on the interval of length \(H\) is at most \(1/o(d)+1/H\).

The sum \(\sum_{d}1/(\varphi(d)o(d))\) over squarefree \(d\) coprime to 9 converges. To see this, let \(A(T)\) be the sum of \(1/\varphi(d)\) over these \(d\) with \(o(d)\le T\). Their primes divide \(Q_T=\prod_{1\le j\le T}(9^j-1)\), with \(\log Q_T=O(T^2)\). Thus
\[
A(T)\le\prod_{p\mid Q_T}(1-1/p)^{-1}=O(\log(2T)).
\]
Mertens' product bound gives this estimate for the factors with \(p\le T^3\). For larger primes the sum of their reciprocals is \(O(T^2/T^3)\), since \(Q_T\) has \(O(T^2)\) distinct prime factors. Summing over the dyadic ranges of \(o(d)\) proves convergence. The rounding contribution is
\[
H^{-1}\sum_{d\mid P}1/\varphi(d)
=H^{-1}\prod_{p\mid P}(1-1/p)^{-1}
=O(\log(2z)/H).
\]
This is bounded uniformly as \(B\) grows. The average of the second product is consequently \(O(1)\), uniformly in \(s\). By linearity of expectation some choice of \(h\) and residue pairs leaves only \(O(K/\sqrt{\log z})\) offsets. Independence between distinct offsets is unnecessary.

## Constructing the integer

For each surviving \(s\) choose a different prime \(q\equiv3\pmod4\), greater than \(z\), with \(q\nmid S_*-s\). All can be chosen below \(C K\log K\) for an absolute constant \(C\). Indeed the prime number theorem in this fixed progression supplies more than \(2K\) eligible primes by size for large enough \(C\). Fewer than \(K\) have previously been used and the positive difference \(S_*-s\le 9B^2+1\) has only \(O(\log B)\) distinct prime factors. Choose residues modulo \(q^2\) giving
\[
x_q^2+y_q^2\equiv s+q-S_*\pmod{q^2}.
\]
The right side is a unit modulo \(q\). The same finite-field norm count and unit-coordinate lift prove that the congruence is solvable. [Prime number theorem in arithmetic progressions](https://dlmf.nist.gov/27.11)

Apply the Chinese remainder theorem to the two coordinates separately, adding \(x\equiv1\) and \(y\equiv2\pmod8\). Set \(M=8\prod_p p^2\prod_q q^2\) and choose \(0\le x,y<M\). For \(n=S_*+x^2+y^2\), the displayed representation uses restricted roots \(3^h\) and 1. We have \(n\equiv7\pmod8\), and every \(s\le B\) in \(\mathcal S\) is excluded by its prime. Also \(n<S_*+2M^2\). Chebyshev's bound \(\sum_{p\le z}\log p=O(z)\) and the bound on the number of survivors yield
\[
\log n=O\!\left(\log B+z+\frac{K\log K}{\sqrt{\log z}}\right)
=O\!\left((\log B)^2\sqrt{\log\log B}\right).
\]
Since \(n>B\), rearranging gives the asserted lower bound on \(m(n)\). Taking arbitrarily large \(B\) gives an unbounded sequence of represented integers.
