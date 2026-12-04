# Disjoint LCM divisibility at polynomial height

Write $M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)$ for integers $n\ge0, k\ge1$. For **every fixed real $A>0$**, there are only finitely many triples with
\[
            m\ge n+k,\qquad m\le k^A,\qquad M(m,k)\mid M(n,k). \tag{1}
\]
Equivalently, for every $\varepsilon>0$, all such one-way divisibilities with sufficiently large $m$ have $k<m^\varepsilon$. The assertion applies in particular to equal LCMs. Its quantifiers allow isolated triples and sequences for which the height exceeds every fixed power of the length. No numerical value for the finite threshold is claimed.

## Size and separation from each fixed rational direction

Suppose for a contradiction that (1) has infinitely many triples with $A$ fixed. Pass to a sequence with $k\to\infty$. A prime in $(m,m+k]$ is larger than every earlier term, so the later block is prime-free. Baker, Harman and Pintz [1, Theorem 1] give a prime in $[z-z^{0.525},z]$ for every sufficiently large real $z$. Apply this at $z=m+k$: if $k>(m+k)^{0.525}$ the prime is strictly above $m$. Thus $k\le(2m)^{0.525}$ and eventually $m>k^{3/2}$.

Put $\lambda_s=\operatorname{lcm}(1,\ldots,s)$. For any $s$ consecutive positive integers, their product divided by their LCM divides $(s-1)!$ and is a multiple of $s!/\lambda_s$. Indeed at each prime-power level $q=p^e$ the excess count above one is at most $\lfloor (s-1)/q\rfloor$ and at least $\max(0,\lfloor s/q\rfloor-1)$. Summing over $e$ proves both assertions. In particular, if $P_k(n)$ is the earlier product, then by one-way divisibility
\[
       (m/(n+k))^k<P_k(m)/P_k(n)\le\lambda_k/k<3^k
\]
using [2, Theorem 12]. Therefore $n>m/4$ eventually.

For each fixed nonzero integer pair $(h_1,h_2)$, there is a fixed $\eta_h>0$ such that eventually
\[
               |h_1m+h_2n|> k^{1+\eta_h}.                    \tag{2}
\]
The cases of equal signs or a zero coefficient follow from $n>m/4$. For opposite signs, divide out a common factor and switch sign to write $D=vm-un$ with positive coprime $u,v$. For $u=1, v\ge2$ we have $D\ge m$. For $u\ge2$, keep the later terms $B\equiv1\pmod u$. These $s=k/u+O(1)$ terms form an arithmetic progression of step $u$. No prime dividing $u$ occurs. Every other prime power is visited with unit step, so the product divided by their LCM divides $(s-1)!$ by the same upper count. Their LCM $L$ thus exceeds $(m/k)^s$. In the case $u=v=1$, keep all $k$ later terms and obtain the same lower bound with $s=k$.

Every maximal prime power in $L$ has both a later owner $B$ and an earlier owner $C$ by (1). It divides $vB-uC\ne0$. For $u\ge2$ the latter is nonzero modulo $u$, and for $u=v=1$ the two blocks are disjoint. All such differences belong to the integer interval
\[
             [D+v-uk,\ D+vk-u]
\]
of length $S=(u+v)(k-1)+1$. If this interval contains zero, its nonzero absolute values have LCM dividing $\lambda_S<3^S$. Otherwise those absolute values form an interval of $S$ consecutive positive integers with maximum $T\le |D|+(u+v)k$. Its LCM is at most $\lambda_S\binom TS\le(3eT/S)^S$ by the lower excess-count bound. Thus in either case, for a fixed $C_{u,v}>1$,
\[
    (m/k)^s < L \le [C_{u,v}(1+|D|/k)]^{(u+v)k}.
\]
For all sufficiently large $k$, use $s\ge k/(2u)$ and $m>k^{3/2}$ to get $1+|D|/k>C_{u,v}^{-1}k^{1/(4u(u+v))}$. This proves (2), for example with $\eta_h=1/(8u(u+v))$ in these cases. The direction is fixed before taking the limit; no common exponent for all integer directions is needed.

## Prime witnesses from a fixed rectangle

Along this sequence, on the two-dimensional torus form the probability measure with masses proportional to $\log p$ at
\[
          \bigl(\{-m/p\},\{-n/p\}\bigr),\qquad 2k<p\le3k,
\]
where $p$ is prime. The total weight is $k+o(k)$ by the prime number theorem. For every fixed nonzero integer frequency $h$, the numerator of its Fourier coefficient is a reciprocal-prime sum at $T=-(h_1m+h_2n)$. By (1) and (2), for $P=2k$ this satisfies $P^{1+\eta_h/2}\le |T|\le P^{A+2}$ eventually. Equation (1) of the companion note gives an $o(k)$ bound, uniform in this entire frequency range. All nonconstant Fourier coefficients of the measures therefore converge to zero.

By uniform approximation of continuous functions by trigonometric polynomials, the measures converge weakly to normalized area. The boundary of the open rectangle
\[
                 (1/8,1/4)\times(5/8,3/4)
\]
has area zero, so its limiting measure is $1/64$. In particular it contains a prime witness for all sufficiently large members of the sequence. For such a prime its least residue $j=(-m\bmod p)$ is positive and less than $p/4\le3k/4<k$. Hence $p\mid m+j$. The residue $i=(-n\bmod p)$ is greater than $5p/8>k$, and $p>k$, so none of $n+1,\ldots,n+k$ is divisible by $p$. This contradicts (1).

The contradiction proves finiteness for every fixed $A$. For the equivalent statement, take $A=1/\varepsilon$. Every failure of $k<m^\varepsilon$ satisfies $m\le k^A$.

## References

1. R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, Theorem 1. https://doi.org/10.1112/plms/83.3.532
2. J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 12. https://doi.org/10.1215/ijm/1255631807
3. See PRIME_PHASE.md for the companion proof of the uniform exponential-sum bound and its two primary references.
