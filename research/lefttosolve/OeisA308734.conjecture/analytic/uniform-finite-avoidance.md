# Exponent height for a bounded number of obstructing primes

**Uniform theorem.** For each \(k\ge1\) there is an explicit integer \(H(k)\) independent of the sizes of the primes and of \(n\) with the following property. Suppose \(4\nmid n\), and \(P\) consists of at most \(k\) primes \(3\bmod4\). Each \(p\in P\setminus\{3\}\) is assumed to be non-Wieferich for at least one of 3 or 5. Then with \((a,c)=(1,1),(0,1),(0,0)\) respectively for \(n\bmod4=1,2,3\), there are \(2\le b\le H(k),\ 0\le d\le H(k)\) for which every \(v_p(n-4^a9^b-4^c25^d)\) is 0 or 2. The fixed dyadic choices make the residual 1 modulo 4. It is positive as soon as \(n>8\cdot25^{H(k)}\).

Set \(z_0=3\). For \(0\le i\le k\) define
\[
L_i=\operatorname{lcm}\bigl(9,\{p^2(p-1):3<p\le z_i,\ p\equiv3\bmod4\}\bigr),\quad
h_i=1+(k+1)L_i,\quad z_{i+1}=8\cdot25^{h_i}.
\]
Take \(H(k)=h_k\). Among the \(k+1\) disjoint intervals \((z_i,z_{i+1}]\) one contains no element of \(P\). For its index \(i\), use the previously proved local lifting lemma only on \(P\cap[2,z_i]\). It supplies \(2\le b_0\le L_i+1,\ 0\le d_0<L_i\), and all shifts \(b=b_0+tL_i,\ d=d_0\) preserve the valuations at these primes. This uses the nine-period choice for the exponent of 25 at 3 and the unit-order lifts at the remaining smaller primes. For \(0\le t\le k\) the offsets are distinct positive integers at most \(z_{i+1}\). Every remaining \(p\in P\) exceeds \(z_{i+1}\). Thus its residue \(n\bmod p\) excludes at most one offset, even when simply requiring valuation zero. If the smaller set is empty, there are still only \(k\) such primes; one of \(k+1\) offsets survives. This proves the claim. Regularity is only used on the lower set. [Local lifting lemma](../obstruction/FINITE_PRIME_LIFTING.md)

In particular \(k(n)=\max(\{k\ge1:8\cdot25^{H(k)}<n\}\cup\{0\})\) tends to infinity with \(n\). Every eligible list of at most \(k(n)\) primes is avoided by exponents of size \(O(\log n)\) giving a positive residual. The displayed recurrence makes this inverse grow very slowly. This can also be read without regularity assumptions outside the cutoff \(z_i\) in the successful split.

## Simultaneous residuals can require many different obstructors

There are arbitrarily large **represented** \(n\equiv7\bmod8\) with \(k\gg\sqrt{\log n}\) positive failed residuals such that no inert prime divides two of them. In particular their odd-valuation obstructors are pairwise disjoint, so every cover of these failures needs at least \(k\) primes.

For \(1\le i\le k\) set \(s_i=9^i+25\) and \(s_*=9^{k+1}+25\). Let \(D\) be the squarefree product of the primes \(3\bmod4\) dividing
\[
3\prod_{h=1}^{k}(9^h-1).
\]
It contains all inert prime divisors of \(s_i-s_j\) and \(s_*-s_i\). Its logarithm is \(O(k^2)\). No inert prime divides any \(s_i\) or \(s_*\): a prime \(3\bmod4\) dividing a sum of two squares divides both roots, and these roots are a power of 3 and 5. Choose distinct primes \(q_i\equiv3\bmod4\) outside \(D\). We may take \(q_i\ll k^2\log(2k)\): at most \(O(k^2)\) primes divide \(D\), and the fixed-modulus prime number theorem bounds the \(j\)-th such prime by \(O(j\log(2j))\).

Impose \(n\equiv0\bmod D\), \(n\equiv s_i+q_i\bmod q_i^2\), and \(n\equiv7\bmod8\). We can arrange an actual representation \(n=s_*+x^2+y^2\). At each \(p\mid D\), the required norm residue \(-s_*\) is a unit. At \(q_i^2\) the required norm residue \(s_i+q_i-s_*\) is a unit since \(q_i\nmid D\) and all inert prime divisors of \(s_i-s_*\) are in \(D\). Every unit modulo an odd prime square is represented by the binary norm: intersect the square residues and the target minus the square residues modulo the prime, then lift a nonzero coordinate by a multiple of the prime. The same field argument works modulo each \(p\mid D\). At 8 use \(x\equiv1,\ y\equiv2\) and \(s_*\equiv2\). Apply the Chinese remainder theorem separately to \(x,y\). For \(M=8D\prod_i q_i^2\), choose \(M\le x<2M,\ 0\le y<M\). Thus \(n>s_*\) and \(\log n=O(k^2)\). These \(n\) are unbounded since \(M\) contains \(k\) distinct primes.

Each \(v_{q_i}(n-s_i)=1\). An inert prime dividing two different residuals would divide their difference and hence \(D\). It would then divide \(n\) and \(s_i\), a contradiction. This proves the disjointness assertion using the **same integer \(n\)** throughout. The witnesses \(s_i\) are in the actual positive-exponent mixed-base family. Moreover \(\log n\ge2\log M\gg k\log k\) since \(M\) has \(k\) distinct squared prime factors, whereas \(\log s_*=O(k)\). Consequently even the restricted search \(s\le n^\eta\) includes all these failed offsets and the successful one for every fixed \(\eta>0\) and sufficiently large \(k\).

This disproves an iterated-log upper bound on the number of primes needed to cover the already failing offsets of an arbitrary input, even when that input has a different valid witness. On the other hand the class-7 grid has \(O((\log n)^2)\) offsets, so choosing one bad prime per failed offset gives only that quadratic-log upper bound on a minimum cover. Its full union has the crude upper bound \(O((\log n)^3/\log\log n)\), using \(\omega(m)\ll\log n/\log\log n\) for \(m\le n\), which follows because the product of \(h\) distinct primes is at least \(h!\). The constructed represented examples leave open a stronger cover bound specifically under the hypothesis that *all* offsets fail.

## An independence-only control

The two distinct odd primes 883 and 2647 are both 1 modulo \(441\). Replace root bases 3,5 by these primes. For every \(n\equiv2903\bmod3528\), one has \(n\equiv7\bmod8\), \(n\equiv2+3\bmod9\), \(n\equiv5+7\bmod49\). Modulo 8 the three possible dyadic shapes are \((1,1),(4,1),(1,4)\) for the coefficients of the restricted squares. The first has offset 2 modulo 9 and hence residual valuation one at 3, and the others have offset 5 modulo 49 and hence residual valuation one at 7. There are infinitely many holes despite multiplicatively independent odd bases. In the original problem 3 supplies the specific initial lift through powers of 25 modulo 27, and 5 itself is split in the Gaussian integers.
