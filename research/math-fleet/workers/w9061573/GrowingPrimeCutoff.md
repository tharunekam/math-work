# Many large prime divisors are necessary for a counterexample

For a set of distinct moduli \(Q\), select one arbitrary residue per modulus and activate its deletion at \(n\ge q\). Write \(U\) for the full cylinder union in the profinite integers. For \(y>1\) set
\[
\lambda_{>y}(q)=\#\{p>y: v_p(q)=1\}.
\]
Repeated prime factors are excluded from this count. The following argument establishes an ordinary natural density under a condition on this number. It does not assume coherence, prime coprimality between moduli, or bounded total prime rank.

**Theorem.** At the threshold \(y(X)=\log X\), suppose
\[
\lim_{R\to\infty}\limsup_{X\to\infty}
  \min\left(1,\sum_{\substack{q\in Q,\ q\le X\\\lambda_{>y(X)}(q)>R}}1/q\right)=0 .
\]
Then the delayed union admits finite internal approximation in upper natural density. Its natural and logarithmic densities are both \(\mu(U)\). The same theorem holds for \(y(X)=(\log X)(\log\log X)^A\) for any fixed real \(A\), and for smaller thresholds.

In particular suppose \(q=d_q t_q\) with \(\Omega(t_q)\le r\) for a fixed \(r\), and \(d_q=O((\log q)^K)\) for some fixed \(K\). Then the conclusion holds. A reciprocal-negligible exceptional collection may be discarded at the observation cutoff. Such factorizations can be chosen with \(t_q\) the \(r\) largest prime factors, with multiplicity.

## The fiber estimate

We use the finite \(2^R\) counting inequality and quotient refinement from [RankRemainders.md](RankRemainders.md). The finite inequality is a previous result allowing multiple residues per quotient modulus. A proof and the citations there explain its role. [Fiber.lean](Fiber.lean) proves the exact quotient divisibility and integer activation identities.

First fix \(0<a<1\), \(R\ge0\), and use cutoff \(y=(\log X)^a\). We bound all \(q\le X\) with \(\lambda_{>y}(q)\le R\), even when the family included at each \(X\) changes. Write \(q=m h t\) uniquely. Here \(m\) contains all prime powers at primes at most \(y\), \(h\) contains the full powers at primes greater than \(y\) occurring with exponent at least two, and \(t\) is a squarefree product of at most \(R\) primes greater than \(y\). An active singleton contributes at most \(X/q\) integers through \(X\). The entire portion with \(h>1\) has reciprocal sum bounded by
\[
\prod_{p\le y}(1-1/p)^{-1}
\left[\prod_{p>y}(1+1/(p(p-1)))-1\right]
\sum_{t\le X,\,\Omega(t)\le R}1/t
\ll_R (\log y)y^{-1}(1+\log\log X)^R=o(1).
\]
This uses Mertens, \(\sum_{n>y}n^{-2}=O(1/y)\), and the reciprocal estimate by expanding a power of the prime harmonic sum.

Let \(H=(\log X)^C\) for fixed \(C>1+a\). For each prime \(\ell\le y\) the smallest power \(P_\ell>H\) divides every excluded modulus whose \(\ell\)-power exceeds \(H\). The reciprocal mass of all these exclusions is at most \(\pi(y)(1+\log X)/H=o(1)\). The retained \(m\)'s therefore divide
\[
L_0=\prod_{\ell\le y}\ell^{\lfloor\log H/\log\ell\rfloor},\qquad
\log L_0\le\pi(y)\log H=O_{a,C}(y).
\]
For a fixed finite head \(F\subset Q\), enlarge \(L_0\) by taking its lcm \(L\) with the period of the head. Each remaining \(q=mt\) refines to \(\operatorname{lcm}(q,L)=Lu\) where \(u\mid t\). In a fiber \(n=b+Lj,\ 0\le b<L\), compatibility selects one residue class for \(j\bmod u\); under the strengthened activation \(n\ge Lu\), exactly \(j\ge u\) are eligible. The range \(j\le\lfloor X/L\rfloor\) ensures there is no cumulative rounding cost across fibers. Sum the finite inequality over the fibers outside the full head, to bound their count by \(2^R X\,\mu(U\setminus U_F)\). Fixed full and delayed heads have only finitely many discrepant integers.

Omit \(n\le X/\log X\) at relative cost \(o(1)\). Any further actual hit lost to the stronger activation has \(t>Y=X/(L\log X)\), because \(n<Lu\le Lt\). Distinct original moduli ensure at most one per pair \((m,t)\). With the reciprocal sum of all smooth \(m\) bounded by \(O(\log y)\), the relative error for \(R\ge1\) is
\[
O_R\left((\log y)(1+\log\log X)^{R-1}
            \frac{1+\log L+\log\log X}{\log X}\right)=o_{a,R,C,F}(1).
\]
Use the elementary almost-prime interval estimate given in [RankRemainders.md](RankRemainders.md), applicable since \(Y\ge\sqrt X\) eventually. For \(R=0\) the shell is empty. The resulting bound outside \(F\) is \(2^R\mu(U\setminus U_F)+o(1)\) for the low-rank part, with constants independent of the residue choices except through the old head.

## Reaching primes of size log X

Write \(b=\log\log X\). Fix \(A,R\), put \(y=(\log X)b^A\), choose \(K=R+2\) and then \(C_0>R+K+2+|A|\). Take \(z=(\log X)/b^{C_0}\). First discard the \(h>1\) rough powers beyond \(y\) by the preceding Euler product bound, still \(o(1)\). The prime reciprocal mass in \((z,y]\) is \(O_{A,C_0}(\log b/b)\) by Chebyshev and partial summation.

Under the normalized reciprocal distribution of \(y\)-smooth integers, divisibility by fixed distinct primes \(p_1,\ldots,p_k\le y\) has probability \(1/\prod p_i\), by the Euler product. Therefore the entire mass of \(y\)-smooth \(m\) with more than \(K\) distinct prime divisors in \((z,y]\) is
\[
O(\log y)\,\biggl(\sum_{z<p\le y}1/p\biggr)^{K+1}/(K+1)! .
\]
Multiply by \(O_R((1+b)^R)\) for the remaining rough part of rank at most \(R\). The result is \(o(1)\). Every surviving \(q\) has at most \(R+K\) exponent-one prime factors beyond \(z\). Reapply the fiber proof with \(y\) there replaced by \(z\), and \(R\) by \(R+K\). In detail, the repeated powers beyond \(z\) again cost \(O((\log z)(1+b)^{R+K}/z)\). One may take the small-power cutoff \(H=(\log X)^4\); then \(\log L_0=O(z)\). The shell error is \(O_{R,K,F}((1+b)^{R+K}(1+z+b)/\log X)=o(1)\). This gives an upper bound \(2^{R+K}\mu(U\setminus U_F)+o(1)\) for the original low-rank portion.

For a specified error choose \(R\) using the hypothesis before choosing the finite head \(F\). Its Haar deficit can be made arbitrarily small after \(R+K\) is fixed, since finite head unions increase to \(U\). Sum the high-rank reciprocal tail and the low-rank bound. The finite heads are eventually periodic with the stated Haar densities. This proves the theorem.

In the factorization corollary, all sufficiently large \(q\le X\) satisfy \(d_q\le C(\log X)^K\), so the number of prime factors of \(d_q\) above \((\log X)^a\) is at most \(K/a+O(1)\). The first fiber estimate suffices.

## Why the residual needs new information

Even with \(y=\log X\), products of \(R+1\) distinct primes in \((2\log X,X^{1/(2R+2)}]\) have divergent reciprocal mass for any fixed \(R\). Nor is the physical coverage of the high-rank witnesses necessarily small. With all even moduli and zero residues, nearly every even integer is hit by a modulus \(2\prod_{j=1}^{R+1}p_j\) with distinct \(\log X<p_j\le X^{1/4}\). Indeed the number of such prime divisors of an integer through \(X/2\) has mean tending to infinity and variance \(O(\text{mean}+1)\), by summing the single and pair divisibility counts. The odd integers still survive. The mass of hits outside finite heads is what remains to be controlled.

The finite bounded-rank result and the idea of refining to the integer fibers are from [bounded prime rank](https://erdosproblems.ai/wiki/research/erdos_25/bounded_prime_rank) and [squarefull kernel truncation](https://erdosproblems.ai/wiki/research/erdos_25/squarefull_kernel_truncation). No historical priority claim is made. The unrestricted theorem has no complete Lean proof here.
