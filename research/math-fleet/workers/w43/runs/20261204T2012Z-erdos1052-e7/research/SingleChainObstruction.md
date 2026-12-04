# Finite completions along one chain of odd primes

Fix an odd integer \(c\), an odd prime \(q_0\mid c\), and the unitary divisor sum \(F=\sigma^*(c)=2^s u\), with \(u\) odd. Since \(c>1\), \(s\ge1\). Consider completions \(n=2^a c\prod_{i=1}^k q_i\) in which the \(q_i\) are distinct new odd primes coprime to \(c\), and

\[
q_i+1=2^{b_i}q_{i-1},\qquad b_i\ge1,\quad 1\le i\le k.
\]

These hypotheses fix every component outside one chain. A residual forest with two independent chains or additional Mersenne starts requires a separate argument.

## Terminal equality

Put \(K=s-1\), \(B_0=0\), \(B_i=b_1+\cdots+b_i\), and \(B=B_k\). Multiplication of the edge identities and cancellation of consecutive labels give

\[
\prod_{i=1}^k\frac{q_i+1}{q_i}=\frac{2^B q_0}{q_k}.
\]

Unitary perfection gives \((2^a+1)F\,2^Bq_0=2^{a+1}c q_k\). Taking the exact two-adic valuation gives \(a=K+B\), because \(a>0\) and every factor apart from the displayed powers of two is odd. Thus

\[
c q_k=u q_0(2^{K+B}+1).
\]

The empty chain has \(B=0\) and the single possible exponent \(a=K\). For the remainder assume \(k\ge1\). Reduce \(u q_0/c=P/d\) to lowest terms. Both \(P\) and \(d\) are positive and odd. The terminal identity reads \(d q_k=P(2^{K+B}+1)\). If \(P>1\), then \(P\mid q_k\). Primality forces \(P=q_k\), so \(d=2^{K+B}+1\). This case permits at most one value of \(a\), determined by \(d-1\).

## The binary digits when \(P=1\)

Expanding the recurrence gives

\[
q_k=2^B q_0-E,\qquad E=\sum_{i=1}^k 2^{B-B_i}.
\]

The increasing \(B_i\) give distinct bits. The final summand is 1, and \(1\le E\le2^B-1\). Set \(S=dq_0-2^K\). The terminal identity is equivalent to

\[
dE=2^B S-1.
\]

If \(d=1\), the bounds on \(E\) force \(S=1\) and \(E=2^B-1\). Thus every bit is present, every \(b_i=1\), and \(q_i=2^{K+i}+1\). Since \(q_0\) is an odd prime, \(K\ge1\). For odd \(K>1\), \(q_0\) would be divisible by 3 and greater than 3. For even \(K\ge2\), \(q_1\) would have that property. For \(K=1\), \(q_0=3,\ q_1=5,\ q_2=9\). Consequently \(B\le1\). This case accounts exactly for the endpoint whose binary representations terminate or have an all-ones tail.

Suppose now \(d>1\). Then \(0<R=S/d<1\), with \(\gcd(S,d)=1\) since \(d\) is odd. The reduced denominator is odd and greater than one, so \(R\) has a unique infinite binary expansion. The equality \(2^BR=E+1/d\) gives both necessary conditions

\[
E=\lfloor2^B R\rfloor,\qquad 2^BS\equiv1\pmod d .
\]

Removing the last \(B-j\) bits gives \(\lfloor E/2^{B-j}\rfloor=\lfloor 2^jR\rfloor\) for \(0\le j\le B\). Thus every intermediate label and every gap \(b_i\) is determined by \(B\) and the fixed rational \(R\). At any one-bit position \(j\), the label equals \(2^j q_0-\lfloor2^jR\rfloor\). Conversely, take a positive \(B\) satisfying the displayed congruence. The last bit of \(\lfloor2^B R\rfloor\) is one, since \(dE=2^B S-1\) is odd. Reading its one-bit positions gives a sequence satisfying the edge recurrences. If every label is a new prime coprime to \(c\), reversing the calculation proves the numerical unitary-perfect balance. Strict growth follows from \(q_i\ge2q_{i-1}-1>q_{i-1}\).

## An explicit bound

Let \(L=\operatorname{ord}_d(2)\). If no \(j\in\{1,\ldots,L\}\) has \(2^jS\equiv1\pmod d\), no completion can exist. Otherwise write \(J\) for that unique \(j\). The terminal positions are \(B=J+hL\) with \(h\ge0\). Every earlier position \(J+iL\) for \(0\le i\le h\) also has remainder one and therefore has a one-bit label. Those mandatory labels are

\[
Q_i=\frac{2^{K+J+iL}+1}{d},\qquad
Q_{i+1}=2^LQ_i-\frac{2^L-1}{d}.
\]

They strictly increase. If \(Q_0\) is composite, no prime completion reaches \(J\). If \(Q_0\) is prime, the displayed affine map induces a permutation modulo \(Q_0\), because its multiplier is a power of two and \(Q_0\) is odd. Some positive iterate \(t\le Q_0\) returns the residue of \(Q_0\) to itself. Then \(Q_t>Q_0\) is divisible by \(Q_0\). A prime completion must therefore have \(h<Q_0\), giving

\[
a\le K+J+(Q_0-1)L .
\]

This effective bound depends on the fixed components. The argument gives no uniform bound as \(c\), the other chain components, or the number of independent chains vary.

## Infinite-chain formulation and accepted Lean results

For an infinite prime chain, the normalized endpoint tends to \(q_0-r\), where \(r=\sum_{i\ge1}2^{-B_i}\). Its abundance tends to \(q_0/(q_0-r)\). If this limit were rational, \(r\) would be rational. Its infinite binary digit sequence would be eventually periodic, including the all-ones expansion for a dyadic endpoint. The positive gaps \(b_i\) would then be eventually periodic. Each repeating block gives a fixed affine map on labels, whose orbit modulo an earlier prime returns to zero. That contradicts strict prime growth.

The accepted source at upstream commit e96059cd712c0485b7881be7211deb3d0b3f41e4 already contains the general one-chain finiteness theorem. Reduction R2.H2.R20 proves finite_single_large_chain even when its initial prime can vary. Its H1 and H2 explicitly retain supports that fail HasSingleLargeChain. R21 covers two synchronized chains, and R22 treats a Mersenne star with an additional ordinary chain. Their respective Git blobs are 7fc5e1e508f98302e51ae7fa7fea0de95273203e, f178e0561b58def8995a76d4872e32d401e5eaef and bc41315072ae66eb0596ee3eda47344de6f465d5. [R20](https://github.com/lefttosolve2/open-math-agents/blob/e96059cd712c0485b7881be7211deb3d0b3f41e4/reductions/Erdos1052.erdos_1052.R2.H2.R20.lean) · [R21](https://github.com/lefttosolve2/open-math-agents/blob/e96059cd712c0485b7881be7211deb3d0b3f41e4/reductions/Erdos1052.erdos_1052.R2.H2.R21.lean) · [R22](https://github.com/lefttosolve2/open-math-agents/blob/e96059cd712c0485b7881be7211deb3d0b3f41e4/reductions/Erdos1052.erdos_1052.R2.H2.R22.lean)

The accepted affine_shift_prime_chain_length bounds a finite orbit directly, and no_eventually_periodic_exponents excludes periodic exponents on infinite prime chains. The source credits the affine obstruction to PR 50151. Its physical-ray child requires finite prefixes inside varying supports and allows additional components. That hypothesis does not fix the rational residual abundance of the extracted chain. A search of nearby reduction statements has identified no open exact leaf that the fixed-component argument completes. The explicit binary-digit and terminal-congruence derivation above is an ordinary proof with a narrower hypothesis than R20. [Accepted affine and periodic results](https://github.com/lefttosolve2/open-math-agents/blob/e96059cd712c0485b7881be7211deb3d0b3f41e4/reductions/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1.R1.H1.R1.lean)
