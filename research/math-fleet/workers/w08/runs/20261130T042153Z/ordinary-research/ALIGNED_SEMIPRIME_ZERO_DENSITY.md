# The paid simultaneous semiprime branch has zero density

This is an ordinary mathematical consequence of the exact semiprime branch
studied in the selected repository. It is not a Lean verification result, an
endpoint existence theorem, or a disproof of the original existential problem.
The argument is self-contained and uses no prime number theorem or distribution
theorem for primes in arithmetic progressions.

## 1. The branch and the counting statement

Write

\[
C(N)=\binom{2N}{N},\qquad W_L(N)=\prod_{j=0}^{L-1}(N-j).
\]

Fix an integer width \(L\ge1\). Consider endpoints \(N\ge L\) for which
\(W_L(N)\mid C(N)\), and for which every normalized window term has a
factorization

\[
N+1-c=c\,p_cq_c,\qquad 1\le c\le L,
\]

with distinct primes \(L<p_c<q_c\). Additional reduced-factorial alignment or
small-prime conditions may be imposed. Let \(B_L(X)\) count any subset of these
endpoints with \(N\le X\).

Then, for \(X\ge1\),

\[
B_L(X)\le
\binom{\pi(\lfloor\sqrt{2X}\rfloor)}{2},
\tag{1}
\]

where \(\pi(y)\) counts primes at most \(y\). In particular,

\[
B_L(X)=o(X).
\tag{2}
\]

Only the factorization and payment at \(c=1\) are needed. Therefore the same
conclusion applies to every narrower branch obtained by adding the remaining
simultaneous factorizations, alignment, or exact residue tests.

## 2. Why the first pair must be balanced

At \(c=1\), write \(N=pq\) with distinct primes \(p<q\). Since the descending
window contains \(N\), whole-window divisibility implies \(q\mid C(N)\).

Suppose instead that \(q\ge2p\). Equality is impossible because \(2p\) is
composite, so \(q>2p\). Consequently \(2N=2pq<q^2\). The only multiples of
\(q\) contributing to the factorial valuations are then the first powers,
giving

\[
v_q((2N)!)=2p,\qquad v_q(N!)=p,
\]

and hence \(v_q(C(N))=2p-2p=0\). This contradicts payment at \(q\). Thus

\[
q<2p,\qquad q^2<2pq=2N.
\tag{3}
\]

For \(N\le X\), both \(p\) and \(q\) are therefore at most
\(\lfloor\sqrt{2X}\rfloor\). Unique factorization makes the unordered pair
\(\{p,q\}\) unique for each endpoint. There are at most the number of
two-element subsets of these primes, which proves (1). This is an upper bound;
most pairs counted there need not meet any other window condition.

## 3. A self-contained proof that primes have zero density

Fix an integer \(K\ge2\), and set

\[
P_K=\prod_{p\le K}p,\qquad
\rho_K=\prod_{p\le K}\left(1-\frac1p\right),\qquad
H_K=\sum_{n=1}^{K}\frac1n.
\]

Every prime greater than \(K\) is coprime to \(P_K\). Each complete block of
\(P_K\) consecutive integers has exactly \(\varphi(P_K)=P_K\rho_K\)
integers coprime to \(P_K\), by the Chinese remainder theorem. Counting complete
blocks and bounding the remaining block by \(P_K\) gives, for every real
\(y\ge1\),

\[
\pi(y)\le K+\rho_K y+P_K.
\tag{4}
\]

The finite Euler product of geometric series satisfies

\[
\rho_K^{-1}
=\prod_{p\le K}\left(1+\frac1p+\frac1{p^2}+\cdots\right)
\ge\sum_{n=1}^{K}\frac1n=H_K.
\tag{5}
\]

Indeed, each integer \(1\le n\le K\) has all its prime factors at most \(K\),
so its reciprocal appears among the nonnegative terms of that finite product.
There is no exchange of an infinite product over primes with a limit here:
\(K\) is fixed, and the product has finitely many convergent geometric-series
factors.

For this fixed \(K\), divide (4) by \(y\) and let \(y\) tend to infinity.
Using (5),

\[
\limsup_{y\to\infty}\frac{\pi(y)}y
\le\rho_K\le\frac1{H_K}.
\tag{6}
\]

Finally \(H_K\to\infty\). For example, grouping the terms between consecutive
powers of two gives \(H_{2^m}\ge1+m/2\). Since (6) holds for every fixed
\(K\), it follows that \(\pi(y)=o(y)\).

## 4. An explicit finite-height upper bound

Put \(C_K=K+P_K\). Combining (1), (4), and (5) yields

\[
B_L(X)
\le\frac12\left(\frac{\sqrt{2X}}{H_K}+C_K\right)^2
=\frac{X}{H_K^2}
 +\frac{C_K\sqrt{2X}}{H_K}
 +\frac{C_K^2}{2}.
\tag{7}
\]

First let \(X\to\infty\) with \(K\) fixed. Then
\(\limsup B_L(X)/X\le H_K^{-2}\). Letting \(K\to\infty\) proves (2).
The constants in (7) are large; its purpose is to make the order of limits and
the elementary density argument explicit, not to claim an efficient numerical
search bound.

## 5. Every fixed alignment progression has relative density zero

Fix an integer modulus \(M\ge1\) and a residue class \(a\). The number of
integers \(N\in[L,X]\) in that class is

\[
D_{M,a,L}(X)=X/M+O_{M,L}(1).
\]

The branch endpoints in this progression are a subset of the endpoints counted
by \(B_L(X)=o(X)\). Therefore

\[
\frac{\#\{N\in[L,X]:N\equiv a\pmod M,\ N\text{ is in the paid semiprime branch}\}}
     {D_{M,a,L}(X)}\longrightarrow0.
\tag{8}
\]

In particular, this holds in the actual fixed alignment progression
\(N\equiv-1\pmod M\). Equivalently, the successful parameters in
\(N=Mu-1\) have density zero among positive integers \(u\), for fixed \(M\).
No uniform statement is made when the modulus grows with the endpoint bound.

## 6. What this rules out, and what remains possible

The simultaneous paid semiprime branch cannot provide a set of positive natural
density, or positive relative density in a fixed alignment progression, as an
input to a governor-run argument requiring such a density. The many admissible
real ratio intervals in the local classification are lengths in a ratio
variable; they do not override the arithmetic sparsity of the prime pairs.

Zero density is fully compatible with infinitely many endpoints. It neither
disproves a simultaneous semiprime construction nor prevents a sufficiently
sparse family from solving an existential window problem. The unresolved issue
remains exact simultaneous factorizations and payments at one common endpoint.
This note also does not say that the unrestricted set of successful windows has
zero density: it bounds only the specified semiprime branch and its subsets.

## Same-repository source context

The precise actual alignment is the deep R4 reduction
`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R4.lean`, blob
`dc5d6dd8b3463f8d5600dea352d6ee35bd440c63` at snapshot
`3b6b263ff8e2e361638a5e5ba920cb7989d174dc` in
`tharunekam/open-math-agents`.

The local necessary ratio bound and exact residue criterion are developed in
`crt-analysis/continuation-0407/SEMIPRIME_PAYMENT_CLASSIFICATION.md` and
`ALIGNED_SEMIPRIME_EXACT_CRITERION.md`. The separate discussion of density inputs
is `GOVERNOR_RUN_INPUT.md`. The present proof is an ordinary counting consequence
and does not inherit a Lean verdict from any of those files.
