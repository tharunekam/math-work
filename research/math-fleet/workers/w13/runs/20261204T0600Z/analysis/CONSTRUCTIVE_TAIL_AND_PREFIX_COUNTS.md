# Counting long-shift failures and short-prefix survivors

An elementary second-moment estimate proves that almost every integer up
to \(U\) satisfies all shifted divisor budgets beyond a polylogarithmic
cutoff. The complementary count of integers passing the short prefix
falls faster than every fixed negative power of \(\log U\). Together
these estimates identify the correlation a constructive proof would
need to control. This note gives ordinary mathematical arguments and
does not assert formal verification, priority, or a full-root result.

The prior upstream reduction counts each failing long shift by its
predecessor and deduces a full endpoint if the number of short-prefix
survivors exceeds the resulting charge. Its exact statement also
clips to a chosen endpoint interval and includes the sixth-power
cutoff. The arguments below analyze a coarser version of this comparison.
[Prior reduction, Git blob `ff40f467926c1329bfada9647e4556ec513db9fc`](https://github.com/lefttosolve2/open-math-agents/blob/cdaa0f49331ffc5c3d264d5526e79387a888fb13/reductions/Erdos647.erdos_647.R1.H2.R1.lean)

## An unconditional estimate for all endpoints

Let \(U\ge1\) and \(T\ge0\) be integers. Count endpoints
\(1\le n\le U\) with some failing shift \(T<k<n\), namely
\(\tau(n-k)>k+2\). For each fixed positive predecessor \(m=n-k\),
the possible shifts obey \(T+1\le k\le\tau(m)-3\). Consequently
the total number of affected endpoints is at most

\[
\sum_{m\le U}(\tau(m)-T-3)_+
\le \frac{1}{4(T+3)}\sum_{m\le U}\tau(m)^2
\le \frac{U H_U^3}{4(T+3)},
\qquad H_U=\sum_{j=1}^{U}\frac1j.
\]

The middle inequality is \((x-s)_+\le x^2/(4s)\) for \(s>0\), which
follows from \((x-2s)^2\ge0\). To prove the final inequality, let
\(d_4(m)\) count ordered positive quadruples with product \(m\). On
a prime power \(p^a\),

\[
\binom{a+3}{3}-(a+1)^2=\frac{a(a-1)(a+1)}{6}\ge0.
\]

Multiplicativity therefore gives \(\tau(m)^2\le d_4(m)\). Counting
quadruples of product at most \(U\) and summing first over their last
coordinate gives

\[
\sum_{m\le U}d_4(m)
=\sum_{abc\le U}\left\lfloor\frac{U}{abc}\right\rfloor
\le U\left(\sum_{j\le U}\frac1j\right)^3.
\]

For \(T=\lfloor(\log U)^{3+\delta}\rfloor\) with any fixed
\(\delta>0\), the proportion of endpoints with a long-shift failure
tends to zero. This conclusion follows without any assumption about
primes in tuples or any restriction to a particular wheel.

## Short-prefix survivors have very small density

Fix a positive integer \(J\). Let \(S_J(U)\) count \(J<n\le U\)
for which \(\tau(n-k)\le k+2\) at every \(1\le k\le J\). Then

\[
 S_J(U)\ll_J U\left(\frac{\log\log U}{\log U}\right)^{J/2}
 \qquad(U\to\infty).
\]

Here is a direct sieve argument with all truncations finite. Write
\(\omega(m)\) for the number of distinct prime factors. Passing a shift
implies \(2^{\omega(n-k)}\le\tau(n-k)\le k+2\). Thus
\(\sum_{k\le J}\omega(n-k)\le L_J\), with
\(L_J=\sum_{k\le J}\lfloor\log_2(k+2)\rfloor\) independent of \(U\).

For \(J<p\le z\), mark the endpoint \(n\) when its residue modulo
\(p\) belongs to \(\{1,\ldots,J\}\), and let \(R(n)\) count the
marked primes. Distinct shifts have distinct residues at such a prime.
Every counted positive predecessor contributes its prime divisors to
the preceding \(\omega\)-sum, so a survivor has \(R(n)\le L_J\).
Its indicator is at most \(2^{L_J}2^{-R(n)}\).

Let \(h\) be even. Retaining terms through order \(h\) in
\((1-1/2)^{R(n)}\) gives an upper bound by the finite Bonferroni
inequality. For a chosen set of \(j\le h\) primes with product \(D\),
the Chinese remainder theorem gives exactly \(J^j\) marked residue
classes modulo \(D\). Their proportion among \(1,\ldots,U\) is
\(J^j/D+O(J^j/U)\). Summing the absolute errors and extending the
main term to the full product yields

\[
\frac1U\sum_{n\le U} 2^{-R(n)}
\le \prod_{J<p\le z}\left(1-\frac{J}{2p}\right)
 +\frac{(h+1)(Jz)^h}{U}
 +\sum_{j>h}\frac{\Lambda^j}{j!},
\qquad
\Lambda=\frac{J}{2}\sum_{J<p\le z}\frac1p.
\]

The elementary bounds \(\log\log z-O(1)\le\sum_{p\le z}1/p
\le e\log(1+\log z)\) suffice. For the lower bound, the finite
Euler product \(\prod_{p\le z}(1-1/p)^{-1}\) contains all positive
integers through \(z\) in its reciprocal sum. Taking its logarithm
adds only a bounded contribution from higher prime powers. For the
upper bound, put \(s=1+1/\log z\), use \(1/p\le e p^{-s}\), and bound
\(\sum_p p^{-s}\le\log\zeta(s)\le\log(1+1/(s-1))\) by the Euler
product and integral test.

Take \(h\) to be the least even integer above \(C_J\log\log U\), and
let \(z=U^{1/(4h)}\). A sufficiently large fixed \(C_J\) ensures
\(h\ge2e\Lambda\) and \(2^{-h}\ll_J(\log U)^{-J}\). The factorial
bound \(j!\ge(j/e)^j\) then bounds the series tail by \(2^{-h}\).
The CRT error is at most \((h+1)J^h U^{-3/4}\). Finally the product
is at most \(\exp(-\Lambda)\ll_J(\log z)^{-J/2}\), which is
\(\ll_J(\log\log U/\log U)^{J/2}\). Multiplication by the fixed
factor \(2^{L_J}\) proves the displayed estimate. No uniformity in
\(J\) is asserted or needed.

## What a constructive argument would have to improve

If \(T=T(U)\to\infty\), passing all shifts up to \(T\) implies
passing every fixed \(J\) eventually, for \(n>J\). The at most \(J\)
smaller endpoints do not affect the estimate. Choosing \(J>2B\)
therefore proves that for each fixed \(B>0\) the number of short-prefix
survivors is \(o_B(U/(\log U)^B)\). This conclusion includes the
subset of survivors in any wheel or any of the nine compatible nonzero
modulo-17 branches.

For \(T=\lfloor(\log U)^A\rfloor\) with fixed \(A>0\), the explicit
whole-population tail bound \(U H_U^3/(4(T+3))\) has order
\(U(\log U)^{3-A}\). The number of true short-prefix survivors is
asymptotically smaller than that expression for every such \(A\).
Consequently the sufficient numerical inequality that asks the number
of survivors to exceed *this particular expression* fails at large
\(U\). The actual union of late failures, especially among the rare
surviving endpoints, can be considerably smaller. The exact clipped
charge sum in the upstream reduction can also be smaller.

A constructive use of these counts would need an estimate for long
failures conditioned on short-prefix survival, together with a lower
bound or explicit construction for the same family. The finite CRT
admissibility result gives endpoints avoiding every prescribed finite
list of prime divisors. It gives no count of endpoints whose nine
cofactors are actual primes or whose complete short prefix passes.
No unconditional full endpoint follows from these estimates.
