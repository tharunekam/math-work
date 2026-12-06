# Primorial accuracy and moving rough Euler products

Let independent bits have \(\Pr(B_p=1)=1/p\), put \(X=\prod_p(1-1/p)^{B_p}\), and write \(R_m=\varphi(m)/m\) for squarefree \(m\). The two constructions below apply in particular to \(x=3/4\) and \(5/8\). The first gives an exact conditional observable at an unbounded sequence of accuracies. The second exhibits actual far-above-target low prefixes whose entire logarithmic displacement is carried by moving primes. Neither requires a derivative hypothesis.

## An integer observable of the complementary tail

Fix a reduced \(x=a/b\in(0,1)\). For real \(P\ge2\) write
\[
 N=\prod_{p\le P}p,\quad H_0=bN,\quad M=\prod_{p\le P,\ B_p=1}p,\quad
 T=\prod_{p>P}(1-1/p)^{B_p},\quad V(P)=\prod_{p\le P}(1-1/p).
\]
For \(m\mid N\) define \(K_m=b(N/m)\varphi(m)-aN\in\mathbb Z\). Put \(Z=aN(T^{-1}-1)\). The following identities are exact:
\[
 H_0(X-x)=T(K_M-Z),\qquad \Pr(M=m)=V(P)/\varphi(m).
\]
Distinct \(m\mid N\) have distinct \(K_m\). Indeed, after cancelling common primes in two Euler products, the largest remaining prime divides the reduced denominator on exactly one side. A second exact decoder proceeds down the primes in decreasing order, starting from the rational \((K+aN)/(bN)\). At each prime \(p\), the residual \(p\)-adic valuation must be \(0\) or \(-1\); in the latter case record \(p\) and multiply by \(p/(p-1)\). Require the final rational to equal 1. This accepts exactly the integers \(K=K_m\), with their labels \(m\); reject nonpositive initial rationals.

For any bounded interval \(I\) and accuracy \(H>0\), conditioning on the entire tail therefore gives
\[
 \Pr(H(X-x)\in I)=V(P)\,
 \mathbb E\!\sum_{\substack{k\in\mathbb Z\cap[Z+(H_0/H)I/T]\\
                          k=K_m\text{ for a divisor }m\mid N}}
                 {1\over\varphi(m)}.
\]
Brackets around the translated set group the expression, with the original endpoint conventions of \(I\). If \(x\) ranges over a compact interval \(J=[x_-,x_+]\subset(0,1)\), any hit has \(T\ge X\ge x_-/2\) for sufficiently large \(H\), uniformly for bounded \(I\). At \(H=H_0\) and \(I=(-c,c)\) with \(2c<x_-/2\), the sole candidate on a hit is the nearest integer to \(Z\). Fine positive and negative occupancies can consequently be tested against the actual independent high-prime tail and the integer decoder. At \(H=H_0\), \(P/\log H\to1\) for fixed \(b\), or uniformly with \(\log b=o(P)\). The formula for general \(H\) explicitly retains \(H_0/H\); a single integer need not suffice at \(P\sim\kappa\log H\) for \(\kappa>1\).

A large portion of the label can be recovered without running the complete decoder. Say that \(\ell\le P\) is eligible here if it is prime, \(\ell\nmid b\), and no prime \(q\le P\) satisfies \(q\equiv1\bmod\ell\). Then
\[
                 \ell\mid K_m\quad\Longleftrightarrow\quad \ell\nmid m.
\]
If \(\ell\nmid m\), both terms defining \(K_m\) are divisible by \(\ell\). If \(\ell\mid m\), none of \(b,N/m,\varphi(m)\) is divisible by \(\ell\). The sum of \(\log\ell\) over eligible primes is \(P-o(P)\) for fixed \(b\); in general the loss caused specifically by \(b\) is at most \(\log b\).

To prove the latter asymptotic, fix \(0<\epsilon<1\). Primes below \(\epsilon P\) have total logarithmic weight \((\epsilon+o(1))P\). An ineligible prime \(\ell\ge\epsilon P\) not dividing \(b\) gives primes \(\ell,j\ell+1\), for some fixed integer among \(1\le j\le1/\epsilon\). For odd \(j\), at most the exceptional prime \(\ell=2\) occurs. For even \(j\) the forms \(n,jn+1\) are admissible: there is one forbidden residue at primes dividing \(j\) and two at each other prime. The upper-bound sieve for two fixed linear forms gives \(O_j(P/\log^2 P)\) such \(\ell\), of total logarithmic weight \(O_\epsilon(P/\log P)\) after summing over \(j\). First let \(P\to\infty\), then \(\epsilon\downarrow0\), and use the prime number theorem for \(\sum_{\ell\le P}\log\ell\). The required sieve statement is Kevin Ford, *Sieve Methods*, Theorem 2.5, [lecture notes](https://ford126.web.illinois.edu/sieve2023.pdf).

## Actual rough prefixes at microscopic accuracy

Fix \(J\) as above, \(P\to\infty\), and \(Y=\log\log P\). For every \(x\in J\) there exists squarefree \(m\mid N\), with every prime factor above \(Y\), such that
\[
 {1\over P}< R_m-x\le{3\over P},\qquad
 m\le P^{59/19+o_J(1)},\qquad
 \Pr(M=m)\ge P^{-59/19-o_J(1)}.
\]
Here \(o_J(1)\to0\) uniformly in \(x\). The denominator estimate uses a short-prime-gap theorem. An elementary alternative \(m\le\exp(O_J((\log P)^2))\) also suffices for the subpower probability below.

Start at \(r=1\). With target \(t=x+1/P<1\), process primes \(p>Y\) in order and multiply \(r\) by \(1-1/p\) exactly when the result is strictly above \(t\). The first rejection \(p_0\) occurs by \(Y^{2/x_-}\) for large \(P\): the product of all factors in that interval tends to \(x_-/2\) by Mertens. The initial selected primes cost \(O_J(Y^{2/x_-})=o_J(\log P)\) in log denominator. After a rejection at \(q\) the gap \(r-t\) is at most \(1/q\). There must be another rejection by \(2q\), since accepting the whole dyad would reduce \(r\) by \(\gg_J1/\log q\) by the PNT, while the product must stay above \(t\). Consequently for every cutoff \(P\ge2p_0\) there was a rejection in \([P/2,P]\). The final gap above \(t\) is at most \(2/P\). The same argument at intermediate cutoffs shows that each dyad beyond \(2p_0\) contains \(O_J(1)\) accepted primes: at its start the gap is \(O(1/q)\), and each accepted prime up to \(2q\) lowers the ratio by at least \(x_-/(2q)\). The interval from \(p_0\) to \(2p_0\) obeys the same count using the first rejection. Summation gives the elementary bound.

For the polynomial bound, write \(Q=r/(r-t)\) for the current threshold. Initially after the first rejection \(Q\ge p_0\); the next acceptance is precisely the first prime strictly above \(Q\). At an acceptance \(p\) the new threshold is
\[
 Q'={Q(p-1)\over p-Q}.
\]
Baker, Harman and Pintz give \(p-Q\ll Q^{21/40}\) for this strictly larger prime (apply the short-interval theorem starting at \(Q+1\)). Hence \(Q'\gg Q^{59/40}\) and \(Q'\gg p^{59/40}\) with an absolute constant. For \(Y\) large this also gives \(Q'>p\), so the same description holds at every subsequent acceptance. Successive accepted primes beyond the initial block thus satisfy \(\log p_{i+1}\ge(59/40-o_Y(1))\log p_i\). The sum of their logarithms through cutoff \(P\) is at most \((59/19+o_Y(1))\log P\) by a geometric series. Adding the initial block proves the claimed denominator bound. The source is R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, [DOI](https://doi.org/10.1112/plms/83.3.532).

Finally \(V(P)\asymp1/\log P\) by Mertens and \(\varphi(m)\le m\), proving the cylinder probability. For \(P=\kappa\log H\) with \(\kappa\) ranging over any compact subinterval of \((0,\infty)\), the bound is \(H^{-o_J(1)}\) uniformly in \(\kappa,x\), and \(R_m-x\asymp1/P\gg H^{-\eta}\) for each fixed \(\eta>0\). The empty bits through \(Y\) coexist with \(-\log R_m=-\log x+O_J(1/P)\), all supplied by primes larger than \(Y\).

There is also a consistent infinite version: fix \(Y\), run the same greedy rule toward \(t=x\) indefinitely, and after its first rejection the same dyadic gap estimate tends to zero at every successive cutoff. This gives a single Euler expansion of \(x\) using only primes above \(Y\). For a nonattained rational \(a/b\) its finite prefixes have \(R_m-x\ge1/(bm)\). The \(1/P\)-corridor statement uses the slightly shifted target and holds uniformly even for attained or irrational centres.

The displayed cylinder probability concerns the low pattern alone. Under that pattern a fine hit demands \(T\in(x+I/H)/R_m\), an interval of width \(O_J(1/H)\) at distance comparable to \(1/P\) from 1. Neither small normalized denominator cost nor exact decoding of the low bits gives the mass of this independent-tail interval. Its weighted mass across all feasible patterns in the integer formula is the unresolved fine-completion estimate.
