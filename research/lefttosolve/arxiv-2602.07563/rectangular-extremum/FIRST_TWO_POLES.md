# Two exact poles and an intervening zero on every \((k+1)\)-by-\(k\) board

For \(k\ge3\), let \(u=kz/(mn)=z/(k+1)\), and let \(P_k(u)\) be the normalized numerator of the matching recurrence for \(m=k+1,n=k\), with \(P_k(0)=1\). The **first positive real numerator zero** \(r_k\) satisfies
\[
1+\frac{1}{(k+1)(k-1)}<r_k<
1+\frac{2}{(k+1)(k-2)}. \tag{1}
\]
In particular \(r_k-1=\Theta(k^{-2})\). The bounds apply at every rank, without a numerical extrapolation. They neither claim uniqueness in this interval nor give a zero-free disk in the complex plane at an arbitrary rank. [The separate corner certificates](RECTANGULAR_CORNER.md) prove complex-disk optimality at their specified finite ranks.

There is more structure than a sign change. Remove the independent shape-\(k\) Gamma factor and call the resulting rational transform \(R(u)=(1-u)^k F((k+1)u)\), where \(F\) is the matching recurrence transform in the physical variable. Set
\[
u_1=1+\frac{1}{(k+1)(k-1)},\qquad
u_2=1+\frac{2}{(k+1)(k-2)}.
\]
The two positive leading Laurent coefficients, in normalized local factors, are exactly
\[
\begin{aligned}
\lim_{u\to u_1}(1-u/u_1)R(u)
 &= (k-1)!\left(\frac{k-1}{k+1}\right)^{k-1},\\
\lim_{u\to u_2}(1-u/u_2)^2R(u)
 &= \frac{k!}{k+1}
 \left(\frac{k-2}{k(k+1)}\right)^{k-2}(k-1)^{k-3}. \tag{2}
\end{aligned}
\]

## The three critical states

Use the [saturated residual-chain representation](../saturated-residual-chain.md). Put \(m=k+1\). Let \(R_{s,t}\) be the remaining transform with \(s\) surviving original particles and \(t\) pending particles. Start at \((k,0)\); reachable states have \(0\le t\le k-s\). Write
\[
D_{s,t}=s+t-u\,mt/(m-s).
\]
For \(s\ge1\) the first-event recursion is
\[
D_{s,t}R_{s,t}=tR_{s,t-1}+s\,\mathbb E R_{s-1,B+J},\qquad R_{0,0}=1,
\]
where \(B\sim\mathrm{Binomial}(t,(s-1)/s)\) and \(J\sim\mathrm{Bernoulli}((s-1)/m)\) are independent. The term with \(t=0\) contributes no pending-particle transition. The initial transform is \(R_{k,0}\).

For \(t>0\), set \(b=k-s-t\). The state's normalized pole is
\[
\lambda_{s,b}=1+\frac{s(1+b)}{m(k-s-b)}.
\]
The unique smallest one is \((s,b)=(1,0)\), at \(u_1\). The second smallest is attained twice, at \((1,1)\) and \((2,0)\), at \(u_2\). Indeed for \(s+b\ge3\) we have \(s(1+b)\ge s+b\ge3\) and the denominator is at most \(m(k-3)\); all remaining possible pairs are enumerated above. For \(k=3\) there are no such further states. All other denominators are nonzero at these two points.

## Residues of the last two rows

For the \(s=1\) row the recursion is simply \(D_{1,t}R_{1,t}=tR_{1,t-1}+1\). At the pole of state \((1,q)\) one has \(D_{1,t}=1-t/q\). Unrolling the row gives
\[
K_q:=1+qR_{1,q-1}=\sum_{r=0}^q
 \frac{q(q-1)\cdots(q-r+1)}{r!/q^r}
 =(1+q)^q. \tag{3}
\]
This is the positive numerator multiplying \(1/D_{1,q}\).

At \(u_2\) write \(q=k-2\). The two zero denominators are \(D_{1,q}\) and \(D_{2,q}\); both have local factor \(1-u/u_2\). There is also an earlier pole. Specifically \(D_{1,q+1}(u_2)=-1/q\), so the singular part of \(R_{1,q+1}\), measured in units of the singular part of \(R_{1,q}\), is \(-q(q+1)\). Ignoring this negative contribution would give the wrong double residue.

At \(s=2,t=q-1\), a transition can reach the singular state \((1,q)\) only by retaining all \(q-1\) pending particles and creating one new particle. Here \(D_{2,q-1}(u_2)=2/q\); the coefficient of the singular part of \(R_{1,q}\) in \(R_{2,q-1}\) is \(q\,2^{1-q}/m\). At \((2,q)\) the corresponding coefficient in **the numerator** \(D_{2,q}R_{2,q}\) is therefore
\[
q\frac{q2^{1-q}}{m}
 +2\left(\frac{2^{-q}(m-1+q)}m
      -q(q+1)\frac{2^{-q}}m\right)
 =\frac{2^{1-q}(m-1)}m>0. \tag{4}
\]
The two terms in parentheses are the contributions of \(B+J=q\) and \(B+J=q+1\), respectively. The calculation includes \(q=1\): no transition with a negative pending count is required.

## Transport to the initial board

To reach a state \((j,k-j)\) with maximum pending count, every preceding original departure must retain all pending particles and add a new one, with no intervening pending-particle death. Once a deficit from the maximum occurs it cannot be made up. At the pole \(u_j\) for \(j=1,2\), all earlier pivotal denominators along this unique route are positive. Their full transfer factor is
\[
W_j=\prod_{s=j+1}^k
 \frac{s(s-1)}{mD_{s,k-s}(u_j)}
 \left(\frac{s-1}{s}\right)^{k-s}
 =\frac{k!\,j^{\,k-j-1}}{(j-1)!}
 \left(\frac{k-j}{k(k+1)}\right)^{k-j}. \tag{5}
\]
For the equality, \(D_{s,k-s}(u_j)=k(s-j)/[(k-j)(k+1-s)]\), and the power product telescopes to \(j^{k-j-1}j!/(k-1)!\). Paths missing the first critical state for \(u_1\) cannot give its simple pole; paths missing \((2,q)\) cannot give the double pole at \(u_2\), since they encounter at most one of its two states. The first-event recursion is acyclic, so these exhaust all leading contributions.

Now \(D_{1,k-1}=k(1-u/u_1)\). The simple leading coefficient at \(u_1\) is \(W_1 K_{k-1}/k\). At \(u_2\) the local denominator factors are \((q+1)(1-u/u_2)\) and \((q+2)(1-u/u_2)\). The double leading coefficient there is
\[
W_2\,\frac{2^{1-q}(m-1)}{m(q+1)(q+2)}K_q.
\]
Equations (3) and (5) reduce these two expressions to (2).

Before \(u_1\) the residual recursion has positive real denominators and positive output for every real \(u<u_1\). At \(u=1\) it is finite and positive, so restoring the \(k\) Gamma factors does not produce a numerator zero. The simple pole at \(u_1\) has positive coefficient and hence \(R(u)\to-\infty\) from its right. The double pole at \(u_2\) has positive coefficient and hence \(R(u)\to+\infty\) from its left. There is no intervening pole, giving a real zero by continuity. Both endpoints are genuine poles of their full available multiplicity, so they are not zeros of the cleared numerator. This proves (1).

[check_first_two_poles.py](check_first_two_poles.py) independently reconstructs the original primitive recurrence numerator, divides out only the nonvanishing normalized factors at each pole, and compares the exact rationals to (2). The [finite checks](FIRST_TWO_POLES_CHECK.json) are verification examples; the all-rank argument is (3)–(5).
