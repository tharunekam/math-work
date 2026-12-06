# Power-of-two residues of the signed Euler error

Let \(x=A/D\in(1/2,1)\) be reduced with \(D\) even, so \(A\) is odd. This includes \(3/4\) and \(5/8\). For squarefree \(m\) put \(R_m=\varphi(m)/m,\ e_m=D\varphi(m)-Am\). Under the linear Bernoulli prefix \(M_H=\prod_{p\le H}p^{B_p}\), let \(I\subset\mathbb R\) be a fixed bounded interval of positive length and \(E_H=\{H(R_{M_H}-x)\in I\}\). The results below hold for either side as well as intervals crossing zero.

## A uniform statement conditional on each parent

Fix \(12/17<a<b<1\) and \(0<\delta<17a/12-1\). For odd or even squarefree \(n\) satisfying
\[
 R_n>x,\qquad Q_n=\frac{R_n}{R_n-x}=\frac{D\varphi(n)}{e_n}\in[H^a,H^b],
 \qquad P^+(n)< Q_n/2,
\]
\(n\) is necessarily odd since \(x>1/2\). Use \(P^+(1)=1\). Let \({\cal P}_n\) consist of the primes \(p\) for which \(H(R_{np}-x)\in I\) and \(p>P^+(n)\). Uniformly in these parents, in powers of two \(2\le q\le H^\delta\), and in every odd residue \(r\bmod q\),
\[
 \sum_{\substack{p\in{\cal P}_n\\ e_{np}\equiv r\;(\bmod q)}}\frac1{p-1}
 = (1+o(1))\,\frac1{\varphi(q)}\sum_{p\in{\cal P}_n}\frac1{p-1}
 = (1+o(1))\,\frac{|I|Q_n}{H R_n\varphi(q)\log Q_n}.                  \tag{1}
\]
Thus an arbitrary changing selection or nonnegative weighting of the parents preserves the relative estimate for each individual residue class, provided the total parent-weighted main term is positive.

Indeed \(R_{np}-x=R_n(1/Q_n-1/p)\) for \(p\nmid n\). The permissible \(p>P^+(n)\) fill an interval near \(Q_n\), of length \((1+o(1))|I|Q_n^2/(HR_n)\), with all endpoints \(Q_n(1+O_I(Q_n/H))\). There is no clipping by \(P^+(n)\) or by the upper cutoff \(H\). The identity \(e_{np}=p e_n-D\varphi(n)\) has \(e_n\) odd; the affine map from \(p\bmod q\) bijects odd classes to odd classes. The interval length divided by \(\varphi(q)\) exceeds \(Q_n^{7/12+\epsilon}\) for a fixed \(\epsilon>0\), because \(\delta<17a/12-1\).

The short-interval prime number theorem for prime-power moduli now applies uniformly in the resulting residue class. For large \(q\) use Thorner and Zaman, Corollary 3.1, equation (3.2), with squarefree kernel \(d(q)=2\); for the finitely many smaller powers use their fixed-modulus short-interval result. The relative error in (3.2) tends to zero also when \(q\) is a fixed power of \(H\), since its radical stays fixed. On this interval \(\log p\sim\log Q_n\) and \(1/(p-1)\sim1/Q_n\) uniformly. If an endpoint corresponds to one prime, its contribution is negligible even class by class. This proves (1). See J. Thorner and A. Zaman, *Refinements to the prime number theorem for arithmetic progressions*, Math. Z. **306** (2024), article 54, [DOI](https://doi.org/10.1007/s00209-023-03414-3), [paper, §3.1](https://arxiv.org/abs/2108.10878).

## Consequence at a finite positive derivative

Let \({\cal B}_H\) be the event that the largest prime of \(M_H\) can be deleted to leave an eligible parent as above. If \(F_X'(x)=d>0\) is finite, then uniformly in \(q,r\) as in (1),
\[
 \Pr(E_H,\,{\cal B}_H,\, e_{M_H}\equiv r\bmod q)
   =(1+o(1))\frac{d|I|(b-a)}{H\varphi(q)}.                             \tag{2}
\]
In particular the right side is a lower bound up to a factor \(1-o(1)\) in the full signed prefix window. Here \({\cal B}_H\) is part of the relative asymptotic: deleting an unspecified \(o(H^{-1})\) family need not preserve individual class asymptotics at growing moduli.

To see the total sector mass, use the [largest-prime tangent](largest-prime-ladder.md) at depth one. On \(E_H\) with largest exponent in \([a,b]\) away from endpoints, deleting \(p\) leaves \(R_n>x\) and \(Q_n/p=1+O_I(p/H)\). A second mark within a constant factor of \(p\) costs \(o(H^{-1})\), by the same dyadic Palm estimate used there, and the exponent-boundary bands of width \(\xi\) cost \(O(\xi/H)+o(1/H)\). Conversely eligible parents insert \(p=Q_n(1+o(1))\) as the largest prime. The ratio-coordinate window follows from the differentiable logarithmic change of variables and endpoint squeezing. Therefore \(\Pr(E_H,{\cal B}_H)\sim d|I|(b-a)/H\). The prefix probability of \(M_H=np\) is \(V(H)/(\varphi(n)(p-1))\), \(V(H)=\prod_{p\le H}(1-1/p)\). Sum (1) with these positive parent weights, using uniqueness of the deleted largest prime.

## Unconditional dispersion at polynomial modulus

Fix \(12/17<v<1\) and \(0<\delta<17v/12-1\). There exist \(B,C,c>0\) depending on \(x,I,v,\delta\) such that for every sufficiently large \(H\), every \(q=2^j\le H^\delta\), \(j\ge1\), and every odd \(r\bmod q\),
\[
 \Pr\{H(R_{M_H}-x)\in I,\ e_{M_H}\equiv r\bmod q,\ M_H\le H^B\}
 \ \ge\ \frac{c}{H\varphi(q)(\log H)^C}.                                \tag{3}
\]
Use the [all-power cutoff interval lower bound with polynomial denominator](all-power-cutoff-window-mass.md) on the parents at accuracy \(Q^{-1}\) with \(Q=H^v\). Choose a fixed cutoff \(Q^\theta,\ 0<\theta<1\), and parent ratio window \(Q(R_n-x)\in[1,2]\). These parents, of denominator at most \(Q^{B_0}\), have total prefix probability \(\gg Q^{-1}(\log Q)^{-C_0}\). They satisfy \(Q_n\asymp_x Q,\ P^+(n)\le Q^\theta<Q_n/2\). Apply (1) with fixed \(a<v<b\) sufficiently close to \(v\), since the strict modulus margin is available. Passing from parent prefix weights \(V(Q^\theta)/\varphi(n)\) to the weight \(V(H)/\varphi(n)\) costs only a bounded factor, by Mertens. The resulting children have \(P^+(np)=p\asymp Q\) and \(np\le H^B\) for some fixed \(B\). Their representations are distinct since \(p\) is the largest prime. Summing the final lower estimate of (1) gives (3).

At \(x=3/4\) there is a separate exact restriction at the odd prime \(3\). For every squarefree \(m\) coprime to \(6\), \(e_m=4\varphi(m)-3m\) is \(0\) or \(1\bmod3\): if any factor is \(1\bmod3\) then \(3\mid\varphi(m)\); otherwise every \(p-1\) is \(1\bmod3\). All sufficiently fine prefix hits satisfy this coprimality. In particular \(e_m=-1\) cannot occur, while \(e_m=1\) is equivalent to \(2\varphi(3m)=3m+1\). This restriction is compatible with (1)–(3); those statements give actual dispersion in the binary digits of the error numerator without deciding the derivative.
