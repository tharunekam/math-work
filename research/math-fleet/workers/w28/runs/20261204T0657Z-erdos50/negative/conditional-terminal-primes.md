# Conditional law of marked primes in a terminal range

Let \(F'(x)=d>0\) at \(0<x<1\), \(h=1/Z\), and \(A_h=\{|X-x|\le h\}\) in the independent-prime representation. Fix \(30/43<\alpha<\beta<1\) and write
\[
N_h=\sum_{Z^\alpha<p\le Z^\beta}B_p,\qquad L=\log(\beta/\alpha).
\]
Then the conditional law of \(N_h\) given \(A_h\) tends to a Poisson law of mean \(L\). This is a paper-level necessary condition for a positive derivative. It uses a genuine asymptotic for primes in short intervals, so it does not address the prime spacings at the critical cutoff \(Z^{1/2}\).

Put \(P=Z^\alpha\), \(S=Z^\beta\). For fixed \(k\ge1\) form \(\mathbb E[\binom{N_h}{k}{\bf1}_{A_h}]\). Delete the \(k\) marked primes \(P<p_1<\cdots<p_k\le S\). As in [the local tail estimate](local-tail-depletion.md), the new weights are \(1/(p_i-1)\) and the indicator is
\[
{\bf1}_{\{|X\prod_{i=1}^k(1-1/p_i)-x|\le h\}}\prod_{i=1}^k(1-B_{p_i}).
\]
Removing the last product incurs \(o(h)\) *after summation*. Indeed its complement is bounded by \(\sum_i B_{p_i}\). Delete that particular prime one additional time by conditioning on its bit; this costs another \(1/(p_i-1)\le 2/P\) and squares the factor \((1-1/p_i)\) in the new indicator. The unsigned marked-tuple upper bound from the local tail estimate remains \(O_{x,k,\alpha,\beta}(h)\) when any one factor is squared. The derivative of the smallest-prime map on a dyadic block is still bounded below by a constant times \(Q^{-2}\) whenever the event is nonempty, and \(|X-x|\le h+(k+1)/Q\). The total correction is therefore \(O_k(h/P)\).

Fix the \(k-1\) larger marks and let \(T=p_2\) if \(k\ge2\), \(T=S\) if \(k=1\). Set \(b=\prod_{i=2}^k(1-1/p_i)\), with the empty product equal to one. We show uniformly for these marks that
\[
\int\sum_{P<p<T}\frac{{\bf1}_{\{|bv(1-1/p)-x|\le h\}}}{p-1}\,d\mu(v)
 =2dh\sum_{P<p<T}\frac{1}{p-1}+o(h).\tag{1}
\]
Endpoint changes for \(k=1\) are harmless. In particular one may use \(p\le S\) in (1) with the identical proof. The uniform bound matters because the other marks move the point around which the smallest-prime kernel is supported.

Let \(w=bv-x\), \(p_*=(x+w)/w\) when \(w>0\). Any eligible prime gives \(w=(x+w)/p+O(h)\), hence \(w\asymp_x1/p\), since \(hS\to0\). The eligible real primes form the interval
\[
\left[\frac{x+w}{w+h},\frac{x+w}{w-h}\right]
\]
before clipping to \([P,T]\). Its length is \((1+o(1))2h p_*^2/(x+w)\), and all its points are \(p_*(1+o(1))\). For \(2P<p_*<T/2\) no clipping occurs. Choose \(\delta>0\) with \(2-1/\alpha>17/30+2\delta\). The interval length exceeds \(p_*^{17/30+\delta}\) for all large \(Z\), uniformly in this range. The Guth–Maynard short-interval PNT consequently evaluates the weighted kernel there as
\[
(1+o(1))\frac{2h}{w\log p_*}.
\]
The total contribution at the two edges \(p_*\asymp P\) or \(p_*\asymp T\), with comparability in fixed factors such as 4, is \(O_k(h/\log P)=o(h)\). At the edge scale \(Q=P\) or \(T\), Brun–Titchmarsh gives a kernel upper bound \(O_x(hQ/\log Z)\), since \(hQ^2\) is at least a fixed positive power of \(Z\). The allowed \(v\) lie within \(O_k(1/Q)\) of \(x\): indeed \(1-b\le(k-1)/T\). Integrate using the finite upper density at \(x\). If \(T<4P\), the entire integral is an edge and the claimed main term is itself \(o(h)\).

It remains to integrate \(2h/(w\log p_*)\). The pushforward of \(\mu\) under \(v\mapsto w=bv-x\) has cumulative increments given by \(F((x+w)/b)\). On the middle range \(w\asymp_x[1/T,1/P]\) in the sense that \(c_x/T\le w\le C_x/P\), differentiability **at \(x\)** gives
\[
F((x+w)/b)=F(x)+d((x+w)/b-x)+E(w),\qquad |E(w)|\le o(1)\,O_k(w)
\]
uniformly. Here \((1-b)x=O_k(1/T)=O_k(w)\), and all arguments approach \(x\). Integration by parts replaces \(dF((x+w)/b)\) by \((d/b)\,dw\) in the integral against \(1/(w\log((x+w)/w))\), at an absolute cost \(o(1)\). Specifically, the derivative of the weight has absolute value \(O_x(1/(w^2\log(1/w)))\); the endpoint terms are \(o(1)/\log P\), and \(\int_{c_x/T}^{C_x/P} dw/(w\log(1/w))=O_{\alpha,\beta}(1)\). This calculation also bounds the integral of the positive kernel, justifying the uniform relative PNT error introduced above.

Since \(b=1+o(1)\), replacing \(\log((x+w)/w)\) by \(\log(1/w)\) affects the normalized integral by \(o(1)\). The resulting integral over the middle range is \(\log(\log T/\log P)+o(1)\), with the constant factors from its edges contributing \(O(1/\log P)\). Mertens' estimate identifies this with \(\sum_{P<p<T}(p-1)^{-1}+o(1)\), uniformly for \(P\le T\le S\). This proves (1).

The remaining \(k-1\) odds sum to \(O_{\alpha,\beta,k}(1)\), so their total contribution from the uniform error in (1) is still \(o(h)\). We obtain
\[
\mathbb E\!\left[\binom{N_h}{k}{\bf1}_{A_h}\right]
=2dh\!\sum_{P<p_1<\cdots<p_k\le S}\prod_{i=1}^k\frac{1}{p_i-1}+o(h)
=2dh\,L^k/k!+o(h).
\]
The second equality uses \(\max_{p>P}1/(p-1)\to0\), which makes repeated prime indices contribute \(o(1)\). Divide by \(\Pr(A_h)\sim2dh\). The factorial moments are the Poisson moments, which determine the distribution; one may also use the uniform exponential-moment bound already proved in the local tail note.

The same conclusion holds for \(\beta=1\) by first taking \(\beta'<1\) and then \(\beta'\uparrow1\). For \(Z^{\beta'}<p\le Z\) the dyadic one-mark bound is \(O(h/\log(hQ^2))\) per block, so the conditional probability of at least one extra mark is \(O_{x,d}((1-\beta')/(2\beta'-1))+o(1)\). The two Poisson means converge as \(\beta'\uparrow1\).

The half-window argument which ordinarily gives the global Poisson prime-count law cannot be applied directly at one fixed exceptional point. Here deletion and smallest-prime smoothing establish exactly which terminal counts survive conditioning. Their ordinary Poisson law is compatible with a locally flat tangent, so those counts alone cannot settle the full question. No conditional prime law at smaller cutoffs follows by rescaling, since the conditioning window would change.

**Price of a terminal gap.** Fix \(30/43<\alpha<1\), take \(\beta=1\), and write \(M_y=\prod_{p\le y}p^{B_p}\). Under the conditional law given \(A_h\), the event \(M_{Z^\alpha}=M_Z\) has limiting probability \(\alpha\). Meanwhile \(|R_Z-x|\le(1+o_{\Pr}(1))/Z\), by the local tail estimate at \(P=Z\). If \(x=a/b\) is nonattained rational, the integer gap at \(M_Z\) then implies that for every fixed \(\varepsilon>0\),
\[
\liminf_{Z\to\infty}
\Pr\!\left(M_{Z^\alpha}\ge\frac{Z}{b(1+\varepsilon)}
\ \middle|\ |X-x|\le 1/Z\right)\ge\alpha .
\]
For any nonattained \(x\) with positive finite derivative the moving-cylinder necessary condition instead implies, for each fixed \(K>0\),
\[
\liminf_{Z\to\infty}
\Pr\!\left(M_{Z^\alpha}\log(2M_{Z^\alpha})\ge KZ
\ \middle|\ |X-x|\le1/Z\right)\ge\alpha .
\]
The latter follows because \(M_Z\to\infty\) in the conditional laws (bounded patterns stay away from \(x\)) and \(|R_Z-x|M_Z\log(2M_Z)\to\infty\) there. Both conclusions still allow a centre whose local samples select large products below every such cutoff. The original unconditional smooth-product distribution cannot rule this out; an additional upper bound for these *conditional* probabilities below \(\alpha\) would suffice to contradict the corresponding hypothesis.

[Guth and Maynard, *Annals of Mathematics* 203 (2026), short-interval PNT](https://annals.math.princeton.edu/2026/203-2/p06) · [Montgomery and Vaughan, uniform upper sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
