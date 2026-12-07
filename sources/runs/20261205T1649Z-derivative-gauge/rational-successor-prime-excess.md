# A necessary excess of close successor primes at a rational derivative centre

Let \(x=a/b\in(0,1)\) be reduced and nonattained. Write \(R_n=\varphi(n)/n\) and \(p_n=P^+(n)\) for squarefree \(n\), with \(p_1=1\). Work on the positive side \(R_n>x\). Put
\[
 e_n=b\varphi(n)-an,\quad T_n=bn/e_n,\quad z_n=\log T_n,\quad
 r_n=\log n/z_n,\quad W_n=(e_n z_n^2)^{-1},\quad \Psi_n=(1+r_n)W_n.
\]
Take a fixed sufficiently large lower cutoff \(T_0\). Let \(S_U(X)\) be the sum of \(U_n\) for \(T_0<T_n\le X,\ p_n\le T_n\), where \(U=W\) or \(\Psi\). Each such sum is finite.

For a positive parent \(n\), write \(T=T_n\) and \(Q_n=b\varphi(n)/e_n=1+xT\). For a prime \(p>p_n\) let \(m=np\). Exactly
\[
 e_m=e_n(p-Q_n),\qquad T_m={pT\over p-Q_n}
\]
when \(p>Q_n\). Such a positive child obeys \(p\le T_m\) exactly when \(0<p-Q_n\le T\). Define the measurable finite sum
\[
 K_n=\sum_{\substack{p>p_n\\Q_n<p\le Q_n+T}}
 {1+r_{np}\over1+r_n}\,{(z_n/z_{np})^2\over p-Q_n}.
\]
This is the total outgoing child potential divided by \(\Psi_n\).

**Theorem.** If \(F'(x)\) is finite and positive, then
\[
 \limsup_{\substack{T_n\to\infty\\p_n\le Q_n+T_n}}K_n\ge1.
\]
More precisely the sum of \(\Psi_n(K_n-2/3)_+\) over \(T_0<T_n\le X,\ p_n\le Q_n+T_n\) is at least \((1/3-o(1))S_\Psi(X)\). Replacing the primes in any individual transition by their continuous density \(dp/\log p\), with the necessary rational lower cutoff \(p-Q_n\ge1/e_n\), gives at most \(2/3+o_x(1)\) uniformly in the parent. Thus the discrete excess cannot be dismissed by putting all relevant mass at super-polynomial denominators.

A second necessary bound uses \(W\). Among counted children \(m=np\) contributing to \(S_W(X)\), the fraction of \(W\)-weight with \(0<p-Q_n<T_n^{1/4}\) has lower limit at least
\[
 {4\over7}-{1\over2}\log(119/43)>0.062 .
\]
For \(\Psi\), the fraction with \(0<p-Q_n<T_n^{1/3}\) has lower limit greater than \(0.090\). These are limiting weighted statements; they impose no numerical inequality on an isolated small terminal range.

### Boundary parents and high denominators

The necessary signed harmonic law at the linear cutoff gives
\(\sum_{T_0<T_n\le X,\ p_n\le T_n}1/e_n\sim C\log^2X\) on this side, with \(C=xe^\gamma F'(x)/(2b)>0\). Partial summation yields \(S_W(X)\sim2C\log\log X\). Hence \(S_\Psi(X)\ge S_W(X)\to\infty\).

We will use \(\sum_{T_0<T_n\le X,\ T_n<p_n\le CT_n}\Psi_n=O_{C,x}(\log\log\log X+1)\) for fixed \(C>1\). First, for any fixed \(C'\), in a dyad \(H<T_m\le2H,\ p_m\le C'H\),
\[
 \sum \Psi_m\ll_{C',x}1/\log\log H.
\]
Indeed the cutoff law on squarefree \(m\) with primes \(\le P=C'H\) assigns probability \(V(P)/\varphi(m)\), with \(V(P)\asymp1/\log H\). The dyadic event has probability \(O_x(1/H)\): independently suppress the primes from \(P\) up to \(\max(P,H^2)\) at probability bounded away from zero, and the post-\(H^2\) log-tail is at most \(1/H\) with probability \(1-o(1)\). The resulting full ratio lies in an \(O(1/H)\)-window about \(x\), where finite derivative bounds the mass. Let \(Z=\log m/\log P\), \(s=\tfrac12\log\log H\). Independence, convexity \(p^{s/\log P}-1\le(e^s-1)\log p/\log P\), and \(\sum_{p\le P}\log p/p\ll\log P\) give \(\mathbb E e^{sZ}\le\exp(O(e^s))\). Split at \(3\log H/\log\log H\) and integrate the exponential tail. The expectation of \((1+Z)\) restricted to the event is \(O_x(\log H/(H\log\log H))\). Multiplying back by \(V(P)^{-1}\) and \(T_m/(b z_m^2)\), with \(1/m=R_m/\varphi(m)\), proves the dyadic estimate.

Now undo the last prime \(q=p_n\) in a boundary parent \(n=mq\). Since \(1<q/T_n\le C\), one has \(q/T_m=q/T_n+R_m\), \(q-Q_m=qT_m/T_n\asymp_C T_m\), \(T_n\asymp_C T_m\), and \(p_m\le q\ll_C T_m\). Therefore the sum of \(\Psi_{mq}\) over all these \(q\) at fixed \(m\) is \(O_{C,x}(\Psi_m/\log T_m)\) by the ordinary dyadic prime count. The previous estimate summed over \(H=2^j\) gives the claimed \(O(\log\log\log X+1)\). Bounded \(T_m\) contributes finitely since \(p_m\ll_C T_m\).

Every positive counted child has a unique predecessor with \(T_n<T_m\) and \(p_n<p\le Q_n+T_n\le2T_n\) eventually. Positive predecessors at bounded \(T_n\) yield finitely many possible children. Thus
\[
 S_\Psi(X)\le O(1)+\sum_{\substack{T_0<T_n\le X\\p_n\le Q_n+T_n}}\Psi_n K_n.
\]
The sum of the parent \(\Psi_n\) on the right is \(S_\Psi(X)+o(S_\Psi(X))\) by the boundary estimate. This proves both claims about discrete excess. The same reasoning permits retaining \(T_{np}\le X\) inside \(K_n\).

### Continuous transition and positive prime offsets

Write \(d=p-Q_n,\ z=\log T,\ z'=\log(pT/d)\), \(u=z/z'\). Integer \(e_{np}\ge1\) requires \(d\ge1/e_n\). Omitting the ordering constraint \(p>p_n\) only raises the continuous integral. In \(1/e_n\le d\le T\) one has \(\log p=z+O_x(1)\) and \(r_{np}=(r_n+1+O_x(1/z))u\). The portion \(T/\log T<d\le T\) is \(O_x(\log\log T/\log T)\), uniformly in \(r_n\). On the rest \(d/p=O_x(1/\log T)\), and \(u^2\,d(\log d)/\log p=(1+O_x(1/\log T))du\). The endpoints of \(u\) are \(1/(1+r_n)+O_x(1/z)\) and \(1+O_x(\log z/z)\). Hence the unrestricted continuous transition is
\[
 {1\over1+r_n}\int_{1/(1+r_n)}^1[1+(1+r_n)u]\,du+o_x(1)
 ={r_n(r_n+4)\over2(1+r_n)^2}+o_x(1)\le2/3+o_x(1).
\]
The elementary function has its maximum at \(r_n=2\). Uniformity in \(r_n\) follows because \([1+(1+r_n)u]/(1+r_n)\) stays bounded.

For a fixed \(\theta_0>17/30\), on \(T^{\theta_0}\le d\le T\) the Guth–Maynard short-interval PNT yields the continuous integral with \(o(1)\) error uniformly in \(n\). For \(\beta\le\theta=\log d/\log T\le\theta_0\), Brun–Titchmarsh gives an upper density \(2\,d\theta/\theta\) instead of \(d\theta\) for the prime harmonic sum. Explicitly partition \(d\) into cells \([D,(1+\varepsilon)D]\); their length \(\varepsilon D\) has \(\log(\varepsilon D)=\theta\log T+O_\varepsilon(1)\). Use PNT or BT on each cell, bound its positive weight at the endpoint up to \(1+O(\varepsilon)+o(1)\), sum and then let \(\varepsilon\downarrow0\). The density is \(d\theta\) in the PNT range because \(p\asymp_x T\). Sending \(\theta_0\downarrow17/30\) only after these limits preserves the strict PNT exponent.

For \(W\) the extra kernel weight is \(u^2\), \(u=1/(2-\theta)+o(1)\); for \(\Psi\) it is at most \(u^3+u^2/2+o_x(1)\), since \(r_n\ge1-O_b(1/z)\). Set \(\alpha=30/43\). With \(W\) and \(\beta=1/4\), the resulting uniform upper for the long-offset outgoing potential ratio is
\[
 1-\alpha+2\int_{1/4}^{17/30}{d\theta\over\theta(2-\theta)^2}
 =1-4/7+\tfrac12\log(119/43)<0.938.
\]
With \(\Psi\) and \(\beta=1/3\) it is
\[
 1-(\alpha^2+\alpha)/2+
 2\int_{1/3}^{17/30}{(2-\theta)^{-3}+\frac12(2-\theta)^{-2}\over\theta}\,d\theta
 <0.910 .
\]
Sum these pointwise bounds over eligible parents. The total eligible weight is \(S_U(X)+o(S_U(X))\) by the boundary bound. Subtract the contribution of long-edge children actually ending by \(X\) from \(S_U(X)\); this proves the fractions claimed, with no terminal overshoot counted as short mass.

### A factor \(2.1\) target for the difficult offsets

Replace \(\Psi_n\) by \((r_n+1/4)W_n\), which is comparable to the earlier potential. All parent and boundary estimates remain valid. Choose the fixed split \(\theta_*=4/7>17/30\), so \(u_*=7/10\). For each parent let \(J_{\rm low}\) denote its continuous normalized outgoing potential on \(1/e_n\le d<T_n^{4/7}\), integrating \(dp/\log p\) over this entire range regardless of the previous-prime ordering, and \(K_{\rm low}\) its actual ordered prime sum on this range. The limsup of \(K_{\rm low}/J_{\rm low}\) along unbounded eligible parents is at least \(2.1\); indeed the positive part of \(K_{\rm low}-2.1J_{\rm low}\) has nonnegligible total parent-weighted mass.

To verify this, put \(s=1+r_n,\ c=1/4,\ q=11/10\). The known upper on the remaining offsets is their continuous density plus \(o(1)\). Give the difficult offsets coefficient \(1+q=2.1\) in the continuous model and leave the other offsets at coefficient one. The overall model multiplier \(M\) is the integral of \((c+su)/(s-1+c)\) over \(1/s<u<1\), with a further \(q\) copies over \(1/s<u<u_*\), up to uniform \(o(1)\). These intervals have the stated order since \(s\ge2-o(1)\). Direct integration gives
\[
 (s-1+c)(1-M)=As-B+D/s,\qquad
 A=461/2000,\quad B=477/400,\quad D=63/40.
\]
Even after subtracting \((s-1+c)/200\) from the right side, the resulting quadratic multiplied by \(s\) has positive leading coefficient and negative discriminant, since \(4(A-1/200)D>(B-3/800)^2\). Thus \(M\le199/200\). Summing the actual transitions against the positive parent weights and using the same \(o(S)\) boundary estimate forces the total weighted positive discrepancy \((K_{\rm low}-2.1J_{\rm low})_+\) to be at least \((1/200-o(1))S_{(r+1/4)W}(X)\). This identifies an averaged prime estimate which would suffice for exclusion even with a constant larger than two. It does not assert such a prime estimate.

### Exact finite sums

For a chosen finite range \(L<T_{np}\le X\), enumerate a positive parent \(n\) and prime \(p>p_n\). All membership tests can use integers. Set \(e=e_n>0\) and \(e'=p e-b\varphi(n)\). Keep exactly \(0<e'\le bn\) and \(L e'<bnp\le Xe'\). The short-offset tests at exponents \(1/4,1/3\) are respectively \((e')^4<bn e^3\) and \((e')^3<bn e^2\). Sum \(1/(e'\log^2(bnp/e'))\) or \((1+\log(np)/\log(bnp/e'))/(e'\log^2(bnp/e'))\). Directly enumerating the identical children by their largest prime gives an exact partition of the unweighted or weighted total. For a numerical outgoing ratio with terminal cutoff use the same filters, divide by the relevant parent potential, and retain the chosen \(L,X\) in its label. A list restricted to \(p_m\le T_m^{3/4}\) is a strict subset of the linear-self test.

The argument identifies a prime-correlation estimate which could exclude \(x\). Neither the continuous prediction nor the upper bound for long offsets bounds the total short-offset excess for the actual primes.
