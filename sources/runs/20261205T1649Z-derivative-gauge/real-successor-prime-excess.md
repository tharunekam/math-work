# A necessary weighted excess of close successor primes at every real derivative candidate

Let \(R_m=\varphi(m)/m\), \(p_n=P^+(n)\) for squarefree \(n\), with \(p_1=1\). Suppose the ordinary totient-ratio CDF has finite positive derivative \(d\) at \(x\in(0,1)\). For \(R_n>x\) write
\[
 e_n=\varphi(n)-xn,\quad T=T_n=n/e_n,\quad z=\log T,\quad
 r_n=\log n/z,\quad Q_n=1+xT,\quad U_n=(r_n+1/4)/(e_n z^2).
\]
Here \(e_n\) is real. Fix sufficiently large \(T_0\). Put
\(S_U(X)=\sum_{T_0<T_n\le X,\;p_n\le T_n}U_n\). The eligible set of parents enlarges \(p_n\le T_n\) to \(p_n\le Q_n+T_n\).

There is \(a_x>0\) such that the following comparison holds. Set
\(\eta_n=a_x/[e_n\log(4nT)]\). For \(\delta=p-Q_n>0\) put
\[
 z'=\log(pT/\delta),\quad u=z/z',\qquad
 k_n(p)={u^2\over\delta}
 {1/4+(r_n+\log p/z)u\over r_n+1/4}.
\]
Let \(K_n^{\rm short}\) sum \(k_n(p)\) over primes \(p>p_n\) with
\(\eta_n\le p-Q_n<T^{4/7}\). Let \(J_n^{\rm short}\) integrate the same positive function against \(dp/\log p\) over this whole interval, with no ordering restriction. Then
\[
 \sum_{\rm eligible,\; T_0<T_n\le X}
 U_n(K_n^{\rm short}-2.1J_n^{\rm short})_+
 \ \ge\ (1/200-o(1))S_U(X).                                      \tag{1}
\]
The left side may retain \(T_{np}\le X\) on its discrete transitions. This extends the factor \(2.1\) statement of rational-successor-prime-excess.md from rational targets to every real derivative candidate. It does not give an upper bound on the left side.

## The arithmetic cutoff for a real centre

Finite upper density implies \(m|R_m-x|\ge a_x/\log(2m)\) for every squarefree \(m\), by the single-cylinder argument of prime-intensity-tilt.md. In fact finite ordinary derivative gives
\(m\log(2m)|R_m-x|\to\infty\): set \(h_m=1/[m\log(2m)]\). The event that the selected primes through \(m^2\) are exactly those dividing \(m\) has probability \(V(m^2)/\varphi(m)\gg h_m\). The independent remaining loss has expectation at most \(\sum_{k>m^2}k^{-2}\le m^{-2}\). A fraction \(1-O(m^{-1/2})\) of that cylinder therefore lies in an interval of length \(m^{-3/2}=o(h_m)\) ending at \(R_m\). If the rescaled centres \((R_m-x)/h_m\) had a bounded subsequence, pass to a limit \(w\). For any fixed \(\epsilon>0\) the small interval then lies inside \(x+h_m(w-\epsilon,w+\epsilon)\); its normalized mass is at most \(2d\epsilon+o(1)\), impossible as \(\epsilon\downarrow0\). An attained centre is excluded by the same fixed-pattern argument with cutoff tending to infinity.

For \(p>p_n,\ p>Q_n\), the identities \(e_{np}=e_n(p-Q_n)\), \(T_{np}=pT/(p-Q_n)\) and \(k_n(p)=U_{np}/U_n\) are exact. The condition \(p\le T_{np}\) is exactly \(p-Q_n\le T\). For sufficiently large \(T\) this gives \(p\le2T\), since \(x<1\) and \(Q_n=1+xT\le T\). This proves \(p-Q_n\ge\eta_n\) with the stated choice of constant. Also \(r_n\ge1-O_x(\log z/z)\): the condition matters only if \(n<T\), when \(n/T\ge a_x/\log(2T)\).

## Counting incoming child potential

The prefix and partial-summation proof of sharp-reciprocal-defect-law.md uses only
\(1/e_n=T_n/n\) after the positive accuracy window is converted to weights. It gives
\[
 \sum_{T_0<T_n\le X,\;p_n\le T_n}1/e_n
       \ \sim\ (xe^\gamma d/2)(\log X)^2 .
\]
More explicitly, integrate the probabilities of the linear-cutoff prefix hits \(1\le H(R_m-x)\le2\), each asymptotic to \(d/H\), after division by \(V(H)\). Each atom contributes the clipped interval length in \(H\) divided by \(\varphi(m)\). The clips are squeezed by cutoff powers \(1-\epsilon\) and \(1\) and terminal endpoints \(X,2X\), exactly as in that proof, with \(R_mT_m/\varphi(m)=1/e_m\). No integrality enters. Partial summation gives \(\sum 1/(e_nz^2)\sim xe^\gamma d\log\log X\), so \(S_U(X)\to\infty\).

The enlarged eligible set has total weight \(S_U(X)+o(S_U(X))\). Here are the details needed for real \(x\). In \(Y<T_m\le 2Y,\ p_m\le CY\), the prefix of cutoff \(CY\) has mass \(O_x(1/Y)\) by the local upper bound at \(x\), independent suppression up to \(\max(CY,Y^2)\), and the post-\(Y^2\) tail estimate. The exponential moment bound for \(Z=\log m/\log(CY)\) is \(\mathbb E e^{sZ}\le\exp(O_C(e^s))\) at \(s=\tfrac12\log\log Y\), using independence, convexity and \(\sum_{p\le CY}\log p/p\ll\log Y\). Splitting at \(3\log Y/\log\log Y\) yields \(\mathbb E[(1+Z)1_{\rm hit}]\ll\log Y/(Y\log\log Y)\). Converting prefix weights \(V(CY)/\varphi(m)\) to \(U_m\ll Y(1+Z)/(m\log^2Y)\) bounds the dyad sum by \(O(1/\log\log Y)\). A boundary label \(n=mq,\ T_n<q\le C T_n\) has \(q/T_m=q/T_n+R_m\), \(T_m\asymp T_n\), \(q-Q_m=qT_m/T_n\asymp T_m\), \(p_m\le q\ll T_m\). For each fixed \(m\), its boundary children carry \(O_C(U_m/\log T_m)\) by the dyadic prime count. Summing the dyad estimate gives \(O(1+\log\log\log X)=o(S_U(X))\). All bounded-cutoff exceptions are finite. Every counted positive child has a unique eligible parent, with \(T_n<T_{np}\); eligible parents of bounded accuracy give only finitely many counted children.

## Integrated model and the factor 2.1

Over \(\eta_n\le\delta\le T\), \(\log p=z+O_x(1)\). On the portion \(\delta\le T/\log T\),
\(u^2d\log\delta/\log p=(1+O_x(1/z))\,du\), since \(du/d\log\delta=u^2(1-\delta/p)/z\). The remaining range contributes \(O_x(\log z/z)\). The lower \(u\)-endpoint is
\[
 \frac{1}{1+r_n+O_x((\log z+\log(2+r_n))/z)}.
\]
Its difference from \(1/(1+r_n)\) tends uniformly to zero: divide the perturbation by a factor comparable to \((1+r_n)^2\). The normalized integrand \([1/4+(1+r_n)u]/(r_n+1/4)\) is uniformly bounded. Thus the real-defect lower cutoff has the same leading model as the integral-defect cutoff. The short endpoint \(\delta=T^{4/7}\) gives \(u_*=7/10+o(1)\).

Giving short offsets multiplier \(2.1\) and long offsets multiplier \(1\), the modeled outgoing-to-parent ratio is the integral of \((c+su)/(s-1+c)\) on \(1/s<u<1\), plus 1.1 copies on \(1/s<u<7/10\), up to uniform \(o(1)\), where \(s=1+r_n\), \(c=1/4\). Denote the two-integral expression by \(M\). Direct integration yields
\[
 (s-1+c)(1-M)=(461/2000)s-477/400+(63/40)/s .
\]
Subtracting \((s-1+c)/200\) leaves a positive quadratic after multiplication by \(s>0\), since its leading coefficient is positive and \(4(461/2000-1/200)(63/40)>(477/400-3/800)^2\). Hence \(M\le199/200\). The classical short-interval PNT in the range \(\delta\ge T^{4/7}>T^{17/30}\) bounds the actual long part by its unordered continuous model plus \(o(1)\), by fixed-ratio multiplicative subdivisions then shrinking the mesh. Summing over eligible parents and using the incoming bound proves (1).

## What the ordinary upper sieve covers

On a dyad \(\delta\asymp T^\theta\), \(0<\theta<4/7\), Brun–Titchmarsh bounds the harmonic prime density by \(2/\theta\) times the continuous density, as in the rational paper. This exceeds \(3.5\) throughout that range and supplies no bound for a polynomially subunit \(\delta\). The interval PNT does apply at each fixed \(\theta>17/30\), including the upper edge of the displayed difficult interval. An almost-everywhere short-interval estimate for real origins by itself has no domination statement for the weighted \(Q_n\). Positivity of the derivative gives macroscopic weak equidistribution of the \(T_n\) in a dyad; its unknown error rate need not control a union of polynomially many moving exceptional intervals.

There is also a deterministic obstruction to *any* pointwise comparison, even after restricting to actual ordered parents. Fix \(B>0\), all large dyads \(P\), and let \(H=P^{B+2}\), \(Q=P^{1/3}\). For every prime \(P\le p\le2P\) put \(y_p=x/(1-1/p)\). Use all-power-cutoff-window-mass.md with lower prefix \(Q=H^{1/[3(B+2)]}\) at this moving compact centre: the squarefree \(n\) through \(Q\) with \(H(R_n-y_p)\in[1,2]\) and \(n\le H^C\) have prefix probability \(\gg H^{-1}(\log H)^{-C_0}\), uniformly in \(p\). For each such \(n\), \(m=np\) has \(T_m\asymp H\), \(T_n\asymp P\), \(p-Q_n=pT_n/T_m\asymp P^{-B}\), and \(u\to1/(B+2)\). Its contribution \(k_n(p)\gg_{x,B}P^B\). The continuous \(J_n^{\rm short}\) is \(O_{x,B}(1)\), even with its lower integration endpoint extended to \(\delta=0\); this follows by the same change of variable, since \(r_n\ge0\) and \(c=1/4\). The conclusion about a single extraordinary edge holds at *every* interior \(x\) for the untruncated positive-offset sum. At a bounded-upper-density \(x\) every one of these edges also obeys the arithmetic cutoff.

The \(y_p\)-windows are disjoint since their separation is \(\gg_x P^{-2}\), whereas \(H^{-1}=o(P^{-2})\). For each \(p\) the prefix lower estimate gives \(\sum_n1/n\gg H^{-1}(\log P)^{1-C_0}\). As \(U_{np}\gg H/[nP(\log P)^2]\) and there are \(\asymp P/\log P\) primes, the constructed children contribute \(\gg(\log P)^{-2-C_0}\) of absolute weighted excess on each such dyad. This lower bound sums to a finite number over the dyadic parameter \(P\); it does not deliver the divergent positive proportion in (1). Conversely it disproves every uniform parent-by-parent bound by a fixed factor. A weighted estimate for the actual exceptional parents is still needed.

The two-prime sieve in all-power-predecessor-pair-sieve.md supplies an unconditional upper estimate for one part of that exceptional family when the preceding offset has positive-power size and the final inverse-prime resolution is near the square-root scale. It does not reach all polynomially subunit final offsets.
