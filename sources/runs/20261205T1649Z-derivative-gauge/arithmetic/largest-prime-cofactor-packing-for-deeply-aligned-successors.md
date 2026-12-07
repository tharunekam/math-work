# A pointwise bound for repeated prime alignments using the remaining cofactor

Let \(0<x<1\) and \(R_m=\varphi(m)/m>x\), \(m\) squarefree. Write \(t=(R_m-x)^{-1}\), \(p=P^+(m)\le t\), \(L=\log t,\ z=\log p,\ h=\log m/L,\ H=\log m/z\), \(g(v)=v\log(2+v)\), and \(V_0=t/(mL^2)\). Omit bounded initial times. Assume either that \(x\) is rational, or that the Euler law has bounded upper symmetric density at \(x\). The latter statement is conditional pointwise in \(x\); the first requires no density assumption.

For any fixed \(0\le c<1\), \(\epsilon>0\), the genuine terminal sum of \(V_0\exp(cg(h))\) on
\[
     g\big((H-L/(2z))_+\big)-c g(h)>(1/2+\epsilon)L                    \tag{1}
\]
is absolutely finite. The same implication for any fixed polynomial height weight follows by allowing an arbitrarily small positive \(c\) with appropriate strict margins, or directly inserting a polynomial below. All ranks and choices of the actual largest prime are included.

For a palette of largest primes in \(Y<t\le2Y\), \(P<p\le2P\), define its harmonic weight \(w_{Y,P}=\sum_{p\ {\rm allowed}}1/p\). If \(2P\le Y^{1/2-\kappa}\) with fixed \(\kappa>0\), this weight can be retained in (1). More precisely, whenever \(w_{Y,P}\le Y^{-\lambda_{Y,P}}\), \(0\le\lambda_{Y,P}\le1/2\), one may substitute \(1/2-\lambda_{Y,P}+\epsilon\) on its right. Empty palettes are ignored. Thus a single prime prescribed in each pair of dyadic blocks contributes its full saving \(\log p/\log Y+o(1)\), independently of the number of actual parents of that prime. No separate bound on the number of allowed dyads is needed.

**Square-root divisor for every positive tame label.** On \(Y<t\le2Y\) write \(L_0=\log Y\). In both hypotheses one has \(R_v-x\gg_x1/[v\log(2v)]\) for every positive \(v\). For rational \(x=a/b_0\) the stronger bound \(1/(b_0 v)\) is immediate. In the finite-density case the exact-prefix cylinder of \(v\) through \(Z=(2v)^2\), if \(P^+(v)\le Z\), has probability \(\gg1/[v\log(2v)]\); to get the sharp separation directly, choose instead \(Z=\max(2v,(R_v-x)^{-1})\) times a sufficiently large absolute constant. The conditional mean tail loss is \(O(1/Z)\), so at least half its cylinder lies within \(2(R_v-x)\) of \(x\). Bounded upper density gives \(t_v\ll_x v\log(2v t_v)\), whence \(t_v\ll_x v\log(2v)\), including bounded values after changing the constant.

We may restrict to \(h\le K L_0/\log L_0\), since the exception is absolutely summable with the stated superexponential weight for large \(K=K(c)\), as in large-terminal-heights-and-sharply-aligned-successor-primes.md. Thus \(\omega(m)\ll_K L_0^2\), \(m\gg_x Y/L_0^2\). Also \(p\gg_x L_0\) because \(\log m\le\sum_{q\le p}\log q\ll p\) and the separation gives \(\log m\ge L_0-O(\log L_0)\). Choose a fixed \(D=\gamma_x\sqrt Y\) with \(0<\gamma_x<\sqrt{x}/2\). Form ordered initial prime products \(v\) of \(m\) up to and including their first crossing of \(D\). For every preceding \(v<D\), \(R_v\ge R_m>x\), and for the next prime \(q\),
\[
  \frac{c_x}{v\log(2v)}\le R_v-x\le 1/Y+\omega(m)/q .
\]
For large \(Y\), the first term on the right is smaller than half the left uniformly when \(v<D\). Therefore \(q\le \Delta v\) with \(\Delta=C_{x,K}L_0^3\). By induction the divisors \(b\) of the ordered crossing product cover all scales up to that product, in the sense that there is a divisor in \([y/\Delta,y]\) for each \(1\le y\le v_{\rm cross}\): when adjoining \(q\le\Delta v\), old divisors serve \(y\le v\), \(v\) serves \(v<y<q\), and a multiple by \(q\) serves \(y>v,\ y\ge q\). In particular choose a deterministic \(b\mid m\) in \([D/\Delta,D]\). For a fixed complement \(r=m/b\), every admissible \(R_b\) lies in the interval \(R_r^{-1}(x+[1/(2Y),1/Y))\) of length at most \(1/(xY)\). Distinct squarefree \(b\)'s have distinct ratios: cancel common primes; the greatest prime of the remaining symmetric difference appears in the denominator on just one side and divides no strictly smaller prime minus one. Distinct fractions with denominators at most \(D\) are at least \(1/D^2>1/(xY)\) apart. Thus at most one insertion is possible per complement, including any endpoint ties. In the palette range \(m/p\gg Y^{1/2+\kappa}/L_0^2>D\), so the *first* crossing precedes \(p\). Then \(b\) is coprime to \(p\); fix \(p\) separately and let \(r=m/(pb)\). Again at most one \(b\) restores the window for each pair \((p,r)\). This is a genuine restriction on actual multiple-parent families.

**Uniform remainder and summation.** Put \(z_0=\log(2P)\) on each largest-prime dyad. All remainders are supported on primes \(\le e^{z_0}\). Their squarefree reciprocal weights sum to \(O(z_0)\). Under their normalized weights,
\[
 \mathbb P(\log r/z_0\ge k)\ll
       \exp[-g(k)+C(k+1)]                                               \tag{2}
\]
uniformly for \(k\ge0,z_0\ge2\). Indeed \(\log {\mathbb E}\exp(v\log r/z_0)\le\sum_{q\le e^{z_0}}(q^{v/z_0}-1)/q\ll e^v\) for \(1\le v\le C z_0\); the bound follows by ordinary prime dyads using \(\sum_{2^j<q\le2^{j+1}}1/q\ll1/(1+j)\) and summing the exponential increment. The dyadic rounding costs a bounded factor in this range. The support has \(\log r\ll e^{z_0}\), so optimizing at \(v=\max(1,\log(2+k)-C')\) stays in range whenever the tail is nonempty. This proves (2).

In the unrestricted case sort by the integer \(k=\lfloor\log r/z_0\rfloor\); in the palette case the separate \(p\) costs at most one additional unit of height, plus rounding. The bound before (2) for the mass of one such bin is
\[
 \frac{C\sqrt Y\,\Delta z_0}{L_0^2}\ W\,
 \exp[-g(k)+C(k+1)+c\,g((z_0/L_0)(k+2)+1/2+C_x/L_0)],               \tag{3}
\]
where \(W=1\) or \(W=w_{Y,P}\). This uses \(1/b\le\Delta/D\), uniqueness of \(b\), and \(\log b\le L_0/2+O_x(1)\). Both \(k\) and \(h\) are nonnegative; the upper bound in the test can be replaced by its positive part for small initial parameters.

For details of uniformity, first \(k>K_1L_0/\log L_0\) costs \(O(e^{-L_0})\) summed by (3) on choosing \(K_1\) large in terms of \(c<1\). Indeed \(z_0/L_0\le1+O(1/L_0)\) since \(p\le2Y\), and for such \(k\) the difference \(g(k)-c\,g((z_0/L_0)(k+2)+1/2+O(1/L_0))\) is at least \((1-c)g(k)/2\) uniformly at large \(Y\). For the remaining \(k\) use \(z\ge\log L_0-O_x(1)\), \(z_0-z\le\log2,\ L-L_0\le\log2\). Since \(b\in[D/\Delta,D]\) and \(\log\Delta=O_x(\log L_0)\), the difference between \(k\) and \((H-L/(2z))_+\) is \(O_x(1+k/z_0+(\log L_0)/z_0)\). In particular their \(g\)-difference is \(O_x((1+k/z_0)\log(2+k))=o(L_0)\), uniformly. The test argument in (3) is \(h+O_x(1+(\log L_0)/L_0+h/L_0)\); its \(g\)-error is \(O_x(\log(2+L_0))=o(L_0)\). All \(O(k+1)\) errors in (2) are \(o(L_0)\). Thus any bin containing an exceptional label in (1), or its palette variant, costs \(O_{x,c,\epsilon}(e^{-\epsilon L_0/2})\) after the \(W\) factor. There are \(O(L_0)\) possible dyads \(P\), and \(O(L_0)\) remaining \(k\). Summation over the ordinary \(Y\)-dyads converges. For a fixed polynomial height test in place of the exponential, its log weight on the tame sector is \(O(\log L_0)\), giving the claimed polynomial version with \(c=0\) in the exceptional inequality.

**Implication for extremely short offsets.** For a true edge \(m=np\), \(s=T_n\), \(w=p-(1+xs)>0\), \(0<w<1\), put \(h_n=\log n/\log s\). Consider any sector in which \(\log_2 t=o(\log p)\) and \(\log p=o(\log t)\) uniformly. Then for each fixed \(0<\delta<2\), the actual mass with
\[
                  \log(1/w)<(2-\delta)g(h_n)
\]
is absolutely summable even with the weight \(V_0e^{cg(h)}\), every fixed \(c<1\), and with arbitrary rank. Indeed \(L=2z+\log(1/w)+O_x(1)\), \(H=(1+O_x(1/z))h_n+1\), and \(h=(z/L)H\). If \(g(H)\gg L\) then \(H\gg L/\log L\), hence \(L/(2z)=o(H)\); these statements hold as soon as \(g(H)\ge c_0 L\) for fixed \(c_0>0\), with the respective constant lower bounds. Also \(g(h)=o(g(H))\) as \(z/L\to0\). The displayed violation forces \(g(H)\ge(1/(2-\delta)-o(1))L\). It satisfies (1) for a fixed positive \(\epsilon\). This is an upper on actual weight, with no extrapolated prime counts at a subunit offset. At fixed power ratios \(p=t^{\beta+o(1)}\) with \(0<\beta<1\), (1) instead gives the threshold \((1-c\beta)g(H)\le(1/2+\epsilon)L\) off a finite exceptional mass after making the strict margin explicit; the palette factor can reduce the right side at \(\beta<1/2\).

The square-root spacing idea and fixed-polylogarithmic height cap \((D+1)/2\) occur in rational-farey-rank-log-saving.md, smooth-penultimate-labels-and-totient-equation.md, rare-pattern-mesoscopic-divisor-packing.md and adaptive-divisor-truncated-prime-height.md in the parent run directory. In particular for \(p\le(\log t)^D\) our threshold specializes to the same leading cap on \(h\), away from any fixed positive margin. The advances used here are the unrestricted moving \(p\), the normalized cofactor cost at that actual \(p\), absolute summation with a superexponential terminal test, the explicit fixed-prime multiplicity factor, and the resulting offset constraint. Finite density or rationality alone still permits offsets arbitrarily smaller than this threshold.

**A second-order bound on the central part of the ultradeep range.** Let \((\log L)^2=o(z)\) and \(z=o(L\log\log L/\log L)\). For each fixed \(\delta>0\) one can replace the last strict offset condition by the sharper
\[
 \log(1/w)<2h_n\log(2+h_n)+(2-\delta)h_n\log\log(3+h_n).              \tag{4}
\]
Its actual terminal sum remains finite. The needed improvement in (2) comes from the sharper standard elementary estimate for the same Euler product
\[
 \log{\mathbb E} e^{v\log r/z_0}\ll e^v/(1+v),\qquad 1\le v\le2z_0 .
\]
For completeness split the geometric prime dyads at half the terminal dyadic index. Below \(e^{z_0/2}\), \(e^{v\log q/z_0}-1\ll (v\log q/z_0)e^{v/2}\), giving \(O(v e^{v/2})\). Above that point the dyadic reciprocal masses are \(O(1/z_0)\), so their geometric sum is \(O(e^v/[z_0(1-e^{-v\log2/z_0})])=O(e^v/v)\). The lower contribution is absorbed by the same bound. Take \(v=\log(2+k)+\log\log(3+k)-O(1)\), reducing to the trivial bound for small \(k\); on the nonempty range \(k\ll e^{z_0}/z_0\) it is at most \(2z_0\). The exponent in (2) improves to
\[
       -k\log(2+k)-k\log\log(3+k)+O(k+1).                              \tag{5}
\]
As above one may discard the bins \(k>K_1L/\log L\) absolutely. On (4), \(L=2z+\log(1/w)+O_x(1)\), so \(H\gg L/\log L\). On the remaining bins \(H\asymp L/\log L\). We have \(h_n=H+O_x(1+H/z)\) and \(k=H+O_x(1+L/z+H/z)\). The resulting change in either entropy term in (5) is \(O_x((1+L/z)\log L)=o(H\log\log H)\). Also \(g(h)\ll(z/L)g(H)=O(z)=o(H\log\log H)\); the palette factor is unnecessary here. By (4) the exponent \(\tfrac12 L-g(k)-k\log\log(3+k)+c g(h)+O(k+\log L)\) is at most \(-(\delta/2-o(1))H\log\log H\). The exponential of this bound beats every fixed inverse power of \(L\), so the same complete dyadic summation proves the claim. This second-order condition is imposed along a specified sector of scales with the displayed uniform little-o hypotheses.
