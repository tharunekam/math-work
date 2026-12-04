# Exact tests of what an exceptional-start argument must distinguish

Write \(M(n,k)=\operatorname{lcm}(n+1,\ldots,n+k)\). The following two constructions produce genuine unequal pairs with features shared by a hypothetical collision. The first makes all full prime powers arbitrarily small relative to the centers. The second reaches the inverse-square approximation scale at infinity.

Fix \(k\ge3\) such that \(k+1\) has at least two distinct prime divisors. The overlapping blocks with starts 0 and 1 have the same LCM, since \(k+1\mid\operatorname{lcm}(1,\ldots,k)\). Their product ratio is \(k+1\). This includes the surviving length-five coefficient 6. Each individual defect \(D=P_k/M\) is periodic in the starting index with period \(\lambda_k=\operatorname{lcm}(1,\ldots,k)\). This can be seen by counting excess multiples at each prime-power level. Levels above \(k\) have no excess and every other level has period dividing \(\lambda_k\). Thus any starts congruent to 0 and 1 modulo \(\lambda_k\) have these **exact two defects**, and their LCM ratio is \(P_k(m)/[(k+1)P_k(n)]\).

Matching the starts modulo a multiple of any given integer \(H\) preserves \(P_k(m)-(k+1)P_k(n)\equiv0\pmod H\). Choosing a sufficiently high power of every prescribed prime also preserves the valuations of every entry, and hence the LCM valuations, at these primes. Since \(P_k(0)>0\), successive congruences with powers tending to infinity in fact make the LCM ratio tend to one in every prescribed \(p\)-adic field.

## Simultaneous small full prime powers in both blocks

Fix \(\epsilon>0\), a modulus \(H\), and a nonempty open interval in \((1,\infty)\) for the limiting center ratio. Choose positive integers \(U<V\) with \(V/U\) in this interval. Set \(n=Uz,\ m=Vz+1\). The terms have the form \(a_i z+b_i\), with all \(a_i,b_i>0\), for a fixed finite list of forms. For each \(i\), choose pairwise coprime odd squarefree integers \(\gamma_i>1\) with
\[
                 \varphi(\gamma_i)/\gamma_i <\epsilon/2 .
\]
This is possible for any finite list by the divergence of the sum of the reciprocals of the primes, taking disjoint successive finite sets of sufficiently many odd primes. Let \(\Gamma=\prod_i\gamma_i\). For every prime dividing one of the coefficients choose an integer \(e_p\ge0\) so large that \(e_p+v_p(a_i)-v_p(b_i)\ge0\) for all \(i\), and impose
\[
      e_p\equiv v_p(b_i)-v_p(a_i)\pmod{\gamma_i}
      \quad\hbox{for every }i .
\]
The Chinese remainder theorem permits this. Put \(C=\prod_p p^{e_p}\). Then \(a_iC/b_i=h_i^{\gamma_i}\) with \(h_i\) a positive integer.

For \(z=Ct^\Gamma\) and \(t\) a positive multiple of \(H\lambda_k\),
\[
          a_i z+b_i=b_i\big[(h_i t^{\Gamma/\gamma_i})^{\gamma_i}+1\big].
\]
Since \(\gamma_i\) is odd and squarefree, the bracket factors as \(\prod_{d\mid\gamma_i}\Phi_{2d}(h_i t^{\Gamma/\gamma_i})\). Each integer polynomial has degree at most \(\Gamma\varphi(\gamma_i)/\gamma_i <\Gamma\epsilon/2\) in \(t\). The polynomials are pairwise coprime over \(\mathbb Q\), as their nonzero roots map to roots of unity of different exact orders. Their pairwise integral resultants are nonzero constants. Accordingly \(\gcd(f(t),g(t))\mid|\operatorname{Res}(f,g)|\) for integer \(t\). For any fixed prime \(p\), choose a factor of greatest \(p\)-valuation. The product of the \(p\)-parts of the other factors divides the product of the pairwise resultants in absolute value. It follows that **every full prime power** of \(a_i z+b_i\) is bounded by \(b_i\) times this fixed resultant product times the magnitude of the largest single factor, hence \(\ll t^{\Gamma\epsilon/2}\). The constants may be enormous but are fixed before \(t\) varies. Eventually all powers in all \(2k\) terms are \(<m^\epsilon\).

The prescribed finite congruences hold, and the blocks are disjoint for large \(t\). Fixing \(V/U\ne\alpha=(k+1)^{1/k}\) makes the limiting LCM ratio \((V/U)^k/(k+1)\), strictly on the chosen side of one. By taking rational slopes successively closer to \(\alpha\), decreasing \(\epsilon\) to zero, and requiring increasingly many prime powers in \(H\), one obtains genuinely unequal pairs whose LCM ratio tends to one over the reals **and** over each fixed \(\mathbb Q_p\). Every full prime power appearing in these blocks is \(m^{o(1)}\) along this sequence. This diagonal assertion does not prescribe a rate of approach at the real place in terms of \(m\).

The same argument includes any finite list of additional integer affine forms with nonzero slopes in the common parameter and nonzero constant terms, after changing signs where needed. For a minus sign use the factors \(\Phi_d\) of the difference of powers. For the two block lists themselves all signs above are positive.

The cyclotomic and exponent-CRT construction follows Balog and Wooley's Lemma 2.2. Their Theorem 2 gives simultaneous smoothness in ordinary primes. Here the resultant bound gives the additional statement about entire prime powers and the construction retains prescribed start residues. A. Balog and T. D. Wooley, *On strings of consecutive integers with no large prime factors*, pp. 268–273. https://doi.org/10.1017/S1446788700001750

## The inverse-square real scale with arbitrary fixed local tests

For clarity take odd \(k\), so that \(x=n+(k+1)/2,\ y=m+(k+1)/2\) are integral. This applies in particular to \(k=5\). Let \(Q\) be any sufficiently large modulus including the required local tests and \(\lambda_k\), and prescribe for \(x,y\) the residues of the two overlapping controls. The radical \(\alpha\) is irrational by the degree argument in the companion note. Write \(p_i/q_i\) for its ordinary continued-fraction convergents.

The vectors \((q_i,p_i),(q_{i-1},p_{i-1})\) have determinant \(\pm1\). They therefore form an invertible basis modulo \(Q\). Take coefficients \(r\in[Q,2Q)\), \(s\in[3Q,4Q)\) representing the unique pair of residues needed for the target \((x,y)\), and choose the integer linear combination with these coefficients. Put \(e_i=\alpha q_i-p_i\). Adjacent errors have opposite signs, \(|e_i|<|e_{i-1}|\), and \(1/(2q_i)<|e_{i-1}|<1/q_i\) for all sufficiently large \(i\). Therefore \(re_i+se_{i-1}\) has the sign of \(e_{i-1}\), and
\[
      Q^2/2 < |x(\alpha x-y)| <36Q^2 .
\]
For the lower bound use \(s-r>Q\) and \(x\ge Qq_i\). For the upper bound use \(x<6Qq_i\). This gives infinitely many disjoint pairs on both sides of the irrational slope, all in the prescribed residue classes.

The exact scale needed by the normalized product equation is more restrictive. Let \(\Delta=x(\alpha x-y)\). With \(\Delta\) bounded and \(A=k(k^2-1)/24\), the product in centered coordinates is \(z^k(1-A/z^2+O_k(z^{-4}))\). Consequently
\[
 \frac{P_k(m)}{(k+1)P_k(n)}
   =1+\frac{A(1-\alpha^{-2})-k\Delta/\alpha}{x^2}
       +O_{k,Q}(x^{-4}).
\]
Choosing \(Q\) sufficiently large makes the two signs of \(\Delta\) give ratios on opposite sides of one, all unequal for large \(i\). Every pair has relative LCM difference \(O_{k,Q}(x^{-2})\). The exact product equation would require
\[
     \Delta=\frac{(k^2-1)(\alpha-\alpha^{-1})}{24}+O_k(x^{-2}).
\]
Thus finite local constraints and even inverse-square-order real approximation can hold simultaneously at arbitrarily large heights. This construction gives no bound of the first construction's strength on prime powers. Combining those properties with the prescribed curvature to the stated shrinking precision and the exact global product identity remains an open step.

The integer-only control uses coefficient 6, modulus 12,600, and 41 consecutive pairs of convergents. It checks both block defects, all product congruences, LCM valuations at 2, 3, 5 and 7, both approximation bounds, both signs, and strict LCM inequality on every pair.
