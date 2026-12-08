# Gap labels near the quadratic threshold

Write \(C_j=F(4^j)\) and \(S(N)=\sum_{d\le N}\lfloor\sqrt{N/b(d)}\rfloor\). For a positive integer \(K\), define
\[
 T_K(G)=\{1\le d\le G: d^2\le K b(d)(1+\lfloor\log_4 d\rfloor)\}.
\]
This condition can fail even when the code has lower endpoints in all of the fixed rational exponent bands below two. For instance, the envelope \(b(d)\le d^2/(\log d)^2\) allows every fixed smaller exponent as a growth rate while forcing \(T_K\) to be finite for every fixed \(K\).

If \(4^j\le mS(4^j)\) for all sufficiently large \(j\), put \(K=204865536m^2+1\). The kernel-checked finite argument gives arbitrarily large positive \(G\) with
\[
 G\le 3201024m^2(1+\lfloor\log_4G\rfloor)\,|T_K(G)|.
\]
Consequently, if \(|T_K(G)|=o(G/\log G)\) for each fixed \(K\), the normalized means have liminf zero. The result only needs a lower assumption on the means for its contrapositive. The constants are explicit and no optimality is asserted.

The existing W96 energy estimate implies \(4^{j-1}\le 1042m^2 j C_j^2\). Some two-step increases \(C_{j+2}>2C_j\) occur arbitrarily late: sustained failure gives growth of only \(2^r\) over \(2r\) scales and contradicts the displayed inequality. At such an increase consider the shell of \(s=C_{j+2}-C_j>C_{j+2}/2\) marks in \((4^j,U]\), where \(U=4^{j+2}\). The integer grid width \(G=2(1+\lfloor U/(s-1)\rfloor)\) gives \(U<Gs\le8U\). By Cauchy–Schwarz on the grid cells, at least \(s/2\) distinct labels of length at most \(G\) read actual lower marks from this shell. Combining the grid width with the population bound gives the stated count. For a counted label, if \(2(1+\lfloor\log_4d\rfloor)\le j\) then already \(d^2<4^j<b(d)\); otherwise its logarithm is large enough to substitute for \(j\).

The exact statements are `QuadraticScale.near_quadratic`, `CriticalTailCount.cofinal` and `CriticalTailCount.small_mean`. All use the upstream consistency and square-root numerator. The unrestricted H2 and the case with a sufficiently large quadratic tail remain open.
