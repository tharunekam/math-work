# Fourth-minor extension of the distance-band estimate

The bound \(\log(\operatorname{per}A/\operatorname{per}D)\ge L/(256n^2)\) holds for \(n\ge2^{29}\). Use the notation and identities of the third-minor manuscript (Git blob 750e131d602570d3e71ae136a3601f07ed6e3a8e). This supplement replaces its bounds on the neighboring differences of \(H_k\). Set \(N=2^{29}\). The original Gaussian bad-region bound \(24n e^{-n/81920}+24e^{-n(3/4096)^2/2}\) is below .1 and decreasing for \(n\ge N\); thus its bound 3.6 covers \(L\ge30n^2\). Assume \(L<30n^2\), \(\tau=\sqrt{L/n}\).

Continue the scales in \(|\log(u/u_0)|\le .1\). Put \(m=2.95\), \(l=.67\), so \(l/n<u_i<m/n\). Direct overlap is at least \(e^{-.2}\cdot.0703-2\sqrt2m^2\sqrt{30/N}>.05173>1/20\). The centered inverse bound 41 and row-mean subtraction give \(\|(\log u)'\|_\infty\le41m^2\sqrt{30/N}<.085\), proving continuation. Each entry of \(S\) is at most \(9/n\). The ratio recursion has contraction \(20/21\) and additive bound \(10r/n\) for all \(r\le R=\lfloor\sqrt n\rfloor\), since \(9R/n\le9/\sqrt N\). Its terminal term \(2(9n/l^2)^2(20/21)^{R-4}<1/n\). Hence \(\Gamma_r-1\le[10(21r+420)+1]/n\) for \(r\le4\). The row-draw expansion, with distinct-column probability at least \(1-9\binom r2/n\), now gives \(n|M_r-1|\le K_r\) for
\[
 (K_1,K_2,K_3,K_4)=(4411,9260,14550,20300).
\]
As in the third-minor proof, \(n^2\|\Delta u\|_\infty\le3m^3/(1-\sqrt2m^2\sqrt{30/N})<78\). The neighboring row or column difference has 1-norm at most \((126+25t\tau)/n\), from \(78/l+m^2<126\), \(2\sqrt2m^2<25\).

Use the same \(C=\{j,j+1\}\), \(H_k=M_{\{i,k\},C}-1-S_{kj}-S_{k,j+1}\) for \(k\ne i\). Fix \(k,k+1\ne i\), and put \(R'=\{i,k,k+1\}\). In the common-child expansion of \(H_k-H_{k+1}\), write the coefficient \(M_{R',C\cup\{d\}}-1\) for \(d\notin C\) as
\[
 J_d+\sum_{a\in R'}S_{ad}.
\]
The explicit part contributes at most \(27(126+25t\tau)/n^2\), by \(\max S\le9/n\) and the row-difference estimate. The fourth-minor expansion in two successive retained columns, just as for \(H\) with transposed indices, gives \(|J_d|\le14600/n\) and
\[
 |\Delta J_d|\le20300(126+25t\tau)/n^2
 \quad(d,d+1\notin C).
\]
Indeed the constant term in that expansion is precisely the neighboring difference of \(\sum_{a\in R'}S_{ad}\). Put \(a_d=u_dJ_d\) outside \(C\), zero inside. Its sup is \(43070/n^2\), and away from the gaps its difference is at most \((8.8\cdot10^6+1.5\cdot10^6t\tau)/n^3\).

Apply the spatial shift identity from the third-minor proof to the row change against this \(J_d\). Two end contributions and at most four differences next to a zeroed coordinate each cost \(m\,43070t/n^2\); adjacent excluded coordinates can only lower this count. Write \(\rho=\sqrt{30/N}\). In units \(n^{-2}\) the other costs are \(78\cdot14600/l\) from the exterior scale, \(m\,43070\) from the natural distance, and \(m\sqrt2\,t(8.8\cdot10^6\rho+1.5\cdot10^6\cdot30t)\) from the ordinary differences. Adding the explicit \(27(126+25t\tau)\) gives
\[
 n^2|\Delta H_k|\le 1.84\cdot10^6+.78\cdot10^6t+188\cdot10^6t^2+675t\tau .
\]

Now \(|H_k|\le9280/n\), and \(a_k=u_kH_k\), zero at \(i\), has sup \(27376/n^2\). For \(k,k+1\ne i\), \(n^3|\Delta a_k|\) is at most
\[
 6151840+2301000t+554600000t^2+1991.25t\tau .
\]
The common-child identity for \(Z_{ij}=Q_{ij}-1-S_{ij}+t_j-S_{ij}^2\) is unchanged. The bounds for \(n^2|\Delta_j Z|\), as coefficients of \(1,t,t^2,t^3\), are respectively \(1162000,330000,252000,547000\). Explicitly the constant is bounded by \(78\cdot9280/l+m\,27376\); the linear term by \(4m\,27376+m\sqrt2\rho\,6151840\); the quadratic by \(m\sqrt2(\rho\,2301000+30\cdot1991.25)\); and the cubic by \(m\sqrt2\rho\,554600000\).

The shifted-square estimate gives \(n^2|\Delta t_j|<13400\) from \(2m\cdot78\cdot9/l^2+2m^4+2m^3\cdot78\). The remaining \(T=Q-1-S-S_{ij}^2\) satisfies \(|T|\le4421/n\), with the square here taken entrywise. For \(r_{ij}=u_i u_j T_{ij}\), this gives \(|r_{ij}|<39000/n^3\) and
\[
 n^4\int_0^1\max_{i,j}|\Delta_j r_{ij}|\,dt
 \le m\cdot78\cdot4421+
 m^2(13400+1162000+330000/2+252000/3+547000/4)<14\,700\,000 .
\]
Using the same formulas for \(W_d,U_d\) with the new \(m,78\) gives \(|\Delta(dW_d)|<4200/n^3,\ |\Delta(d^2U_d)|<55000/n^4\). Both recovered perturbation terms are nonnegative. The relative adverse contribution is consequently bounded by
\[
 (14700000+39000+4200)/n+55000/n^2 < .028 <11/256 .
\]
The \(3/64\) capacity gain leaves the asserted \(1/256\) log gap. This is a finite analytical cutoff for the permutation problem.

Independent fourth-minor estimate, 6 December 2026.
