# A bounded-density bootstrap and the full power range

This extends low-count-fourier-derivative-criterion.md. Work in the additive log variable \(Y\) with law \(\mu\), fix \(0<a<b<1\), set \(h_n=2^{-n}\), \(H_n=2^n\), \(N_n=\#\{p\ \mathrm{marked}:H_n^a\le p\le H_n^b\}\). There is a fixed \(K=K(a,b)\) such that with \(\lambda_n(E)=\Pr(Y\in E,N_n<K)\), at every real \(y\):

1. \(\sup_n \lambda_n([y-h_n,y+h_n])/h_n<\infty\) if and only if the same bound holds for \(\mu\).
2. The CDF has derivative zero at \(y\) if and only if \(\lambda_n([y-h_n,y+h_n])/h_n\to0\).
3. The CDF has a finite two-sided derivative at \(y\) if and only if the boundedness condition for \(\lambda_n\) in 1 holds and the two low-count tests in (3) of the companion hold: the signed series of low-count dyadic imbalances converges, and the low-count shape discrepancy on \(1/2\le|u|\le1\) tends to zero.

These assertions also hold for finitely many fixed disjoint exponent bands in \((0,1)\), taking \(\lambda_n\) on the intersection of their low-count events. No derivative hypothesis is part of the three criteria.

## Contraction from coarser scales

First consider a narrow band \([a_0,b_0]\) inside \([a,b]\) with \(b_0/a_0<1.1\). For each sufficiently large fixed integer \(j\) put \(E_h=[y-h,y+h]\). Dropping zero bits and the distinctness restriction after Palm deletion, and majorizing \({\bf1}_{N\ge j}\) by \((N)_j/j!\), gives
\[
 {1\over h}\Pr(Y\in E_h,N\ge j)
 \le {C j C_1^{\,j}\over j!}
 \sup_{c_j H^{-b_0}\le r\le C_j H^{-a_0}}
 {\mu([y-r,y+r])\over r}.                                             \tag{1}
\]
The constants \(C,C_1\) are independent of \(j\); the onset in \(H\), and \(c_j,C_j>0\), may depend on \(j\). In particular \(CjC_1^j/j!\to0\).

Here are the required constants from the cited many-prime estimate. For each tuple of overlapping smooth dyadic majorants at \(Q_i\), let \(Q=\min Q_i\). The total odds of each dyad are \(\le C_2/\log Q_i\); the same fixed bump shape gives \(C_2\) independent of \(j\). Normalize each to probability. The fine-hit kernel has supremum at most \(C_3 hQ\), uniformly in the translation. One may take \(C_3\) independent of \(j\) once \(H\) is sufficiently large for this fixed \(j\): the model density is obtained using the bounded rescaled limiting density of one minimum dyad, convolved with \(j-1\) probability laws, followed by a fixed smooth majorant of the fine interval. The Fourier approximation error tends to zero for every sufficiently large fixed \(j\). These facts are proved in high-factorial-all-cutoff-tangents.md; repeated indices in the enlarged independent sum need no individual treatment. For a hit the residual ordinate must be within \(C_4 j/Q\) of \(y\), by positivity and the support of every designated jump. Consequently this dyad's integrated bound is \(C_3 C_4 j h\) times the corresponding coarse maximal density and \(\prod_i(C_2/\log Q_i)\). As \(\sum_i1/\log(2^i)\) over this band is bounded by a constant depending only on the band, summation and division by \(j!\) give (1).

Partition the full band into \(m\) narrow exponent intervals and handle endpoints with fixed disjoint conventions. A count at least \(K=mj\) implies that at least one narrow interval has count at least \(j\). Take \(j\) so large that twice the sum of their coefficients in (1) is less than a fixed \(\rho<1\). The same choice works for a fixed finite collection by summing over all its narrow subintervals and choosing the corresponding thresholds. For the full symmetric bin at dyadic level \(n\), write \(D_n=\mu(E_{h_n})/h_n\) and \(L_n=\lambda_n(E_{h_n})/h_n\). Use monotonicity to majorize each coarse density by twice a dyadic one. Then for all sufficiently large \(n\),
\[
 D_n\le L_n+\rho\max_{an-O_j(1)\le l\le bn+O_j(1)}D_l.               \tag{2}
\]
The maximum uses earlier indices since \(b<1\), and its lower endpoint tends to infinity since \(a>0\). If \(L_n\) is bounded, induction gives bounded \(D_n\); the converse is domination. If \(L_n\to0\), boundedness and (2) give \(\limsup D_n\le\rho\limsup D_n\), hence \(D_n\to0\). For a positive measure, vanishing normalized symmetric dyadic mass is equivalent to zero ordinary derivative. This proves 1 and 2.

## Localizing the high-count approximation

Choose \(b<\beta<1\), \(W=H^\beta\); enlarge \(K\) as necessary. The previous paper gives arbitrarily strong polynomial suppression of the Fourier transform of \(\nu_H=\mu-\lambda_H\) on \(W\le|\tau|\le H^6\) by increasing \(K\). For a union of bands use the disjoint first-high-band decomposition. Let \(g=\nu_H*\rho_{H^{-3}}\) be the positive fine smoothing used there. Choose a Schwartz kernel \(J\) whose transform is one on \([-1,1]\) and supported on \([-2,2]\), and put \(J_W(z)=WJ(Wz)\). For \(l=0,1\),
\[
   g^{(l)}=(\nu_H*\rho_{H^{-3}})*J_W^{(l)}+O(H^{-2})
\]
uniformly by Fourier inversion and the same high-frequency bounds; no sign assumption on \(J\) is needed. At a point \(y\) where \(\mu([y-r,y+r])\ll_y r\), use \(\nu_H\le\mu\) inside the absolute convolution and sum the Schwartz tails on dyadic annuli. Uniformly for \(|z-y|\le3h\),
\[
             |g(z)|\ll_y1,\qquad |g'(z)|\ll_y W.
\]
Indeed at radius \(2^l/W\ge1/W\) the available mass is \(O_y(2^l/W)\), also after translating by \(O(h+H^{-3})\); the Schwartz decay sums. The symmetric density bound for every radius follows from its dyadic version in 1. The sharp-interval sandwiches and mean value estimate now give
\[
 \sup_{|u|\le2}
 \left|h^{-1}\nu_H[y,y+uh]_{\rm or}-u\,h^{-1}\nu_H[y,y+h]_{\rm or}\right|
 \ll_y hW+O(H^{-2}).
\]
This is summable on dyadic scales for every \(b<\beta<1\). The telescoping and interval-shape argument in the companion proves 3, after applying 1 to bootstrap bounded full density from the low-count data. If no boundedness is known but \(y\) corresponds to a fixed nonattained rational ratio, the proved rational concentration estimate \(O(\sqrt r)\) in the same dyadic summation gives \(|g(z)|\ll_y W^{1/2}\), \(|g'(z)|\ll_y W^{3/2}\). Thus the unconditional uniform-in-\(u\) fine shape error remains summably small at these fixed centres for every \(b<2/3\), with no bounded-density premise.

This reduction identifies an actual low-count upper bound that would suffice for zero derivative at a specified rational, and an exact criterion in the opposite direction. The available unconditional rational estimate is still above the required \(o(h)\) scale, and the criteria do not decide \(3/4\).
