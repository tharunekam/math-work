# Simultaneous exact endpoint at every supermodulus, and stable alternatives

For an ordinary integer \(B_3\) row of diameter \(X\), write \(V(Q)\) for the number of vertices in nonsingleton residue fibres modulo \(Q\), and \(H=\lfloor X/M\rfloor\) for a given anchor \(M\). The exact inequality of *SharpDoubleFibreSpectra.md* gives
\[
       V(dM)\le U_d:=2\Big\lceil \lfloor H/d\rfloor/2\Big\rceil
       \qquad(d\ge1).
\]
There is one row that attains every one of these bounds simultaneously for each \(H\ge1\) and every prescribed \(M\ge C H^2\). Use the spectrum \(J=(H/2,H]\cap\mathbb Z\) in the quartic integer realization. The row has diameter exactly \(MH\), and all its fibres modulo \(M\) are different doubles. No vertices in different such fibres can collide at \(dM\). The fibre with quotient gap \(g\in J\) persists precisely when \(d\mid g\), giving
\[
 V(dM)=2\left(\lfloor H/d\rfloor-\lfloor H/(2d)\rfloor\right)=U_d .
\]

Conversely, equality for every \(d\) forces the double spectrum to be \(J\). Equality at \(d=1\) already rules out fibres of size greater than two. If \(D\) consists of the true double gaps, then \(V(dM)/2=|D\cap d\mathbb Z|\). Descending induction from \(H\) determines membership of \(g\) by subtracting from \(V(gM)/2\) the already known memberships of \(2g,3g,\ldots\). Thus \(D=J\). More generally a finite nonnegative vector \(v_1,\ldots,v_H\) occurs as the half-count vector at every supermodulus of a row having only single and double anchor fibres, with all quotient gaps \(\le H\) and a sufficiently large prescribed anchor, if and only if its descending divisor inverse is binary with sum-free support. Necessity follows from actual edges; sufficiency uses the diameter-optimal realization (a singleton covers the empty spectrum). A row with its largest gap quotient below \(H\) may have diameter below \(MH\).

The final level really can be required for exact rigidity. Take \(H=2^a\), \(a\ge1\), \(k=H/2\), and \(D=\{k,\ldots,2k-1\}\). This set is sum-free and differs from \(J\) only at \(k\) and \(H\). For every \(d<H\), \(d\mid H\) if and only if \(d\mid k\); hence the two divisibility vectors agree throughout the first \(H-1\) places but differ at \(H\). This works even with the same actual \(\lfloor X/M\rfloor=H\) and at cubic physical size. Use the quartic row on parameters \(\pm D\) and add the one positive parameter \(w=H+2\), taking \(p>3(H+2)\) and \(M\ge C H^2\). Every zero-first-sum parameter triple in the enlarged set must contain \(w\), since the original symmetric sum-free parameter set had no zero-sum triple. Any two such field triples with equal first and second moments share \(w\); cancelling it recovers the two remaining entries from their sum and sum of squares. This also covers repeated instances of \(w\). The nonzero-first-sum triples retain quartic uniqueness. The square digit of \(w\) differs from that of every old absolute parameter, so its site is a singleton in the anchor modulus and every supermodulus. The new extreme parameters are \(H+2\) and \(-(H-1)\), a separation of \(2H+1\). Their doubled lower strings are individually less than \(M/3\), giving \(X/M=H+1/2+\epsilon\) with \(|\epsilon|<1/6\). Thus the two rows have the same actual scaled diameter and agree at every level below \(H\), even for \(M\asymp H^2\).

## Quantitative stability at all supermoduli

Put \(E=U_1-V(M)\). Suppose \(\lceil H/2\rceil-2E>2H/5+1\), which holds for \(E<H/20-1\). There are at most \(3E\) vertices in anchor fibres having size at least three. Indeed the exact cut bound gives
\[
 \sum_{r:s_r\ge2}\big(2\lfloor s_r^2/4\rfloor-s_r\big)\le E .
\]
For \(s\ge3\) the summand is at least \(s/3\). The true double fibres therefore have a sum-free gap set \(D\) with \(|D|\ge\lceil H/2\rceil-2E\).

The large sum-free set theorem gives either \(D\) is all odd, or \(\min D\ge|D|\). In the first case at most \(2E\) odd values from \([1,H]\) are missing. For every odd \(d\), this gives \(U_d-4E\le V(dM)\le U_d\), and for every even \(d\) one has \(V(dM)\le3E\) because only vertices from the larger anchor fibres can persist. In the second case at most \(2E+1\) elements of \(D\) are below or equal to \(H/2\). Thus at most \(4E+1\) members of the upper-half spectrum \(J\) are missing, giving, at once for every \(d\),
\[
 U_d-(8E+2)\le V(dM)\le U_d .
\]
In particular \(V(2M)>3E\) forces this second conclusion. The cited structural input is Theorem 1.1 of Deshouillers, Freiman, Sós and Temkin, *On the structure of sum-free sets, 2*, Astérisque 258 (1999), pp. 149–161.

https://www.numdam.org/item/AST_1999__258__149_0.pdf

## Classification when the base endpoint is attained

For even \(H\ge10\) and \(E=0\) the only possibilities for \(D\) are all odd values in \([1,H]\), the upper half \(J\), and \(\{H/2,\ldots,H-1\}\). Indeed \(|D|=H/2>0.4H+0.8\) so Theorem 1.1 of the cited paper applies. In the non-odd case \(\min D\ge H/2\). If \(H/2\) is used, sum-freeness excludes \(H\), forcing the third interval; otherwise the whole upper interval is forced. If the physical diameter is exactly \(X=MH\), the two extreme row sites give the even quotient gap \(H\). Only \(J\) remains. Thus a single anchor-level equality implies equality at every \(dM\) under this exact-diameter hypothesis. For odd \(H\ge5\), \(|D|=(H+1)/2>0.4H+0.8\) and the same theorem permits exactly all odds or \(J\), even without the exact-diameter hypothesis. These alternatives have \(V(2M)=0\) and \(V(2M)>0\), respectively.
