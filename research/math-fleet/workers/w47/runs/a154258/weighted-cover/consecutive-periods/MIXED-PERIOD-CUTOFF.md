# A necessary mixed Fibonacci period in every two–three-smooth cover

Let \(T_p\) be the full Fibonacci state period modulo an odd prime, and let \(d_p=T_p/\gcd(T_p,6)\). On either admissible parity grid, any finite cover by primes with \(d_p\) supported on \(2,3\) must contain a prime of true period
\[
  T_p=2^a3^b,\qquad a,b\ge2,\qquad T_p\le13\,759\,414\,272.
\]
There are exactly 280 integers of this form below or at the cutoff. If all these periods are absent, every simultaneous assignment of forbidden residues leaves a surviving conditional fraction exceeding \(0.00002430\). There is no restriction on the number of primes or the largest period. The shift is \(F_s+F_t^2\), and the indices used in the proof are both even. The four eligible mod-six cells for each input parity are those in the normalized-dyadic certificate.

## Sharpening the pure towers

Use the complete primitive group archive at W47 commit 8ceda83b5e93ec208338beaac9da4fb12f896bd8. For every recognized prime with \(T_p\mid 1536\), simultaneously compute the residue of the shift on all \(512^2=262144\) eligible cells in one period for each parity. There are 21 recognized primes. After fixing forbidden residues of the first five primes \(3,7,23,47,769\), the sum of the individual maximum deletion counts for the remaining primes is an upper bound for their total deletion. During the search the same bound prunes a node only if its complement is already at least the current minimum. The first admissible fraction then has at least 67552 survivors; the second has at least 67600. Only recognized primes participate in this calculation. Each still-unfactored characteristic in the primitive block for \(1536\) keeps its previous upper charge.

For all six larger recognized primes from the previous finite-layer calculation, explicitly count every pair in the corresponding full-period phase grid. The peak multiplicities, listed for even and odd inputs, are:

| True period | Prime | Grid size | Peak multiplicities |
| ---: | ---: | ---: | ---: |
| 1024 | 34303 | \(1024^2\) | 224, 224 |
| 2048 | 21503 | \(2048^2\) | 544, 544 |
| 6144 | 12289 | \(2048^2\) | 528, 560 |
| 6144 | 36922367 | \(2048^2\) | 32, 24 |
| 12288 | 6143 | \(4096^2\) | 3120, 3088 |
| 12288 | 19243009 | \(4096^2\) | 40, 40 |

Replace the old bottom 1112/4096 and its separate recognized-prime charges by the joint computation, then replace the six larger charges by these exact maxima. The unchanged unfactored, intermediate and infinite-tail estimates are proved in NORMALIZED-DYADIC-COVER.md. The two resulting uniform lower bounds for all normalized powers of two are
\[
 A_0=\frac{47276155275429431}{2^{60}},\qquad A_1=\frac{47482863461451319}{2^{60}}.
\]

For all normalized powers of three the nine separate mod-three cells on the even-index variables each have uniform lower survival \(B=959971429/6198845922\). This is the independent ternary-tower result on W47 at 010f8242801b5f9d1f92c285a461dcf236352490. The normalized-dyadic family uses only dyadic phase data and one ternary digit, and the pure ternary family only uses ternary data on the even-index variables. The remaining coordinates are independent conditional on the shared ternary-digit pair. Thus the union of both pure families leaves a proportion at least \(A_0 B>0.00635023\) on each admissible parity grid. The four-cell dyadic result need not hold cell by cell.

## Counts of primitive mixed characteristics

All remaining true periods have \(D=2^a3^b\) with \(a,b\ge2\). Put \(u=D/12\), and denote by \(\alpha,\beta=-1/\alpha\) the characteristic roots. The degenerate primes \(2,5\) and the characteristic \(3\) have no such true period. Because \(4\mid D\), \(\alpha\) has order \(D\): its order otherwise lacks a factor of 4, or the order of \(-1/\alpha\) is already the same number divisible by 4. Thus \(\alpha^{D/2}=-1\). If \(a=2\), then \(u\) is odd, hence \(p\mid F_{3u}\) while \(p\nmid F_u\), since \(p\mid F_u\) would give \(\alpha^{4u}=1\). The identity \(F_{3u}=F_u(L_u^2-(-1)^u)\) puts \(p\) in \(L_u^2+1\). If \(a\ge3\), then \(u\) is even, \(p\mid L_{3u}\) and \(p\nmid L_u\) by the same order argument. The identity \(L_{3u}=L_u(L_u^2-3)\) puts the prime in \(L_u^2-3\).

In either case the product of all distinct true-period-\(D\) characteristics is at most \(L_u^2+3<8\phi^{2u}\). Its base-two logarithm is below \(3+7D/60\), using \(\phi^{10}<2^7\). Each characteristic is congruent to \(1\) modulo \(D\) in the split case, or \(D/2-1\) modulo \(D\) in the nonsplit case \(\alpha^{p+1}=-1\). The \(i\)-th prime is therefore at least \(iD/2-1\ge iD/4\). For \(K\) such primes their product is at least \((D/4)^K K!\). Since \(K!\ge(K/e)^K\), any positive \(K\) satisfies
\[
 K\big(\lfloor\log_2D\rfloor+\lfloor\log_2K\rfloor-4\big)\le3+7D/60.
\]
We take the largest integer satisfying this inequality on every tested high layer.

## The total forbidden mass above the cutoff

Set \(H=D/2\). The unconditioned even-even Corvaja–Zannier bound per prime is \(\max(3\sqrt[3]{128} H^{-4/3},48/p)\), as proved for arbitrary even \(H\) in the accompanying no-multiplicative-component certificate. Passing to the four admissible cells out of nine costs a factor at most \(9/4\). Charge every prime \(86D^{-4/3}\), since \(86^3>629856\). For \(p<8H^{4/3}\) also charge \(108/p\). For larger \(p\) the geometric charge already dominates the characteristic-dependent term.

At most \(9H^{1/3}\) members of the two allowable progressions occur before \(8H^{4/3}\). By the \(iD/4\) bound and the harmonic-sum integral estimate, their reciprocal charge together is at most \(432(4+(\lfloor\log_2 D\rfloor+1)/3)/D\). Thus the following is a rigorous bound for the mass of every exact high mixed layer:
\[
 \frac{86K}{D\lfloor\sqrt[3]{D}\rfloor}
 +\frac{144(13+\lfloor\log_2 D\rfloor)}{D}.
\]
Every term is rounded up to units of \(2^{-96}\). The replay enumerates all 21021 pairs with \(2\le a\le180,\ 2\le b\le120,\ D>13\,759\,414\,272\). Beyond this finite rectangle the unrounded layer bound \(86K D^{-4/3}+144(13+\lfloor\log_2D\rfloor)/D\) is at most \(600D^{-1/3}\) (already so at \(D\ge2^{36}\)). There \(K\le D\). The two geometric sums beyond \(a=180\) and \(b=120\) cost at most \(24000/2^{60}\), using \(2^{-1/3}<4/5,\ 3^{-1/3}<3/4,\ 3^{40}>2^{60}\).

The combined upper charge is \(501191816471408692217390866/2^{96}<0.00632594\). It is smaller than \(A_0B\). The complete integer replay and its exact difference are in mixed-period-cutoff.mjs and mixed-period-cutoff.json. The surviving fraction on the finite periodic grid also gives positive Haar measure for arbitrary infinite assignments in the compatible profinite index space by continuity from above.
