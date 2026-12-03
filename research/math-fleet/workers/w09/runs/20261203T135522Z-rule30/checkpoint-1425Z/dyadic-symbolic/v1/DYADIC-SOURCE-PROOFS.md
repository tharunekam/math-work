# Dyadic dilation and horizontal-pair sources in the single-seed Rule 30 evolution

Research checkpoint, 3 December 2026. These are ordinary mathematical derivations. The full single-seed center nonperiodicity problem is open here. No Lean build or submission is part of this checkpoint.

## Definitions and established identities

Let \(x(t,p)\) denote Rule 30 from \(x(0,p)=[p=0]\), let \(c(t)=x(t,0)\), and let \(b(t,p)=x(t,p)x(t,p+1)\). Work over \(\mathbf F_2\). Write \(S\) for Rule 150, \(A(z)=1+z+z^2\), and
\[
K_n(p)=[z^{n+p}]A(z)^n,\qquad E(s,L)=\sum_{i=0}^{L-1}\sum_{p\in\mathbb Z} K_{L-1-i}(p)b(s+i,p).
\]
The Laurent symbol of \(S\) is \(z^{-1}A(z)\), whose coefficients are symmetric. The recurrence \(x(t+1)=Sx(t)+b(t)\) yields \(c(s+L)=(S^Lx(s))(0)+E(s,L)\) by iteration. This Duhamel identity and its dyadic three-point specializations are established sponsor-kit results. The single seed also gives \(x(t,p)=0\) for \(|p|>t\).

The right diagonal \(R_j(t)=x(t,t-j)\) has period \(2^j\) from age zero. The left diagonal \(D_j(t)=x(t,j-t)\) has period \(2^j\) from age \(2^j-1\). The cited kit results prove these bounds for the genuine evolution.

## Adjacent powers of two

For \(H=2^k\) and \(s=H+r\), Frobenius gives
\[
c(2H+r)+c(H+r)=D_r(s)+R_r(s)+E(s,H).
\]
Simultaneously for \(0\le r\le k\), the first two terms on the right equal \(D_r(2^r+r)\) and \(c(r)\), respectively. Indeed the times in each comparison differ by a multiple of the corresponding diagonal period and both left times exceed its onset.

At \(r=1,4\), both boundary sums vanish already for \(k\ge3\). The left recurrence \(D_{j+2}(t+1)=D_j(t)+(D_{j+1}(t)\lor D_{j+2}(t))\) gives \(D_1=1\) from age one, \(D_2=0\) from age two, \(D_3(t)=t\bmod2\) from age two, and \(D_4=1\) from age four. On the right, \(R_1(t)=R_2(t)=t\bmod2\), \(R_3(t)=\lfloor t/2\rfloor\bmod2\), and the recurrence for \(R_4\) accumulates the repeating OR sequence \(0,1,1,1\). Thus \(R_4(4+8n)=1\). For \(M_k=c(2^k+1)+c(2^k+4)\) this proves
\[
M_{k+1}+M_k=E(H+1,H)+E(H+4,H)\qquad(k\ge3).
\]
The intervening sources remain essential. The separate exact-computation track found a cycle proof that at \(r=18\) the two boundary terms differ for all sufficiently large \(k\). It also refuted a center-only update on the four original split bits.

## Arbitrary dilation and the two parity factors

For \(m\ge1\), let \(u_m=\sum_{p<0} K_m(p)\) and \(v_m=K_m(1)\), with sums in \(\mathbf F_2\). Then
\[
K_m(0)=1,\qquad u_m=\operatorname{popcount}(m)\bmod2,\qquad v_m=\nu_2(m+1)\bmod2.
\]
Here \(K_m(0)=1\) follows by induction from left-right symmetry. Frobenius gives \(u_{2n}=u_n\) and \(v_{2n}=0\). In \((z^{-1}+1+z)K_n(z^2)\), every negative-displacement coefficient of \(K_n\) contributes three copies to the negative half and the central coefficient contributes once. Hence \(u_{2n+1}=u_n+1\). For the nearest coefficient, \(v_{2n+1}=K_n(0)+K_n(1)=1+v_n\). Both claimed digit formulas follow, including \(m=0\) when needed for induction.

Let \(H=2^k\), \(0\le r<H\), \(s=H+r\), and \(L=mH\). Since \(S^{mH}\) is \(S^m\) dilated by \(H\), its only possibly active sites on row \(s<2H\) are \(-H,0,H\). The exact bridge is
\[
c((m+1)H+r)+c(H+r)=v_m\bigl(D_r(s)+R_r(s)\bigr)+E(s,mH).                   \tag{1}
\]
For \(m=4^a-1,\ a\ge1\), both \(v_m\) and \(u_m\) vanish, because \(m\) has \(2a\) trailing ones. This proves a pure-source identity on the whole offset block. For every \(P=2^e q>0\), \(q\) odd, some \(a\ge1\) satisfies \(q\mid4^a-1\); when \(k\ge e\), \(P\mid mH\). Therefore a center eventually periodic with period \(P\) has zero right side of (1) at every sufficiently late block for such \(m\).

To prove the full prize statement it suffices to exhibit an odd value of the pure-source parity for every \(a\) on arbitrarily large scales. The implication goes in this direction only. For example, take the generic sequence \(f(n)=\nu_2(n)\bmod2\) for \(n>0\), with arbitrary \(f(0)\). For each \(P\), taking \(n\) with \(\nu_2(n)=\nu_2(P)+1\) gives arbitrarily late mismatches at shift \(P\). Yet \(f((m+1)H+r)=f(H+r)\) for every \(H=2^k,\ 0\le r<H\) and every \(m\) with \(v_m=0\). If \(r>0\) both valuations equal \(\nu_2(r)\). If \(r=0\), their difference is \(\nu_2(m+1)\). This counterexample concerns the logical strength of the test across sequences.

## Source cancellation on edge diagonals

Take \(m\ge2\), \(d\ge0\), \(Q=2^{d+1}\mid H\). At each depth \(j\le d\) consider separately the source \(p=-t+j\) and the source \(p=t-j\). Their pair amplitudes \(f(t)\) are \(D_j(t)D_{j+1}(t)\) and \(R_j(t)R_{j-1}(t)\), respectively, with the right source at \(j=0\) identically zero. Both amplitudes are \(Q\)-periodic at \(t\ge H\). Also \(s\ge H>j\).

For the contribution from a single active phase \(i=b\bmod Q,\ 0\le b<Q\), write \(N=L/Q\). Symmetry of \(K\) lets us extract degree \(L-1-s+j-2i\). The contribution is
\[
[z^{L-1-s+j-2b}]\sum_{n=0}^{N-1}z^{2Qn} A^{L-1-b-Qn}
=[z^{L-1-s+j-2b}] A^{Q-1-b}(A^L+z^{2L})/(1+z^Q).
\]
The finite geometric identity uses \(A^Q+z^{2Q}=1+z^Q\). The \(z^{2L}\) term cannot contribute at the indicated degree. For an exponent \(w\) of \(A^{Q-1-b}\), set
\[
J=(m-1)H-r-1+j-2b-w,\qquad 0\le 2b+w\le 2Q-2.
\]
The remaining coefficient \([z^J]A^L/(1+z^Q)\) vanishes if \(J<0\) or \(Q\nmid J\). Otherwise it is the sum of the coefficients of \(A^m\) through degree \(\lfloor J/H\rfloor\). This uses \(A^L=A(z^H)^m\) and \(Q\mid H\).

**Interior offset interval.** If \(d\le r\le H-2Q+1\), then \((m-2)H\le J<(m-1)H\), so the prefix parity is
\[
\sum_{v=0}^{m-2}[z^v]A^m=u_m+v_m.
\]
The divisibility \(Q\mid J\), the small polynomial, and the active phases are independent of \(m\). Since \(u_2+v_2=1\), every single diagonal contributes \(G_j(m)=(u_m+v_m)G_j(2)\) for the same \(H,r\) and side. In particular \(u_m=v_m=0\) makes every diagonal cancel separately. Taking \(d=k-3\), \(k\ge3\), gives this cancellation for \(k-3\le r\le H/2+1,\ r<H\).

**Entire offset block.** Suppose \(4\mid m\) and \(u_m=0\). If \(d\le k-1\), then \(Q\le H\) and \(j<H\). For every \(0\le r<H\), the above bounds give
\[
(m-4)H\le J<mH.
\]
The prefix cutoff is one of \(m-4,m-3,m-2,m-1\), whenever \(J\ge0\). Since \(4\mid m\), the coefficients of \(A^m\) at the degrees \(m-1,m-2,m-3\) vanish by Frobenius. The four prefix parities therefore equal \(u_m=0\). Thus every one of the first \(k\) source diagonals from either edge cancels on the entire \(H\)-wide block. Equation (1) also loses both outer terms because \(v_m=0\).

For arbitrary \(P=2^e q,\ q\) odd, take \(b\) to be the binary length of \(q\) and \(m=4q(2^b+1)\). The two shifted copies of \(q\) in the product are disjoint, so \(4\mid m\) and \(u_m=0\). Then \(P\mid mH\) for \(k\ge e\), and the full-block formula reads
\[
c((m+1)H+r)+c(H+r)
=\sum_{\substack{s\le t<s+mH\\\text{pair at depth at least }k\text{ from both edges}}}
K_{s+mH-1-t}(p)b(t,p).
\]
The sum ranges over positions \(p\) whose displacements from the moving sites \(-t\) and \(t\) both exceed \(k-1\), inside the active row. A nonzero value on arbitrarily late blocks for the chosen \(m\) for each \(q\) would rule out every positive period. No lower bound on this residual parity is proved.

The size \(m=O(q^2)\) is comparable with a worst-case obstruction for the even-popcount requirement. For \(q=2^b-1\) with \(b\) odd, each \(jq\), \(1\le j\le2^b\), has exactly \(b\) one-bits since \(jq=(j-1)2^b+(2^b-j)\). The two \(b\)-bit blocks complement each other. The next multiple \((2^b+1)q=2^{2b}-1\) has even weight and \(v_m=0\). It meets the two-parity requirement; the stronger sufficient condition \(4\mid m\) for the full block is separate.

## A sparsity filter inside the expanding row

At final age \(U=s+L\), the kernel for a pair on either line \(p=\pm(t-j)\) can be written
\[
K_{U-1-t}(p)=[z^{U-1-j}]A^{U-1-t}.
\]
Suppose \(0\le j<U\), and set \(v=\nu_2(U-j)\). An odd coefficient index in \(A^{2n}\) gives zero, while \([z^{2h+1}]A^{2n+1}=[z^h]A^n\). Applying this identity to the \(v\) trailing one-bits of \(U-1-j\), the weight vanishes unless \(t=U\bmod 2^v\), and otherwise it equals
\[
[z^{(U-j)/2^v-1}]A^{(U-t)/2^v-1}.
\]
Consequently for \(U=4^aH+r,\ j=r\), every source event on that depth has zero weight throughout the whole slab \(H+r\le t<U\). At \(j=r+nH<U\) it can only contribute when \(t=hH+r\). This conclusion holds at macroscopic depth too. Depths with \(U-j\) odd are unrestricted by this filter.

## Provenance and scope

- [Molina and collaborators, Rule30DyadicDefectParity at the audited pin](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30DyadicDefectParity.lean) proves the Duhamel and dyadic jump laws, the Rule 150 mask at a power of two minus one, and necessary defect constraints under assumed periodicity.
- [Molina and collaborators, Rule30SameAgeLucasCarry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean) gives the original fixed-age split for offsets \(1,4\). Its fixed-scale band recurrence does not imply the cross-scale equation above.
- [Rule30Diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean) and [Rule30AgedLeftDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8cac34ceb391a6a1e7fa99f845898c2913b3/lean/Ruliology/CellularAutomata/Rule30AgedLeftDiagonals.lean) supply the moving-diagonal clocks and left onset.
- [Lowry and OpenAI Codex, kit PR 23](https://github.com/WolframInstitute/Rule30PrizeKit/pull/23) uses the Rule 90 decomposition into black-to-white run-boundary sources from age zero. For a center bit at age \(2H-1\), its shallow right sources contribute exactly one event at time \(H-1\), leaving an unrestricted deeper remainder. The present derivation likewise splits a Duhamel sum by moving depth. It uses Rule 150 horizontal \(11\) sources, a later restart, two edges and an interval of offsets where entire individual source parities vanish. No external priority claim is made.
- The local exact-computation track supplied the general multiplier parity classification, the full-block strengthening, the quadratic lower-bound example, the valuation-sequence counterexample, and the independent finite checks. The symbolic track supplied the restarted bridge, the fixed-phase coefficient derivation, the depth filter and the initial \(4^a\) cancellation. Both checked the combined arguments mathematically. Exact finite inputs and outputs belong to the separate exact-computation checkpoint.

The central missing result is that some actual-seed interior parity is odd arbitrarily late for each requisite multiplier. The fresh-slab parity is not determined by the proven clocks, and the known linear algebra expresses the trace difference without forcing it. This checkpoint supplies no positive exclusion for a fixed period at unrestricted onset.
