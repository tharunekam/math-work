# Prescribed consecutive patterns with a polynomial asymptotic

Let \(h\ge2\), \(k=2h-1\). A set is \(B_h\) if equality of two \(h\)-term sums, allowing repetitions, determines their multisets of summands. There is an integer \(C=C(h)>0\) with the following property. For every nondecreasing \(G:\mathbb N\to[1,\infty)\) tending to infinity, there is an infinite \(B_h\) sequence \(b_1<b_2<\cdots\) with
\[
 b_n=Cn^k+O_h(n^{k-1}G(n)),\qquad b_n\sim Cn^k.
\]
Every nonempty finite \(B_h\) set \(S\subset\mathbb N\) with \(\min S=0\) occurs infinitely often as an entire consecutive block \(t+DS\). In the scaled coordinates \((b-t)/D\), the empty collars on both sides of these occurrences can tend to infinity. Outside a set of ranks of asymptotic density zero, \(b_n\) lies in its own bin \([Cn^k,C(n+1)^k)\). Thus the counting function satisfies \(B(X)\sim C^{-1/k}X^{1/k}\). For \(h=3\) this gives quintic growth.

## The filler estimate

Fix the bins \(I_i=[Ci^k,C(i+1)^k)\), with positive integer indices. Previous filler sites use at most one point in each earlier bin. If adding a candidate \(x\in I_n\) spoils the \(B_h\) property, remove common terms and arrange the surviving copies of \(x\) on the left. Then
\[
 d x=\sum_{\nu=1}^{s}\epsilon_\nu z_\nu,\quad
 1\le d\le h,\quad 0\le s\le k,\quad\epsilon_\nu\in\{-1,1\}.
\]
The old set is \(B_h\), ensuring a nontrivial collision uses \(x\). Distinct witnesses may determine the same candidate, which only improves the estimates.

For a witness using just filler sites, some positive summand is at least \(Cn^k/k\). Its bin index is at least \(n/(2k)\) for \(n\ge2k\). Designate this occurrence as a pivot and fix the signs and all other occurrences. The pivot then lies in one interval of length at most \(h|I_n|\), even if it occurs more than once in the witness (those other occurrences were fixed). For \(n\ge1\), \(|I_n|\le Ck(2n)^{k-1}\). Successive bin starts beyond \(n/(2k)\) are spaced by at least \(Ck(n/(2k))^{k-1}\). Hence at most \(2+h(4k)^{k-1}\) eligible bins meet this interval. Each fixed pivot determines at most one integer \(x\). Summing over signs, positions and the at most \(k-1\) other sites bounds the number of pure-filler forbidden candidates by \(A_h n^{k-1}\), with \(A_h\) independent of \(C\). For \(1\le n<2k\), the direct bound \(O_h(n^k)\) is also \(O_h(n^{k-1})\). Fix an integer \(C>2A_h+2\).

## Place all pattern sites first

Choose a sequence \(S_j\) listing every normalized finite nonempty \(B_h\) stencil infinitely often, and let \(m_j=|S_j|\), \(M_j=\max S_j\), \(R_j=j\). Select successive integer dilations \(D_j\), starting-bin ranks \(N_j\) and translates \(t_j\). The whole group \(P_j=t_j+D_j S_j\), with empty collars of radius \(R_jD_j\), will be inside \(I_{N_j}\). Reserve the \(m_j\) bins beginning at \(N_j\), placing these \(m_j\) sites into the first bin and suppressing all other sites from all reserved bins.

Take \(D_j\) strictly greater than \(4h\max\bigcup_{i<j}P_i\) (zero if empty), increasing, and at least \(\exp[(j+\sum_{i\le j}m_i)^2]\). There is an additional fixed lower bound on \(D_1\) specified below. With this \(D_j\) fixed, choose \(N_j\) after every earlier reserved bin, so large that
\[
 G(N_j)\ge m_j,\qquad \sqrt{N_j}\ge m_j,\qquad
 N_j\ge 2^j\sum_{i\le j}m_i .
\]
The bin width tends to infinity, so one can also put the whole pattern with both collars in \(I_{N_j}\) and arrange \(t_j>4hD_j(M_j+1)\). Both choices remain available however large the fixed lower bound on \(D_1\).

In any reduced equality of sums on the skeleton \(P=\bigcup P_j\), consider its largest participating block \(j\). If the two multiplicities from this block differ, its signed contribution has magnitude at least \(t_j-2hD_jM_j>D_j\). If they agree, the signed contribution is either of magnitude at least \(D_j\), or is zero with exactly the same multisets by \(B_h\) of \(S_j\) (pad both sides to \(h\) if needed). The latter option cannot occur in a reduced equality. All earlier contributions together have magnitude \(<D_j/2\). This proves \(B_h\) of the planted skeleton.

## Fill the unreserved bins

Start with the entire skeleton, including its future sites. Visit the unreserved bins in increasing order and insert their least legal candidate. Let \(X=C(n+1)^k\). If a candidate in \(I_n\) has a reduced mixed witness, its largest participating skeleton block \(j\) contributes at least \(D_j\) by the same argument. The other skeleton terms contribute less than \(D_j/2\), and all non-skeleton terms together, including copies of the candidate, contribute at most \(2hX\). Hence \(D_j\le4hX\). Across **all** eligible blocks the available skeleton sites number at most \(s(n)=\sqrt{\log(4hC(n+1)^k)}\), regardless of the physical sizes of their translates.

Set \(\delta=1/[2(k-1)]\). If some filler occurrence in the witness has index at least \(n^{1-\delta}\), fix it as pivot. Among the other occurrences is at least one pattern site. Up to constants depending on \(h\), these choices number at most \(s(n)(n+s(n)+1)^{k-2}\). As above, the pivot is in an interval of length at most \(h|I_n|\). The lower bound on its bin index implies this interval meets \(O_h(n^{\delta(k-1)})\) eligible bins. The total is \(O_h(s(n)(n+s(n)+1)^{k-2}\sqrt n)=o(n^{k-1})\).

If there is no such filler occurrence, at most \(O(n^{1-\delta})\) fillers and \(s(n)\) pattern sites are available. For \(j\ge1\) pattern occurrences and \(\ell\) filler occurrences, with \(j+\ell\le k\), this contributes \(O_h(s(n)^j(n^{1-\delta}+1)^\ell)\). Summing over this finite list is again \(o(n^{k-1})\). All bounds depend only on \(h\) after choosing \(C\). Pick \(n_0(h)\) so the mixed count is at most \(A_h n^{k-1}\) thereafter and take the promised \(D_1>4hC(n_0+1)^k\). No mixed witness is possible for smaller \(n\). The bin has at least \(C n^{k-1}\) integer candidates, which strictly exceeds the total forbidden. This defines the sequence, whose union is \(B_h\) since every collision has finite support.

Exactly \(m_j\) ranks are contributed by \(m_j\) reserved bins, restoring the rank-bin alignment after every group. In a group, \(N_j\le n<N_j+m_j\) and \(b_n\in I_{N_j}\), so \(|b_n-Cn^k|=O_h(n^{k-1}\min(G(n),\sqrt n))\). In all other ranks the error is \(O_h(n^{k-1})\). The selection bound on \(N_j\) implies zero density of reserved ranks, including for cutoffs inside a group. The collars were reserved as part of the first bin. This proves all conclusions. The argument is constructive relative to the inputs \(G\) and the enumerated stencils, using the dilation bound to inspect only finitely many future pattern blocks at each filler step.

## Sharpness of the allowed divergent factor for arbitrary consecutive patterns

For any \(C>0\) and \(k>1\), a sequence satisfying \(b_n=Cn^k+O(n^{k-1})\) cannot contain arbitrarily late consecutive homothetic copies of every finite \(B_h\) stencil. Indeed, write the absolute error bound as \(E n^{k-1}\). For fixed \(j\) and \(n\to\infty\),
\[
 \frac{b_{n+j}-b_n}{Ckn^{k-1}}=j+e_{j,n},
 \qquad \limsup_{n\to\infty}|e_{j,n}|\le 2E/(Ck),
\]
uniformly in the choice of the fixed index \(j\) as a bound on the limsup. For a large fixed \(m\), choose the normalized translate of \(1,L,\ldots,L^{m-1}\), with integer \(L>h\). This is \(B_h\) by digit uniqueness. Its next-to-last position divided by its last position after normalization is \((L^{m-2}-1)/(L^{m-1}-1)\le 1/L\). Along arbitrarily late consecutive copies, the ratio would be at least \((m-2-H)/(m-1+H)\) in the limit, with \(H=2E/(Ck)\). This exceeds \(1/L\) for large \(m\). Arbitrarily slowly divergent error allowances in the construction cannot therefore be replaced by a fixed constant while retaining universal consecutive patterns.

The rank-growth statements here have elementary proofs. No Lean kernel check of those infinite statements is asserted.

The finite companion `polynomial_bins_demo.js` tests the first 120 quintic bins using three reserved patterns and the numerical coefficient 1. Independent integer enumeration finds all 295,240 triple sums distinct. Two attempted filler values were rejected. This example tests the construction on this finite input, and does not assert an all-rank coefficient of 1.

Even a periodic integer correction cannot make the exact monomial \(n^5\) into an all-rank \(B_3\) row. The equality \(13^5+51^5+64^5=18^5+44^5+66^5=1419138368\) persists after multiplying all six indices by a common period, at which the corrections agree. The same holds for eventually periodic corrections by taking arbitrarily large period multiples. This observation only covers the indicated kind of correction.
