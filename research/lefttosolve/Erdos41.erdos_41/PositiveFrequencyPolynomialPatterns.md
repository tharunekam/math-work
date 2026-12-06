# Positive-density recurrence of every finite pattern in a polynomially regular B_h sequence

Fix \(h\ge2\) and put \(k=2h-1\). There is \(\Gamma_h>0\) such that for any nondecreasing \(G(n)\ge1\) tending to infinity, there exists an infinite \(B_h\) sequence \(b_1<b_2<\cdots\) with
\[
 b_n=\Gamma_h n^k+O_h\!\left(n^{k-1}\min(G(n),\sqrt n)\right),\qquad
 b_{n+1}-b_n\gg_h n^{k-1}.
\]
For every finite nonempty \(B_h\) stencil \(0\in S\subset\mathbb N\) and integer \(R\ge1\), there is a set of starting ranks of **positive natural density** at which the next \(|S|\) terms are exactly \(t+DS\), with empty collars of length \(RD\) on both sides. At these occurrences \(c_h n^{k-1}\le D\le C_{h,S,R}n^{k-1}\). The assertion of natural density concerns the distinguished planted occurrences, a subset of all matching occurrences.

The exponent is quintic for \(B_3\). The argument uses Szemerédi's theorem for the positive frequency assertion. The separate sparse construction in UniversalPolynomialBinSequence.md uses only elementary counting and proves impossibility of a bounded second-order error allowance for universal consecutive patterns.

## Extension on one cell

Fix a real \(C\ge C_0(h)\), and call \(\rho(x)=(x/C)^{1/k}\) the root coordinate. Previous sites lie below root coordinate \(u\) and have pairwise root-coordinate distances at least \(c=1/10\). Consequently there are \(O(u+1)\) earlier points. Among points having root coordinate at least \(v>0\), successive physical positions have spacing at least \(cCk v^{k-1}\). Both estimates are uniform in the history and in \(C\).

Take a nominal unit of length \(w=C u^{k-1}\). In a root cell \([u,u+L)\), for fixed \(L\ge4\) and all sufficiently large \(u\), choose an integer interval \(I\) in the middle of the physical cell with length \(W\ge w\). In the applications \(W\asymp_{h,L,R}w\) and all points in \(I\) have root coordinate at least \(u+c\) and at most \(u+L-c\).

For a single candidate \(x\in I\) to be illegal for the old \(B_h\) set, a reduced witness must satisfy \(d x=\sum_{\nu=1}^s \epsilon_\nu z_\nu\), where \(1\le d\le h,\ s\le k\), with all \(z_\nu\) old. One positive old occurrence is at least \(Cu^k/k\), hence has root coordinate \(\ge k^{-1/k}u\). After fixing the other occurrences (at most \(O_h(u^{k-1})\) choices), this pivot lies in an interval of length at most \(hW\). The spacing just proved gives \(O_h(1+W/w)\) choices. Signs, multiplicities and positions cost only a constant depending on \(h\). Each tuple determines at most one \(x\), hence the ratio of forbidden singleton sites to \(W\) is at most
\[
 K_h\,u^{k-1}(1+W/w)/W\le 2K_h/C.
\]
Fix \(C_0>8K_h\), increasing it for harmless rounding. At least half of \(I\) is individually legal. The constant is independent of \(L,S,R\).

Given \(S,R\), put \(M=\max(1,\max S)\). The finite Varnavides form of Szemerédi's theorem supplies \(\eta_M>0\) such that every half-dense subset of a sufficiently long interval of \(W\) integers contains at least \(\eta_M W^2\) positive-step progressions of length \(M+1\). Their starts and steps give that many candidate pairs \((t,D)\) with \(t+DS\subset I\) and all sites individually legal. Length two follows by counting pairs. Reference: T. Tao, *Compactness and Contradiction*, Theorem 4.3.9, https://terrytao.wordpress.com/wp-content/uploads/2011/06/blog-book.pdf ; the finite counting statement is also recorded in https://www.cs.umd.edu/~gasarch/TOPICS/vdw/othervdwbook.pdf .

Take \(I\) centered and of width comparable to \(C((u+L)^k-u^k)/(100(R+1))\), with rounding to integer endpoints. Its distance to either physical cell boundary is \(>2RW\). Choose the fixed integer cell length \(L=L(S,R)\) so large that \(W\ge w\) and
\[
 W\big(2+Ck(2u)^{k-1}\big)<\tfrac12\eta_M W^2
\]
for all sufficiently large \(u\). This is possible because \(W/w\) grows linearly with \(L\) up to factors depending on \(R,k\). Discard all progressions with \(D<Ck(2u)^{k-1}\); at least \(\eta_M W^2/2\) pairs survive. Within each candidate copy, distinct points have root-coordinate distance at least 1 for \(u\ge L\), by the derivative bound on the cell. The central placement and \(D\le W\) ensure both collars, and ensure distance at least \(c\) in root coordinates from each exterior cell. Constants and large-\(u\) cutoff may depend on the pattern.

It remains to remove collisions that use several new sites at once. In a fully cancelled witness, let \(r\) count the new occurrences, with repetitions on both sides counted before the subtraction of their signed contributions. The cases \(r=0\) and \(r=1\) have already been excluded. Thus \(r\ge2\), and there are \(s\le2h-r\le k-1\) old occurrences. For any pattern of labels and signs, the equation is
\[
 d t+e D=\sum_{\nu=1}^s\epsilon_\nu z_\nu .
\]
Here \(d,e\) are fixed integers and cannot both vanish: vanishing would give equal counts and equal stencil sums on the two new sides, hence matching new multisets by \(B_h\) of \(S\), contradicting cancellation. All possible values on the left lie in one interval of length \(O_{h,S}(W)\).

The number of old tuples whose signed sum is in this interval is \(o_{h,S,L,R}(u^{k-1})\), uniformly over histories satisfying the spacing condition. To see this, set \(\delta=1/[2(k-1)]\). Tuples using only sites of root coordinate at most \(u^{1-\delta}\) number \(O_h((1+u^{1-\delta})^{k-1})\). Otherwise designate a larger pivot, fix the other at most \(k-2\) sites, and apply the spacing estimate. The interval allows \(O_{h,S,L,R}(1+u^{\delta(k-1)})\) choices for that pivot. This gives \(O_{h,S,L,R}(u^{k-3/2})\) more tuples. The empty tuple fits the same bound. There are finitely many label/sign patterns for \(S\). Each fixed right side gives a nonzero linear equation in the \(O(W)\)-by-\(O(W)\) box of \((t,D)\), with at most \(O(W)\) solutions. Thus all these collisions spoil \(o(W^2)\) progressions, leaving a choice that preserves \(B_h\). No point of a subsequent cell enters the collars. All thresholds are uniform for \(C\) in any fixed compact subinterval of \([C_0,\infty)\).

For an ordinary cell of length \(L_0=4\), place a single legal site inside its central half in physical coordinates. Its interval has width at least \(w\) and the separation from either neighboring cell in root coordinates holds for sufficiently large \(u\). The singleton bound alone suffices.

## Schedule and rank error

List all pairs \((S_j,R_j)\) with \(j\ge1\). Write \(L_j\) for their cell lengths (enlarged to at least \(|S_j|\) and 4), \(m_j=|S_j|\), and \(m_0=1\). Start with an integer root-coordinate offset \(u_0=O_h(1)\) sufficient for ordinary cells. Number cells by \(i=1,2,\ldots\). Give cell \(i\) type \(j\) when \(v_2(i)=t_j\), and type 0 otherwise. Choose the strictly increasing integers \(t_j\) large enough for all these conditions:
* By \(i=2^{t_j}\) the nominal coordinate is beyond the extension threshold for type \(j\), uniformly over \(C\in[C_0,10^kC_0]\). Nominal coordinates are at least \(i\).
* \(L_j+m_j\le 2^{t_j/2-j-3}\).
* With \(H(n)=\min(G(n),\sqrt n)\), one has \(H(\lceil2^{t_j/2}\rceil)\ge \sum_{\ell\le j}(L_\ell+m_\ell)\).

A positive integer with valuation \(t_j\) has natural frequency \(p_j=2^{-t_j-1}\). Set
\[
 \bar L=4+\sum_j p_j(L_j-4),\qquad
 \bar m=1+\sum_j p_j(m_j-1).
\]
The displayed smallness gives \(4\le\bar L\le5\) and \(1\le\bar m\le2\). Now fix \(\Gamma_h=5^k C_0\) and choose \(C=\Gamma_h(\bar m/\bar L)^k\), inside the uniform range above. Process cells from left to right by the extension lemma. All future finite prefixes are \(B_h\).

In the first \(i\) cells, the count of type \(j\) differs from \(ip_j\) by at most 1. The total weighted error from indices with \(2^{t_j/2}\le i\) is \(O(H(i))\) by the cumulative condition. For remaining indices, no occurrence has yet happened and the expected total weight is at most \(\sum_j i2^{-t_j}(L_j+m_j)=O(1)\) when summed over this tail, by the second smallness condition. Therefore the physical root-coordinate endpoint of cell \(i\) is \(u_0+\bar L i+O(H(i))\), and the last rank is \(\bar m i+O(H(i))\). The length and population of a cell of any type that actually occurs at \(i\) are \(O(H(i))\) as well. Each rank \(n\) inside such a cell has \(i\le n\) and root coordinate \((\bar L/\bar m)n+O(H(n))\). Raising to the \(k\)-th power yields the asserted polynomial expansion with the fixed leading coefficient. Consecutive root coordinates are separated by at least \(c\), proving the stated lower gap estimate. The start ranks of type \(j\) have limiting density \(p_j/\bar m>0\), including cutoffs inside cells since their populations are \(o(i)\). The two dilation bounds follow from the physical width and the discarded-small-step estimate.

This is a mathematical construction. The all-rank extension using Szemerédi and the infinitary scheduling proof have not been checked by Lean.
