# Integer-affine rigidity of the cubic Bose labels

Let \(A_q\subset[0,M-1]\) be the integer representatives of a cubic Bose–Chowla set, where \(M=q^3-1\). For some absolute \(\eta>0\), all sufficiently large prime powers \(q\) have the following property. Erase any \(\eta q\) or fewer marks, leaving \(A\). Every map \(f:A\to\mathbb Z\) preserving all equal five-term sums has the form
\[
 f(a)=ka+b,\qquad k,b\in\mathbb Z.
\]
Repeated summands are allowed. An injective such map has image diameter at least \(\operatorname{diam}(A)\). For every fixed \(0<\epsilon<1\), every injection of \(A_q\) into an integer interval of diameter at most \((1-\epsilon)M\) breaks \(\Omega_\epsilon(q)\) balanced identities with mutually disjoint supports, each of reduced order four or five.

The restriction to integer images matters: rational affine scaling preserves every equal-length identity. The result controls realizations of the given labels and relations. The general interval \(B_3\) problem also permits sets with different higher-order relations.

## Finite criterion

Let \(A\subseteq[0,L-1]\cap\mathbb Z\) be an integer \(B_3\) set, where \(L\) is a positive integer. Write \(G=(3A-A)\cap[0,L-1]\) and \(h=L-|G|\), using repeated-summand sumsets. Suppose:

- \(t\ge1\) is an integer, \(20t\le L\), and \(A\) meets \([L/3,2L/3]\).
- \(A_0=A\cap[0,t]\) has \(n\) marks with \(n^3>48h\).
- The gcd of differences \(a'-a\), \(a,a'\in A_0\), is one.

Then every map \(f:A\to\mathbb Z\) preserving equal five-term sums is integer-affine on \(A\).

Padding both sides by the same mark gives preservation at all shorter equal lengths. Define \(F(y)=f(p_1)+f(p_2)+f(p_3)-f(r)\) for any presentation \(y=p_1+p_2+p_3-r\in G\). Comparing two presentations gives an order-four identity and hence well-definedness. If \(y'-y=a'-a\), for \(y,y'\in G\) and \(a,a'\in A\), expansion of \(y'+a=y+a'\) gives five old marks on each side. Thus
\[
 F(y')-F(y)=f(a')-f(a). \tag{1}
\]

For every integer \(z\) in \(J=[3t,L-1]\), call \(\mathbf i=(i_1,i_2,i_3)\in A_0^3\) admissible if \(z-\sum i_j\in G\). Every tested site is in \([0,L-1]\). At most \(6h\) triples fail because \(B_3\) allows at most six ordered presentations of each triple sum. Give the admissible triples edges when they differ in one coordinate. A component contains strictly more than half of the entire cube. Indeed, connect two independent uniform triples by changing coordinates \(1,2,3\) in order; unchanged coordinates require no move. Each of the four visited triples is uniform. With probability at least \(1-24h/n^3>1/2\), all are admissible. The probability the endpoints are in the same admissible component is the sum of squared component proportions, so the largest proportion exceeds \(1/2\).

Equation (1) shows that \(F(z-\sum i_j)+\sum f(i_j)\) is constant on this component. Call the constant \(H(z)\). If \(z,z+d\in J\) and \(d=a'-a\), their two majority components share a triple. Using that triple and (1) gives
\[
 H(z+d)-H(z)=f(a')-f(a). \tag{2}
\]
Every positive difference of \(A_0\) is therefore a period of the sequence of consecutive first differences of \(H\). A sequence of length \(v\) with positive periods \(p,r\) satisfying \(v\ge p+r\) has period \(\gcd(p,r)\). Its values depend only on the index modulo \(p\); comparing indices \(j,j+r\) for \(0\le j<p\) identifies classes differing by \(r\). The first-difference sequence has length \(L-3t-1\ge2t\), and all periods being combined are at most \(t\). Their gcd is one. Hence \(H(z)=kz+c\) on \(J\) for an integer \(k\).

Fix a center mark \(a\in A\cap[L/3,2L/3]\). For every \(a'\in A\) the distance \(|a'-a|\le2L/3\) fits within \(J\), as \(t\le L/20\) and \(L\ge20\). Taking a pair at that difference in (2) gives \(f(a')-f(a)=k(a'-a)\). This proves the finite criterion.

## Integer coverage by four old labels

Put \(e(s)=\exp(2\pi i s)\). On the circle with probability measure, set
\[
 S(s)=\sum_{a\in A_q}e(as),\quad D(s)=(q/M)\sum_{j=0}^{M-1}e(js),\quad E=S-D.
\]
Katz's bound and completion at real frequencies, proved in [BoseSeedIncidences.md](BoseSeedIncidences.md), give \(\|E\|_\infty=O(\sqrt q\log M)\). Parseval gives \(\|E\|_2^2=q-q^2/M\). The Fourier coefficient of \(S^3\overline S\) at \(y\) counts ordered integer presentations \(y=p_1+p_2+p_3-r\).

The matching coefficient of \(D^3\overline D\) is at least \(c_0 q\) throughout \(0\le y<M\), for absolute \(c_0>0\) and large \(q\). Choose three integers \(p_i\) independently within \(M/40\) of \((y+M/2)/3\). All lie in \([0,M-1]\), and \(r=\sum p_i-y\) is within \(3M/40\) of \(M/2\). These \(\gg M^3\) presentations each have model weight \((q/M)^4\).

For \(j=1,2,3\), every mixed monomial with \(j\) model factors contributes at most
\[
 \|E\|_\infty^{4-j}\|D\|_\infty^{j-1}\|D\|_1
 \ll (\sqrt q\log M)^{4-j}q^j\log M/M=o(q)
\]
at each coefficient. This uses \(\|D\|_\infty\le q\) and the geometric-sum bound \(\|D\|_1=O(q\log M/M)\). For the pure error the squared magnitudes of its Fourier coefficients sum to
\[
 \int |E|^8\le\|E\|_\infty^6\|E\|_2^2=O(q^4\log^6 M).
\]
At most \(O(q^2\log^6 M)\) integer sites have pure error of magnitude at least \(c_0q/4\). Elsewhere in \([0,M-1]\) the actual ordered count is at least \(c_0q/2\) for large \(q\).

Include the at most \(\binom{q+1}2\) sites of \(2A_q\) in the exception set. At each remaining site \(y\), the negative mark \(r\) differs from every positive. Fixing a specified positive slot at \(a\) gives \(y-a=u+v-r\), which determines the negative mark and the unordered positive pair uniquely. In two such proper presentations, moving the negatives across gives equal old triple multisets. The negative on either side cannot match either positive of its own presentation, so the negatives match, and then the positive pairs match. Thus there are at most two orders in this slot. A specified negative slot gives at most six orders for the three positives, by \(B_3\). Any old mark occurs in at most \(3\cdot2+6=12\) ordered representations of this \(y\). Uniformly over at most \(\eta q\) erasures, choose \(\eta<c_0/24\); every nonexceptional site retains a representation. This proves \(h=O(q^2\log^6 M)=o(q^3)\).

## Window counts, gcd and disjoint witnesses

Use \(L=M\) and \(t=\lfloor M/40\rfloor\). Windowed completion at frequency zero gives \(q/40+o(q)\) old marks in \([0,t]\) and \(q/3+o(q)\) in the center third. Decrease the absolute \(\eta\) so the retained set contains a center mark and \(n\ge q/50\); then \(n^3>48h\) for large \(q\).

If a prime \(p\) divided all retained differences of \(A_0\), its \(n\) distinct integers in one residue class would give \(p\le t/(n-1)=O(q^2)\). At frequency \(1/p\) the original sum of \(e(a/p)\) over the window has magnitude
\[
 O(\sqrt q\log M)+O(qp/M)=o(q).
\]
This uses uniform real-frequency completion and the \(O(p)\) geometric sum of the window integers. Deletion changes the sum by at most \(\eta q\). The remaining \(n\) terms would have one phase and hence magnitude \(n\), a contradiction for \(\eta<1/100\) and large \(q\). The finite criterion now applies.

For fixed \(0<\epsilon<1\), windows of width \(\epsilon M/4\) at both ends each contain \((\epsilon/4+o(1))q\) old marks. After at most \(\eta_\epsilon q\) erasures, where \(\eta_\epsilon=\min(\eta/2,\epsilon/16)\), a mark remains at both ends and the diameter exceeds \((1-\epsilon)M\). An injection into the shorter integer interval cannot be integer-affine there, because its slope would be a nonzero integer. It therefore breaks a balanced five-against-five equality. Delete its at most ten labels and repeat while cumulative deletions are at most \(\eta_\epsilon q\). This gives at least \(\lfloor\eta_\epsilon q/10\rfloor\) broken equalities with disjoint supports. Canceling common labels leaves order four or five by \(B_3\).

## Exact finite checks at order four

For the canonical prime-field examples \(q=19,31,43,61\), actual four-term identities already suffice. The ranks modulo 65537 of their balanced four-sum relation rows are respectively \(17,29,41,59\). After each possible individual deletion they are \(16,28,40,58\). Each retained set has gcd of differences one. A rank of \(n-2\) modulo a prime certifies rational rank at least \(n-2\); the constant and mark-value columns are independent rational null vectors. The kernel is therefore exactly their span. Gcd one gives integer slope for any integer-valued map in that kernel. The companion script reproduces the field, true equalities and ranks using integer arithmetic. The asymptotic theorem above uses order five.

## An elementary order-ten variant

For nonempty \(A\subseteq[l,u]\cap\mathbb Z\) let \(L=u-l+1\), \(G'=(3A-2A)\cap[l,u]\), and \(h'=L-|G'|\). If \(L-h'\ge(h'+1)(h'+2)\), some run of \(G'\) has length at least \(h'+2\). An order-ten homomorphism extends to \(G'\) by signed-five presentations, using order five for well-definedness. Equal pair sums in \(G'\) expand to order ten, so its extension has constant first differences on the run. Every successive gap of \(G'\) is at most \(h'+1\) and has a matching difference on that run. Equality of differences transports the same slope across each gap. All marks lie in \(G'\) by padding. This variant gives integer-affineness without separate center or gcd assumptions.
