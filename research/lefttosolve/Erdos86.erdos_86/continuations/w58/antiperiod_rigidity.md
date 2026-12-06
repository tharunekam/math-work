# A degree-three obstruction to exchange by complementing translations

Call \(a\) an antiperiod of row \(f_i\) if \(f_i(x+a)=1-f_i(x)\) everywhere. The [quadratic exchange](quadratic_subface_descent.md) trades any collection of such rows between \(H\) and \(H+a\) for two complementary transverse parity rows, preserving each directional count and every physical multiplicity. We exhibit square-free graphs of degree at most three, with every directional density exactly \(1/2\) and limiting vacancy \(1/16\), on which every such trade leaves vacancy unchanged. We also give a deterministic construction preserving the limiting density and vacancy of an arbitrary square-free input.

## Cubic example

Take the paired quadratic construction on \(m=4t\) main coordinates with \(t\ge2\) even. Its sets \(X,Y\) each have \(2t\) axes. Put \(u_h=x_{2h}+x_{2h+1}\) for pairs in \(X\), \(b_{2h}=0,b_{2h+1}=1\), and
\[
 Q=\sum_{h<k}u_hu_k+\sum_{i\in X}b_i x_i.
\]
In the original rows \(f_i=\partial_i Q\) for \(i\in X\), while \(f_j=Q+\sum_{k\in Y\setminus\{j\}}x_k\) for \(j\in Y\). Their vacancy is \(m/[8(m-1)]\). Append four independent coordinates \(z,h,k,c\), with \(z\) selecting the layer. At \(z=0\) use the original rows. At \(z=1\) put
\[
 g_i=S_i+c+h R_i+k T_i,\qquad S_i=\sum_{j<i}x_j .
\]
Here \(R_i\) is the linear part of \(\partial_iQ\) for \(i\in X\), and is zero on \(Y\). For \(j\in Y\), put \(T_j=\sum_{a\in X} b_a x_a+\sum_{a\in Y\setminus\{j\}}x_a\). For \(i\in X\), put \(T_i=b_i\sum_{a\in Y}x_a\). Both row systems \(R,T\) are symmetric with zero diagonal. Give each of the four added directions full transverse parity.

The Boolean interpolation \((1+z)f_i+zg_i\) has degree at most three. Every main row is balanced by the original balance and the new \(c\) bit. Every pair of distinct main directions at \(z=1\) has \(\partial_j g_i+\partial_i g_j=1\), so one parallel pair changes. Every face meeting an added direction has one occupied parallel side in that direction. Thus the new graph is square-free, has every directional density \(1/2\), and has exact vacancy
\[
 v'=\frac{\binom m2}{2\binom{m+4}2}\frac{m}{8(m-1)}\ \longrightarrow\ \frac1{16}.
\]

There is no antiperiod on any main row. A translation that changes \(z\) would identify a translated original row with the complement of the second layer. The original is independent of \(h,k\); the second layer has a nonzero gate-times-main quadratic coefficient (in \(hR_i\) for \(X\), in \(kT_i\) for \(Y\)). Translation preserves those coefficients. If a translation preserves \(z\), write \(a\) for its main component. Complementation on the second layer requires \(R_i(a)=T_i(a)=0\), by the coefficients of the free bits \(h,k\). For \(i\in X\) this contradicts complementation on the original layer. For \(j\in Y\) a constant first difference on the original layer requires that the vector of \(X\)-pair totals of \(a\) lie in the kernel of \(I+J\), the \(t\)-coordinate matrix with zeros on the diagonal and ones off the diagonal. For even \(t\) it is invertible over \(\mathbb F_2\), so all pair totals vanish. The first difference of \(f_j\) then equals \(T_j(a)=0\). All vacancies involve two main axes. Parity trades on the added axes preserve that vacancy exactly for every translation. This identifies a limitation of the exchange rule; other multiplicity-preserving trades are allowed.

## Deterministic lifting for an arbitrary source

For any square-free \(H\subseteq Q_n\), \(n\ge2\), choose a nonzero linear character \(\chi_i\) ignoring the \(i\)th bit and taking value one on every antiperiod of row \(i\). Such a character exists: the periods form a subspace containing \(e_i\); the antiperiods, when nonempty, form a single nonzero coset of that subspace. When they are absent choose any nonzero character ignoring \(i\). Set \(L=\lceil\log_2(n+1)\rceil\) and choose distinct nonzero labels \(b_i\in\mathbb F_2^L\). For each \(i<j\), choose \(c_{ij}=c_{ji}\in\mathbb F_2^L\) solving
\[
 b_i\cdot c_{ij}=\chi_i(e_j),\qquad b_j\cdot c_{ij}=\chi_j(e_i).
\]
Two distinct nonzero binary vectors are independent, so this is always solvable. Set \(c_{ii}=0\). Write \(M_i(x)=\sum_j c_{ij}x_j\), whence \(b_i\cdot M_i(x)=\chi_i(x)\).

Use \(L\) new gate coordinates \(h\), one additional bit \(c\), and \(s\ge1\) selector coordinates. At the all-zero selector word use
\[
 g_i(x,h,c)=\sum_{j<i}x_j+c+h\cdot M_i(x);
\]
at all other selector words use \(f_i(x)\). All added rows are full transverse parities. By symmetry the repaired layer has opposite derivative sum one on every main direction pair. Thus, with \(N=n+L+1+s,\ \alpha=2^{-s}\), the resulting square-free graph has the exact law
\[
 p'=\frac nN\big((1-\alpha)p+\alpha/2\big)+\frac{N-n}{2N},
 \qquad v'=(1-\alpha)\frac{n(n-1)}{N(N-1)}v.
\]
For \(s\to\infty,\ s=o(n)\), these differ by \(o(1)\) from the input values uniformly over all sources. The lift keeps an exact copy of \(H\) on every ordinary main-coordinate face.

A translation changing the selector would have to identify the special layer with a translated ordinary layer, up to complementation. The special row has a nonzero mixed gate coefficient because \(\chi_i\ne0\), while every ordinary layer ignores all gates. If the selector is unchanged then the main shift \(a\) would have to complement the original row and simultaneously satisfy \(M_i(a)=0\) on the special layer. The latter gives \(\chi_i(a)=0\), contradicting the former. Consequently no empty square meets any axis having an antiperiod. Every trade that replaces complemented rows by full transverse parity in two translated copies preserves every directional vacancy count. The same conclusion persists after any number of these trades: the main rows of each child are an overall translate of its parent's main rows, and all added rows are full transverse parity or its complement.

This construction incurs \(O(\log n+s)\) extra dimensions. It does not make a statement about general isometries, copy-specific row assignments, unrestricted exchanges or the value of the Erdős extremal density.

## An exact exchange after conditioning on the selector

For the cubic example, translate the original by the sum of the \(Y\)-coordinate vectors. In its \(z=0\) layer the two parents have complementary \(Y\)-rows. Exchange just these \(Y\)-rows in that layer for complementary transverse parities on the main coordinates. Keep the entire \(z=1\) layers and all auxiliary-direction rows from their own parents. Every physical edge has the same two-parent multiplicity; both children retain their original directional counts. Faces involving an auxiliary direction have one occupied side parallel to it, independent of the edited rows, since each auxiliary row is a full transverse parity or the translate of one. Within \(z=0\), the \(Y\)-rows cover all mixed and \(Y\)-faces and the \(X\)-faces were already covered. Within \(z=1\) all main faces were covered. Both resulting graphs are square-free with exactly zero vacancies. This exchange distinguishes the absence of a global antiperiod from the presence of antiperiods on actual selector layers.

More generally, in the deterministic lift above, take any collection of main-coordinate isometries of the original source and extend them while fixing the added coordinates. On each ordinary selector layer any physical-multiplicity-preserving trade among the original copies lifts verbatim, separately at every assignment to the gates. Keep the covered special layers and all auxiliary rows. A main-coordinate isometry takes each auxiliary transverse parity to a transverse parity or its complement, so it keeps all mixed faces protected. Children preserve all physical multiplicities. If the original trade preserved each child's total size, the extended trade does too. A completely covered output from every child of that original trade gives completely covered children in the lift.

## Exponential cost of exact translation averaging for one balanced cubic row

Uniformizing every edge multiplicity to one half in a multiset of translated originals is a stronger requirement than producing covered children. In degree three its cost for translations alone can already be exponential, even though the source graph itself is covered.

Take a marked direction \(i\), three \(t\)-bit blocks \(X,Y,U\) and one further bit \(Z\). On row \(i\) take the cubic
\[
 f=(1+Z)\,X\cdot Y+Z(1+Y\cdot U)
\]
over \(\mathbb F_2\). Assign every other direction full transverse parity. This square-free graph on \(3t+2\) coordinates is covered and all its rows are balanced. For the sign \(s=(-1)^f\),
\[
 \mathbb E[s\mid X=x]=\tfrac12\big(\mathbf1_{x=0}-2^{-t}\big).
\]
The two terms follow by averaging the character of \(Y\) in the ordinary and the \(Z=1\) layers. Thus for every multiset of \(q\) translations \(a_1,\ldots,a_q\), an edgewise half-occupancy identity on this marked row would imply
\[
 0=\sum_{j=1}^q\mathbb E[s(\cdot+a_j)\mid X=x]
   =\tfrac12\big(\#\{j:(a_j)_X=x\}-q2^{-t}\big)
 \quad\text{for every }x.
\]
In particular \(2^t\) divides \(q\). The divisibility concerns exact translation averaging into half-occupied physical edges. The covered-child construction in the quadratic theorem only needs this averaging on chosen directions, and coordinate permutations are outside this lower bound.

A stronger cubic lower bound uses two even-sized blocks. For even \(t\), let \(Q(x)=\sum_{j=1}^{t/2} x_{2j-1}x_{2j}\) on a \(t\)-bit block. Every unnormalized Walsh coefficient of \((-1)^Q\) is \(\pm2^{t/2}\), by taking the product of the four-point transforms of its disjoint pairs. On two \(t\)-bit blocks \(X,Y\) and one bit \(z\) use the marked row \(f=(1+z)Q(X)+z(1+Q(Y))\). It is balanced and
\[
 \mathbb E[(-1)^f\mid X=x]=\tfrac12\big((-1)^{Q(x)}-2^{-t/2}\big).
\]
Every nonzero \(X\)-character has nonzero coefficient. Half-occupancy in \(q\) translated copies forces the empirical distribution of the \(X\)-shifts to have zero coefficient at every nonzero character, hence to be uniform by Walsh inversion. Thus \(2^t\mid q\) already in dimension \(2t+2\), with all other rows transverse parity.

Without a degree restriction the universal bound \(2^{n-1}\) for translation averaging of balanced rows is sharp on infinitely many dimensions. Put \(n=t+1\) with even \(t\ge10\). Start with the sign \((-1)^{Q(x)}\) above. Flip \(2^{t/2-1}\) positive sites, making sure to include \(0\) and the \(t\) unit vectors. All of those prescribed sites are positive and \(2^{t/2-1}\ge t+1\). The sign is now exactly balanced. For every nonzero character the chosen sites include both character values, so its unnormalized coefficient changes by strictly less than \(2^{t/2}\). Hence all the originally nonzero coefficients at nonzero characters stay nonzero. Use this as the one marked row and full transverse parity elsewhere. If physical marked-edge multiplicity in an ensemble of translations is exactly half its size on every edge, its marginal shift on all \(t\) transverse bits must be uniform. This forces \(2^{n-1}\mid q\); the even translations attain it. The [finite packing theorem](finite_headroom_exchange.md) permits different isometries and edge assignments and covers the half-density regime with polynomially many copies.
