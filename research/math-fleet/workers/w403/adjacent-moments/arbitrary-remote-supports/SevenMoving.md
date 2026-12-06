# Seven moving ordinary marks allow at most 22 moving exceptional marks

Consider an exact one-variable factorial-moment polynomial identity through an actual pair of supports with positive, distinct integer exponents on each side. Write \(C,B\) for the fixed ordinary and exceptional bases. All nonzero velocities are positive. If exactly seven ordinary marks move, at most 22 exceptional marks move. Both fixed bases, their sizes and all actual exponents are unrestricted. This bounds the velocities in a recession family; an isolated numerical equality need not have any moving marks.

We use \(W_d(U)=\sum_I(d)_{|I|}\prod_{i\in I}u_i\), where the marks are dyadics \(u_i=2^{a_i}\) at an actual point. The moving ones become \(u_i X^{v_i}\). Let \(j\ge23\) be the hypothetical exceptional moving count. The constant identity is \(W_1(C)=W_3(B)\equiv1\bmod3\). The [odd-part identity for the highest coefficient](LogarithmicVelocityRank.md) implies \(9\mid W_8(C)\), since \(v_3((j+2)!)-v_3(7!)\ge2\). Modulo three \(W_8(C)\equiv1+2\sum_{c\in C}2^c\), so the fixed ordinary weight sum is 1 modulo 3.

## The pair polynomial and the common degree support

Reduce the full ordinary moment modulo 3. If \(P=\sum_i\epsilon_i X^{v_i}\), for \(\epsilon_i=2^{a_i}\bmod3\in\{-1,1\}\), its nonconstant part is \(P^2-\sum_i X^{2v_i}\): the linear coefficient vanishes by the fixed-base sum. The exceptional side is constant modulo 3. Therefore
\[
 e_2(\epsilon_i X^{v_i})=\sum_{i<h}\epsilon_i\epsilon_h X^{v_i+v_h}=0
 \quad\text{over }\mathbb F_3.
\]

Let \(\rho\) be the smallest moving velocity, common to both sides by positivity. At top degree minus \(\rho\), exactly one minimum-velocity mark is omitted. The ordinary coefficient is \(6!\,W_7(C)\prod_i2^{a_i}\sum_{v_i=\rho}2^{-a_i}\); the exceptional one is divisible by \(3^{v_3((j+1)!)}\) in \(\mathbb Z[1/2]\). Since \(W_7(C)\equiv W_1(C)\equiv1\bmod3\), the minimum group's inverse weights sum to zero modulo 3. Their direct weights have the same residues. The coefficient of \(e_2\) at degree \(2\rho\) now implies that its multiplicity is 0 modulo 3. It is therefore 3 or 6.

With six equal minimal velocities the subset-degree count is at most 14. With three, all three signs agree, and the group has \(e_1=e_2=0\) in characteristic three. Removing it leaves four marks with \(e_2=0\). Four distinct velocities have a unique smallest pair sum; a multiplicity two at either end gives a unique pair at that endpoint. Both are impossible. Four equal velocities give at most five subset degrees; a triple and a singleton give at most eight. The only remaining pattern is \(a,b,b,c\) with \(a<b<c\). Its two middle signs must be opposite by degree \(a+b\); the nonzero pair at \(2b\) must match \(a+c\). Hence \(a+c=2b\), leaving at most 11 distinct degrees among the \(2\cdot3\cdot2=12\) multiplicity choices. With the three equal minimum velocities restored, the full degree support thus has cardinality at most 44.

For any multiset of \(j\ge1\) positive integers, its subset sums either form a full arithmetic progression or have at least \(2j\) elements. Induct by removing one weight \(a\). A set that is not a progression gains at least two elements on taking its union with its translate by \(a\): gain one would force a single uninterrupted chain with step \(a\). If the former set is a progression, the translate either joins it into a progression or is disjoint, giving at least \(2j\) elements. For the disjoint alternative with a one-term original support the union itself is still a progression. Thus \(j\ge23\) forces the common support to be a full progression. Divide all velocities by its positive step. Both sides now have full support in degrees \(0,\ldots,L\), with \(23\le j\le L\le43\).

## A modulo-nine test on seven positive integers

On the exceptional side, coefficients coming from four or more moving marks vanish modulo 9, since \(9\mid(3)_4\). A choice of at most three positive velocities has degree at most \(L-j+3\). All ordinary coefficients in degrees \(d>L-j+3\) must therefore vanish modulo 9. To cover all \(j\ge23\) uniformly it suffices to impose this only in degrees \(d>L-23+3\).

Use seven ordered ordinary velocities \(1=v_1\le\cdots\le v_7\) of total \(L\), with signed monomials \(Z_i=\epsilon_i X^{v_i}\). Write the actual units as \(\epsilon_i(1+3t_i)\bmod9\) with \(t_i\in\mathbb F_3\), and \(W_2(C)=3A\bmod9\). The ordinary coefficient for exactly \(s\) moving marks is \(s!W_{s+1}(C)\). Modulo nine, the term with \(s=4\) is zero because \(W_5(C)\equiv0\bmod3\); the \(s=5\) term is zero because \(e_5(Z)=(\prod Z_i)e_2(Z_i^{-1})=0\bmod3\). The latter identity uses the same pair constraint evaluated at \(X^{-1}\), and \(\epsilon_i^{-1}=\epsilon_i\). Terms with \(s\ge6\) vanish. Thus the polynomial of nonconstant coefficients, divided by 3 and reduced modulo 3, is
\[
 A e_1(Z)+2e_2(Z)/3+
 2\sum_{i<h}(t_i+t_h)Z_iZ_h+2e_3(Z).
\]
Here \(e_2(Z)/3\) uses the integer signs before reduction; every coefficient is divisible by three. Indeed \(W_3(C)\equiv W_4(C)\equiv1\bmod3\). This leaves eight independent scalar unknowns \(A,t_1,\ldots,t_7\); allowing all values only enlarges the candidate set.

Both exact computations enumerate the seven positive velocities up to total 43, require the full interval of subset degrees, and check all real dyadic sign choices satisfying the pair condition. One row-reduces the resulting linear equations over \(\mathbb F_3\). The other reconstructs the coefficients directly from the elementary symmetric recurrence modulo 9; it tests all \(3^8\) assignments by matching two lists of \(3^4\) vectors. The latter checks 1,145 interval profiles with the required minimum multiplicity and 216 viable sign assignments. Both leave exactly
\[
 (v_1,\ldots,v_7)=(1,1,1,4,4,4,8),\qquad L=23,\quad j=23.
\]

All exceptional velocities in this last case must equal one. List their actual exponents as \(b_1<\cdots<b_{23}\). Let \(a\) be the smallest actual exponent among the three ordinary velocity-one marks. The valuation at degree one gives \(b_1=a\), since both singleton factors are odd and a sum of distinct dyadics has the valuation of its smallest exponent. At degrees 20 and 21 the three velocity-four marks and the velocity-eight mark are all compulsory. Passing from degree 20 to degree 21 adds the smallest valuation \(a\) on the ordinary side: the factorial ratio \(5!/4!\) and the fixed-base moments are odd after cancellation. On the exceptional side the change in valuation is \(b_{21}\), as the corresponding rising-factorial ratio is 23 and the smallest 21-subset is unique. Hence \(b_{21}=a=b_1\), contradicting distinct exponents.

The estimate complements the [full-cardinality recession bound](RecessionCardinality.md). In particular if \(j\ge23\) in a one-sided family then \(k\ge31\), where \(k\) is the ordinary moving cardinality: if \(k<j+2\), the endpoint theorem forces \(k+1\) to be a power of two. In this branch the only remaining possibility below 31 would be \(k=15\); but \(W_{16}(C)\equiv W_1(C)\equiv1\bmod3\), while the exceptional top factorial has more factors of three than \(15!\). This last conclusion requires \(k<j+2\) or \(j\ge29\); for \(23\le j\le28\) an ordinary count \(k>j+2\) below 31 is allowed by the comparison only if \(j+3\) is a power of two. There is no power of two from 26 through 31, so the same conclusion holds throughout.

These are restrictions on potential unbounded families of the two residual hypotheses from [@kamijyojapan's adjacent-support problem](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean). They give no universal exclusion of isolated numerical collisions. Earlier moment and triple work is credited to @RoaringRagnar, @YizhiJiao and @jknollm.

[Two executable checks](verify-seven-moving.cjs) · [Verified finite results](seven-moving-check.json)
