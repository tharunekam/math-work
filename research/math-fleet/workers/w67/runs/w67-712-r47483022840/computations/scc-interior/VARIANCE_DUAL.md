# A mixed-cover certificate retaining the variance from both parts

Let \(D_t=\sum p_v(t-U_v)_+^2\), where \(U_v\) is outgoing mass in a finite bipartite tournament, and \(M\) is the mass of any directed-path face family hitting every alternating square. Write \(\mathcal S_A,\mathcal S_B\) for the distinct AAB and ABB sources. For \(0<a,b<6,\ P>\max(a,b)\), define
\[
 H(a,b)={a+b\over2}-{a^2\over6(6-b)}-{b^2\over6(6-a)} .
\]
Normalize \(t>0\) to one. If both part masses are at least one, the actual source weights satisfy
\[
 3D_1+PM\ \ge H(a,b)
 -{1\over2}\sum_{u\in\mathcal S_A}p_u(a-(P-b)p_u)_+
 -{1\over2}\sum_{u\in\mathcal S_B}p_u(b-(P-a)p_u)_+ .
\tag{1}
\]
Thus, if \(n_A,n_B\) count the sources below \(a/(P-b),b/(P-a)\) in the respective parts,
\[
 3D_1+PM\ \ge
 H(a,b)-{n_Aa^2\over8(P-b)}-{n_Bb^2\over8(P-a)} .
\tag{2}
\]

## Retaining the row variance

Use the order-and-inversion prefix from SHARP_ONE_TYPE_BLOCK.md and the clipped cover conversion from SOURCE_PRICE.md. For an A row put \(r=(1-U)_+\) and \(c=1/\max(1,U)\). For a first unit of B mass in any order, let \(s\) be its flagged mass, \(I=\int_{\rm flagged}(1-u)\,du\), and \(J\) its full inversion area. Then
\[
 \tfrac12 r^2+cJ\ge I .
\]
In fact the internal inversion area is \(I-s^2/2\). If \(U\le1\), the unflagged mass after the prefix is \(s-r\), so \(J\ge I+s^2/2-sr\) and the excess is at least \((s-r)^2/2\). If \(U\ge1\), the unflagged mass after the prefix is \(U-1+s\), so
\[
 cJ-I\ge[(U-1)(s-I)+s^2/2]/U\ge s^2/2.
\]
Here \(I\le s-s^2/2\) by putting all flagged prefix mass first. This uses one half of each A residual square, independently of the coefficient used on B residuals.

Fix \(h>0\), and retain any subset of A sources together with all other A vertices. Order B by its outgoing clipped A mass in the retained graph. As in SOURCE_PRICE.md, the minimum total clipped ABB inversion cost is at most the cost of a pure ABB cover formed from the restricted family. Keep its ABB faces and for any retained AAB face \(u\to b\to v\) include \(b\to v\to d\) for every completing \(d\). Its clipped cost sums to at most \(p_b p_v c_v U_v\le p_b p_v\). Put \(m_u=\sum p_b p_v\) over all original selected AAB faces with source \(u\). Their cost is at most \(m_u\) when retained. Deleting \(u\) lowers B's outgoing mass by at most \(p_u\) at every prefix position, so using original B deficits incurs at most \(p_u\int_0^1(1-x)\,dx=p_u/2\). Both costs hold for every retained subset, permitting independent choices. Retain all original A deficits. The scalar inequality \(h(1-V)_+^2+qV\ge q-q^2/(4h)\), applied with \(q=1-x\), yields
\[
 \tfrac12D_A+hD_B+M_B+\sum_{u\in\mathcal S_A}\min(m_u,p_u/2)
 \ \ge\tfrac12-{1\over12h}.
\tag{3}
\]
Here \(M_A,M_B\) denote AAB and ABB face masses.

Multiply (3) by \(a\), apply its part reversal with multiplier \(b\), and choose the two B-deficit prices \(h=(3-b/2)/a\) and \(j=(3-a/2)/b\). The resulting coefficients of \(D_A,D_B\) both equal three. The unused face budgets are \((P-b)M_A,(P-a)M_B\). For \(c>0\),
\[
 a\min(m,p/2)-cpm\le\tfrac p2(a-cp)_+\le {a^2\over8c}.
\]
This follows by considering \(m\le p/2\) and \(m\ge p/2\), then completing the square. Since \(M_A=\sum p_um_u\) and similarly for \(M_B\), (1) and (2) follow.

## Consequences at coefficient eight

For general \(t>0\) the listed cutoffs are multiples of \(t\). Whenever (2) is at least one, its count-based implications hold for all starting part masses. For \(L\le t\) the desired \(t^3-(t-L)_+^3\) bound is elementary. For a strict violation with \(L>t\) and either part below \(t\), the radial violating minimum on the same weighted ray has both parts above \(t\) (BLOCK_SPARSIFICATION.md). It is reached at a larger scale, so the number beneath either fixed cutoff cannot increase. Thus (2) rules it out as well.

| Small-source condition | \(a,b\) | Exact lower bound at parts \(\ge t\) |
|---|---|---:|
| No source below \(5t/32\) | \(40/37,40/37\) | \(10120/10101\) |
| At most two below \(t/6\), across both parts | \(8/7,8/7\) | \(359/357\) |
| At most six below \(t/5\) | \(4/3,4/3\) | \(317/315\) |
| At most eight below \(47t/193\) | \(47/30,47/30\) | \(2311601/2310210\) |
| At most eight below \(t/4\) | \(8/5,8/5\) | \(166/165\) |
| At most eight below \(t/3\) | \(2,2\) | \(1\) |
| At most three A sources below \(5t/14\) and seven B sources below \(2t/11\) | \(5/2,1\) | \(7393/7392\) |

In particular any cover with at most eight distinct sources, and any cover with at most three on one side and seven on the other, satisfies the coefficient-eight block inequality for arbitrary real weights. The no-small-source threshold from symmetric (1) is \(\lambda/(8-\lambda)\), where \(\lambda=(21-3\sqrt{17})/8\) is the smaller root of \(4\lambda^2-21\lambda+18=0\). This is approximately \(0.156\) and applies just to the selected sources. The formula uses a sufficient condition and leaves arbitrary source counts unresolved. Run node verify_variance_dual.mjs to replay all rational table entries.
