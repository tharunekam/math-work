# Deficit moments for doubled digits

Let p be an odd prime, let F_{p²} be the residue field, and use N(z)=z^{p+1}. For a set T of doubled digits and positive true norm-bank counts b_h, each x∈T has d_h(x)≤b_h−1 by the nonconcentric saturated-star theorem. Put t=|T|, k=Σ b_h and ℓ=k−p+2−t. At x there is a multiset of exactly ℓ missing elements of F_p×, with h repeated b_h−1−d_h(x) times. Their j-th power sum equals

$$
 C_j-F_j(x),\qquad C_j=\sum_{h\ne0}(b_h-1)h^j,\qquad F_j(X)=\sum_{y\in T}(X-y)^{(p+1)j}.
$$

When ℓ+1<p, Newton's identities for the vanishing (ℓ+1)-st elementary function of this multiset yield a polynomial in X of degree at most (p+1)(ℓ+1). Its highest possible coefficient is the generalized binomial coefficient binom(−t,ℓ+1) in F_p: the leading moment coefficients all equal −t, the formal moments of −t copies of one. Thus, if t>(p+1)(ℓ+1), the binomial must vanish. This uses none of the physical position data beyond the degree caps.

For F49 all b_h≤6 by SIX-HUES-SHORT.md. Therefore k≤36. The moment test now excludes t=29,30,31 in every tile, giving t≤28, even on tiles that do not have a total edge surplus. For t≥29 the positive deficit is at most 2; the three cases reduce to the displayed leading coefficient test. At six globally abundant hues in a fixed norm h, its star gives d_h(x)≤5. Counting edges as in the short note implies 2E≤29t+8u and E≤10t+16u. Combining these bounds with the eigenvalue bound 980E≤53s²+1323(s+2t) shows that any tile with E>6s has 22≤t≤28 and at most twelve missing digits. Let J be those missing digits. The same spectral estimate on a zero-or-one indicator gives 2e_h(J)/|J|≤2.7+5.3|J|/49<4 for 1≤|J|≤12. Adding every missing digit as a singleton therefore does not decrease the surplus E−6s: the removed contribution from the completed graph equals 2|J|+e_h(T,J)−e_h(J), always nonnegative. Consequently any six-hue excess tile must satisfy e_h(T)>98−2t. The record includes a 24-double digit support with maximum five in every doubled norm-degree and 52 unit edges, so digit caps alone do allow this necessary condition.

The same moment method gives an algebraic exclusion of all k=40 tiles independently of the stronger spectral result. A rich tile would have t=33,34,35. A cap4 would require more than 8(49−t) edges from T into its complement as soon as t≥33, so the caps are 5 at two different h,g and 6 elsewhere. At t=35 all six caps must be attained throughout T, impossible since a regular odd-degree graph cannot have odd order.

At t=34 there is one missing norm at every x. After translating so ΣT=0, that missing norm has form N(x)+b. For j=1,2,3 the degree-8j identities F_j(X)=C_j−(X^8+b)^j hold as polynomials, because 34>24. The coefficients of X^(8j−8) for j=2,3 give j² Σ y^8=−jb, so b=Σ y^8=0. At j=3 the coefficient of X^8 then gives Σ y^16=0. The constant coefficients for j=1,2 imply C₁=C₂=0. As C₁=−h−g and C₂=−h²−g², these conditions cannot coexist.

At t=33 there are two missing values. Center again, and write X=z, Y=z^7. Put C₀=t+2=0 in the field. The shifted missing values h_l−XY have power sums

$$
 T_j=\sum_{u=0}^j \binom ju(-XY)^{j-u}C_u-\sum_{y\in T}\bigl(N(y)-Yy-Xy^7\bigr)^j.
$$

In particular T₁ is constant and T₂ has degree at most two. For two numbers their third power sum is (3T₁T₂−T₁³)/2, hence has degree at most two. The discrepancy specializes to a univariate polynomial of degree at most 24 and vanishes on all 33 sites, so it vanishes identically. Its sole degree-four term forces C₁=0; its Y³ coefficient gives Σ y³=0. All involved bivariate monomials have X-exponent <7, so the substitution Y=X^7 distinguishes them.

The fifth power sum of two numbers with constant sum is a polynomial of degree at most two in their second power sum. After C₁=0, the fifth-sum discrepancy has only powers of z through z^29, plus a possible leading z^35 coefficient equal, up to sign, to Σ y^5. If nonzero, divide by the degree-33 polynomial W=∏(z−y) to get a quadratic factor. Its linear coefficient is zero by centering and absence of z^34. In the product, the missing z^30 coefficient then forces e₅(T)=0, since e₃(T)=0 already by Newton and Σy³=Σy=0. Newton at five gives Σy^5=0, contrary to the nonzero leading coefficient. The residual polynomial has degree≤29 and vanishes on 33 sites, hence vanishes identically. Its unique total-degree-six term is −10C₂ X³Y³. It forces C₂=0, impossible together with C₁=0 as above.

