# Two multiplicity-pair obstructions for nine signed partition factors

Write F_k(x)=sum_j e(k,j)x^(kj) and C=product_(1<=k<=9) F_k. Suppose |[x^d]C|<=1 for all d. Then

1. Some j<=21 satisfies e(1,2j+1) != e(1,1)e(1,2j).
2. For some k in {3,5,7,9} and j with k(2j+1)<=107, e(k,2j+1) != e(k,1)e(k,2j).

Both follow from finite coefficients. The two affected rows are distinct. All four even-weight rows and every value not subject to the displayed pair constraints are unrestricted. The bounds 43 and 107 refer to the unshifted product; the official power series starts nine degrees later. Neither conclusion determines whether there is a full signing.

Proof. Replace x by -x if necessary so e(1,1)=1. This preserves whether a fixed row violates its condition, since in an odd row all the odd-multiplicity signs change together. If a set K of odd rows satisfies all its pair conditions through the horizon, extend the row signs beyond that horizon so the pairing holds forever, preserving all coefficients being tested. Each of these rows factors as (1+s_k x^k) H_k(x^2), where s_k=e(k,1) and H_k is arbitrary subject to its original signs. Put
Q(x)=product_(k in K)(1+s_k x^k) product_(odd k outside K) F_k(x).
All remaining factors, including all four even rows, are functions of x^2. Hence C(x)=Q(x)G(x^2). Relax G to any integer series with constant 1. Write Q=A(x^2)+xB(x^2), C=U(x^2)+xV(x^2). The necessary identity A V=B U follows, with A_0=B_0=1. Conversely, for any U with constant 1 the equality defines G=U/A, so this characterization is exact for the relaxation on every finite prefix.

The signs disappear modulo 2. Define p_d as the coefficient of the product (1-x^k)^(-1), k=1..9, in F2[[x]]. Flatness forces U_n to be exactly zero if p_(2n)=0 and either sign if p_(2n)=1, likewise for V_n at p_(2n+1). After choosing the new signs in the unrestricted odd rows at degrees 2n and 2n+1, all coefficients q_i=[x^i]Q through 2n+1 are known. The determinant determines V_n from U_n as
V_n=U_n+sum_(i=1)^n(q_(2i+1) U_(n-i)-q_(2i) V_(n-i)).
Enumerate the possible U_n and retain those yielding an allowed V_n. The loops form finite exhaustive trees, with no node budget, floating point, or heuristic pruning.

For conclusion 1 take K={1}. Through half-index 20 the number of surviving histories is 2184. Through half-index 21 it is zero, with 23840 accepted histories across the search. For conclusion 2 use K={3,5,7,9}. Enumerate the 16 possible signs on K (bits 1,2,3,4), with row 1 wholly arbitrary. The first empty half-index, in order of masks 0,2,...,30, is
43,51,33,33,21,53,27,48,36,31,47,28,37,21,31,36.
Every case is empty by half-index 53. There are no incoming matches at any later depth after an empty layer.

The accompanying JavaScript implementation also includes an independent exact arithmetic check, selected with --quotient. Instead of eliminating G, set G_n=U_n−sum_(i=1)^n q_(2i)G_(n-i) and compute V_n=G_n+sum_(i=1)^n q_(2i+1)G_(n-i) with BigInt. Thus both implementations enforce the identical mathematical condition through independently evaluated recurrences. In the determinant implementation the polynomial prefix uses at most four free odd factors at weights 3,5,7,9 and one binomial at weight 1, at degrees <=43; each coefficient has magnitude <=2(15)(9)(7)(5)=9450. The case of a free first row with four binomials has coefficient magnitude <=16 through degree 107. Consequently all coefficients fit in the signed arrays and all drift sums are exact in JavaScript integer arithmetic.

Source problem by David S. Newman, MathOverflow question 151173. The existing desk's reported first-row quadratic-binary restriction does not imply result 1: in the paired case the even-multiplicity signs can be arbitrary functions, including ones with arbitrarily high Boolean degree. This exercise concerns the leased full root and its unrestricted sign arrays. It makes no claim of a proof or disproof of that root.
