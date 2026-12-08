# Shifted-projective rank theorem, independent verification

W18's adjacency-square identity, W103's rounded cuts, and G16's zero-leave work (fa322bf5ca5e5d0841f0b458ea85a2664e91ed42) are antecedents. This is a new rank consequence of a one-vertex extension and induced matching, not a root solution or a claim of literature priority.

Let a simple C4-free graph have N=D(D-1), maximum degree D>=15, min degree >=D-h. Write A for adjacency, B=A², L for zero-codegree leave, Lambda=max leave degree. Let T={i:g_i<D}, H its complement, b=|T|, f_i=D-g_i, e_i=f_i-1_T(i), e=sum e_i, k=b-D+1. For any field F put r=rank_F(B-(D-1)I). Then k>=1, Dk>=e, and

    (Dk-e)^2 <= (r+1)(Lambda+1)b k                       (1)
    max(0,b-2(r+1)-3e)^2 <=
        8r[4k(k-1)+4(D+1)e+2b+(r+1)^2]                   (2)
    max(0,b-3e)^2 <= 8r(b+D)k.                            (3)

The sole external extremal input is Furedi's bound ex(D(D-1)+1,C4)<=D²(D-1)/2 for D-1>=14 (He, Ma and Yang, Some Exact Results on 4-Cycles: Stability and Supersaturation, Theorem 1.1, https://global-sci.org/intro/article_detail/auth/21336.html). For smaller D the same argument is conditional on the independent-set bound below.

## Proof

The integer leave degree formula is ell_i=(D-1)f_i-1+(Af)_i. For low vertices i in T put x_i=|N_G(i) intersect T|; for high j in H put y_j=|N_G(j) intersect T|-1 and z_j=(Ae)_j (here Ae uses the vector of e_i). A high vertex has at least one low neighbor or its leave degree is -1, hence y_j>=0 and ell_j=y_j+z_j. Write E_T=sum_T(Ae)_i, E_H=sum_H z_j. Then E_T+E_H=sum e_i g_i<=(D-2)e. Counting original incidences on T gives

    sum x + sum y = Dk-e.                                (4)

Let C on T join pairs with a common neighbor in G, m_C=|E(C)|, and m_H count leave edges within H. Unique codegrees give 2m_C=sum x(x-1)+sum y(y+1). Also sum_T ell=(D-2)b+(D-1)e+sum x+E_T; the cross leave count c=sum y+E_H-2m_H; twice the internal T leave count is b(b-1)-2m_C. Therefore

    sum x²+sum y²+2m_H=bk-(D-1)e-E_T+E_H<=bk.             (5)

An independent set I of C can be the neighborhood of a new vertex without creating a C4. Furedi on N+1 vertices gives DN-b-e+2|I|<=DN, hence alpha(C)<=(b+e)/2. Equation (4) gives k>=0; if k=0 then e=0, x=y=0, b=D-1>0 and C is empty, contradiction. Thus k>=1.

Let M=B-(D-1)I-J=-diag(f)-L. All low rows are nonzero (ell_i>0 on T), and so are high rows with y>0. Write a for their number in H. Cauchy on (4),(5) gives (Dk-e)^2<=(b+a)bk. The support of all nonzero rows of a matrix is covered by the supports of a column basis. Every column of M has at most Lambda+1 nonzero entries, rank M<=r+1. This proves (1) over any field.

Let R be low vertices which are the unique leave neighbor of a high vertex of leave degree one. The corresponding T-by-H columns of M are signed coordinate vectors, so u=|R|<=r+1. Put U=T minus R, c_U its cross leave count. For each high vertex contributing to c_U, y+z>=2, so y+z<=y(y-1)+2z (if y<=1 use z>=2-y, otherwise y<=y(y-1)). Using (4),(5) and x²>=x yields

    c_U<=sum y(y-1)+2E_H<=k(k-1)+e+2De.                  (6)

Eliminating m_H using the equality (5) gives
    c=-k(k-1)+(D-2)e+E_T+sum x(x-1)+sum y²
     >=Dk-k(k-1)+(D-3)e+E_T+sum(x²-2x).                  (7)

Let c_i be low vertex i's cross leave degree. Its degree in C is k-(D-1)e_i-x_i-(Ae)_i+c_i. Sum this formula on U and R. The U degree sum is at most k(b-u)+c_U; the C crossing count R to U is at least ku-(D-1)e-sum_R x-E_T+c-c_U-u(u-1). Subtracting the latter and applying (7) gives

    2|E(C[U])|<=2k(k-1)+2c_U+2e+sum_R x
                  -sum(x²-2x)+u(u-1)-2ku.

For each nonnegative integer x, x²-3x>=-2 and x²-2x>=-1, so sum_R x-sum(x²-2x)<=2b. By (6), u<=r+1, k>=1:

    2m_U<=4k(k-1)+4(D+1)e+2b+(r+1)^2=E.                 (8)

Remove the at most e vertices with e_i>0 from U to obtain U'. On U' the principal block of B-(D-1)I is the zero-diagonal adjacency matrix of C[U']. A maximal matching of t edges leaves independent unmatched vertices, hence 4t>=b-2(r+1)-3e. Its conflict graph has t vertices (one per matching edge), at most m_U-t edges (edges conflict if endpoints have any extra cross edge). By the random-order independent-set bound and Cauchy, alpha(conflict)>=t²/(2m_U) when t>0. The endpoints of an induced matching give a principal block of invertible 2-by-2 matrices [[0,1],[1,0]] over every field. Thus r m_U>=t²; with (8) this proves (2), trivially if the positive part is zero. The same argument on T without the e exceptional vertices uses 4t>=b-3e and 2m_C<= (b+D)k from (4),(5), giving (3).

## Asymptotic consequence at the actual Ramsey scale

Fix h and C0 and suppose e<=C0 D^(1/3). Uniformly over fields r=Omega(D^(2/3)). Otherwise take a sequence r=o(D^(2/3)). Lambda<=2hD by the minimum degree. By (1), k>=1 and e=o(D), Dk-e>=Dk/2 and k/b<=4(r+1)(2hD+1)/D²=o(1), hence b~D and k=O_h(r+1). The left side of (2) is asymptotic to D², the right side O(r((r+1)^2+D(e+1)))=o(D²), contradiction. If k=O(1), e=o(D), (3) strengthens this to Omega(D). For min degree d=D-h and n=N-d=D²-2D+h, (d+a)^2<=n whenever fixed positive integer a and h>=a+1 for all sufficiently large D. Thus this treats actual Ramsey-band profiles with bulk degrees D,D-1 and rare larger deficits; it does not exclude all graphs at those orders.

## Infinite separating family from previous trace rank

For odd prime q=D-1, use the symmetric binary projective orthogonality P (form xz'+zx'-2yy', loops retained), P²=qI+J, row sum D. Remove one nonabsolute vertex v. The remaining principal matrix C0 has order N and C0²=qI+J-ww^T, where w is the deleted neighbor indicator of size D. Outside w and the absolute points greedily choose a fixed h-star and a disjoint matching of m=ceil(sqrt(D)/4) edges, deleting these in both directions. A polar line meets the deleted polar line at most once, the conic at most twice, and the used support s=2m+h+1=o(q), so the greedy choices exist. Write E for the deletion, C=C0-E. It is symmetric binary, B=C² has degree-labelled leave form, with b=D+2m+h+1, k=2m+h+2, e=h-1, d=D-h. Handshaking, all rounded cuts and ordinary signed norm tests, square determinant and all integer walk moments hold. It is nonsingular for large q: P-E (view E as supported away from v) has inverse by ||E||=sqrt(h)<sqrt(q). P^-1 e_v=-1/(qD) on support E, and (P^-1)vv=-1/(qD). Resolvent correction at vv has absolute value at most s sqrt(h)/((qD)^2(1-sqrt(h/q)))=o(1/(qD)); thus its inverse vv entry is nonzero and the principal minor C nonsingular.

Expansion B-qI=J-ww^T-C0E-EC0+E² has rank exactly 4m+6 over Q. For a basis U of im E (rank t=2m+2), the columns [1,w,U,C0U] are independent: choose points outside all selected polar lines and removed polar line/support to isolate the constant coefficient, then private points on each selected line outside all other selected lines/removed line/support, and finally a private point on the removed polar line. The column coefficient matrix is block diagonal (1,-1,[[S U^T U S,-S],[-S,0]]) for E=USU^T, S invertible, so rank=2+2t. At any other shift the rank is at least N-4m-6. Thus the previous nonsquare trace-rank lower bound holds at all nonsquare positive integer shifts for large q (even nullity follows from rational symmetric C), but (2) fails since its LHS~D² and RHS=O_h(D^(3/2)). This separation is from the preceding rank bound, signed Gram tests and all walk moments, NOT from all other obstructions: the deleted polar neighbors themselves are an independent set of C on T, so the extension independence bound already fails. The large examples are symbolic rank/inequality certificates, not materialized enormous matrices.

## Verification boundary

Full graph-level proof mathematical; Furedi not formalized. Lean candidate verifies four scalar inequalities only after pinned checker acceptance. The local exact audit used 4560 labelled six-vertex C4-free graphs with maximum degree three (31920 rational/modular rank checks), nine larger actual controls, three materialized prescribed matrices and seven large symbolic exclusions. No actual control had a strictly positive left side of (2), although 8234+ instances exercise (3); this limitation is recorded rather than claimed away. No canonical root proof or publication submitted.
