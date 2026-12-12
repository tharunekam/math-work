# Square-degree algebraic factor mass (G25)

Scope: a necessary condition on characteristic-polynomial factors of genuine C4-free minimum-degree graphs, not a root proof. This is independent of the preceding opposite-sign cancellation bounds. W103's existing regular-factor reduction and rounded-cut attribution are unchanged.

## Exact matrix theorem

Let A be a symmetric integer N by N matrix, with real eigenvalues, and remove one largest eigenvalue lambda0. Let m be a positive integer, d=m^2, U(lambda)=lambda^2-d, E=sum U^2 and T=sum lambda U, sums over the remaining list. Set R=sqrt(N E).

Factor the monic integer characteristic polynomial over Q. Mark as bad each remaining root of a mixed-sign irreducible factor (with multiplicities). Also mark all remaining roots of the irreducible factor containing the removed root if that factor has degree >1; the purpose is not to assume the incomplete list of conjugates has integral norm. If that factor is linear, its remaining copies are complete and are treated normally. All unmarked factors thus contain complete root lists and are weakly one-sign. Let B be the bad multiplicity. Remove the exact roots +/-m from the good list, since they contribute zero to E and T. Let G denote the remaining good root list, of size n_g. For each complete good factor f choose sign s=+1 for nonnegative roots and -1 for negative roots; the zero factor may choose +1. Define P as the product of |f(s m)| with factor multiplicities. P is a positive integer (empty product 1).

Then
    d B >= 2 |T| - E + 4 d log(P) - 7 sqrt(N E).
In particular the same bound holds with log(P) dropped. For a rational largest eigenvalue the bad list is exactly the mixed-sign factor roots, not all nonintegral eigenvalues. For an irrational largest eigenvalue it includes the incomplete principal sector as well.

Proof: for each good root write a=|lambda| and x=a-m; a>=0, x!=0. Put y=(a^2-m^2)^2/(4m^2)>0 and z=2m/(m+a)>0. Since y z^2=x^2, log t<=t-1 gives
    2 log |x| <= y-1+2(z-1) <= U^2/(4d)-1+2|x|/m,
where (m-a)/(m+a)<=|a-m|/m. Sum over G. Integrality of f(s m), and completion of all conjugate lists in G, give product |x|=P. Since m|x|<=|U| and sum|U|<=sqrt(N E)=R, the result is
    E_g >= 4d n_g + 8d log(P) - 8R.
Also Q_g=sum_G lambda^2 <= d n_g+R. The square (U +/- 2lambda)^2 gives
    2 |T_g| <= E_g/2+2Q_g,
so E_g-2|T_g| >=4d log(P)-6R. For the bad list (U +/- lambda)^2 gives E_b-2|T_b|>=-Q_b >=-dB-R. Exact roots +/-m contribute zero; add the two inequalities using the triangle inequality. This proves the stated bound. No irreducible-factor degree bound is required. Only the logarithmic scalar inequality, ratio, square bounds and aggregation are in the auxiliary Lean source, not the full factor extraction.

## Near-square minimum-degree graphs

Let G be simple C4-free, min degree d=m^2 and order N=(d+j)^2+floor((d+j)/2)+eta, j fixed, eta=0 or 1. Put g_v=deg(v), r_v=g_v-d, alpha=mean(r_v), beta=(N-1-d(d-1))/d, rho=tr(A^3)/(Nd). Leave adjacency L indicates distinct pairs with no common neighbor.

The exact identity is A^2=J+diag(g-1)-L. The row identity ell_v=N-1-sum_{u~v}(g_u-1) gives max g=d+O(1), max ell=O(d). In particular alpha=O(1). Write M=diag(r-1)-L, so A^2-dI=J+M and ||M||_op=O(d). All nonprincipal squared eigenvalues of A are O(d) by min-max on the codimension-one subspace perpendicular to the all-ones vector. The positive Perron eigenvalue lambda0 lies in [d,d+O(1)] and is the unique eigenvalue of maximal absolute value for all sufficiently large d. Let Q project off its eigenvector and u=N^(-1/2)1. Since ||(A-dI)u||=O(1), expansion in an eigenbasis gives ||Qu||=O(1/d). Thus ||QJQ||_F=N||Qu||^2=O(1). Compression QMQ loses at most 2||M||_op^2=O(d^2) of squared Frobenius norm (in an orthonormal eigenbasis of Q, remove one row and one column). The cross term with QJQ is O(sqrt(Nd))=O(d^(3/2)), so
    E = ||Q(A^2-dI)Q||_F^2 = ||M||_F^2+O(d^2)
      = sum ell_v + O(d^2).
The degree ledger gives sum ell_v = Nd beta -(2d-1)sum r_v-sum r_v^2. Hence E/(Nd)=beta-2alpha+O(1/d). Also T=tr(A^3)-lambda0^3+d lambda0, so T/(Nd)=rho-1+O(1/d). (A has zero diagonal.) As every original edge is in at most one triangle, 0<=rho<=1.

It follows, uniformly for fixed j, that
    B/N >= 2(1-rho)-beta+2alpha + 4 log(P)/N - O(d^(-1/2)).
Here beta=2j+3/2+O(1/d). Thus for triangle-free regular square-degree witnesses at the nearest band B/N>=1/2-o(1). More generally if rho<=r<1/4 there, B/N>=1/2-2r-o(1). This excludes integral adjacency spectra, and even spectra made entirely of complete same-sign irreducible factors. For irregular witnesses the principal factor qualification is essential. At other fixed offsets the bound is useful when degree surplus brings beta-2alpha below 2(1-rho). This is not an exclusion of all witnesses.

The norm term also gives an independent restriction: 4 log(P)/N <= B/N-2(1-rho)+beta-2alpha+O(d^(-1/2)). Thus near equality in the unweighted mass bound forces log(P)=o(N).

## Finite regular certificate

For square d=m^2 with m>=100, nearest band eta=0 or 1, suppose regular and tr(A^3)<=Nd/10. Let k=N-1-d(d-1). Then E=N(k+1)-(k+1)^2 exactly; T=tr(A^3)-d^3+d^2. We have k+1=d+floor(d/2)+eta<=1.5d+1, hence E<=1.501 Nd. Also d^2/N>=1-1/d, d/N<=1/d, whence T/(Nd)<=0.1-(1-1/d)+1/d<=-0.899. Since m>=100 and sqrt(1.501)<1.25, R<=Nd/80. Substitution gives B/N>= -1.501+2(0.899)-7/80=0.2095>1/5. The top eigenvalue is d, an integer, so B counts actual mixed-sign factors. No eigenvalue approximation is used.

## Scope and controls

Exact Python checks use integer characteristic-polynomial factorization, rational root-isolating intervals, Newton sums, and rational upper bounds for the logarithm (atanh series), with radical inequalities certified by squaring. Positive controls include small genuine graphs and incidence/polarity graphs. The synthetic polynomial profiles are not graph realizations. No large nearest-band realization is claimed, no global novelty claim is made, and the exact Ramsey target remains open.

## Stronger principal-factor correction (supersedes the exception above)

The incomplete principal sector need NOT be counted as bad if its irreducible factor is one-sign. This is important for genuinely irregular witnesses.

Redefine B to count only nonprincipal roots of mixed-sign irreducible factors. Keep all remaining one-sign roots except exact +/-m in G. Use complete factor norms as before, except for an irreducible one-sign factor f of degree >1 containing the removed root: include the full norm of that factor in the positive integer numerator P, and put h=|lambda0-s m|>0 (s is the common sign); remove that one root from the list. If the removed root is rational, use the remaining linear-factor multiplicity and h=1. If the removed root belongs to a mixed-sign factor, h=1 as well. Thus the exact product over G is P/h, not necessarily an integer. The logarithmic argument did not use integrality except to establish its lower bound. Replacing log(P) by log(P/h) throughout gives
    d B >= 2|T|-E+4d log(P/h)-7 sqrt(NE).
If H>=max(1,h), then log(P/h)>=log P-log H>=-log H. This costs at most 4d log H in the exact inequality, regardless of the degree of the principal irreducible factor.

For min-degree witnesses as above, lambda0<=D=d+O(1), so H=max(1,D+m) suffices and log H=O(log d). This term divided by N is negligible. Hence the stronger inequality
    B/N >= 2(1-rho)-beta+2alpha+4 log(P)/N-O(d^(-1/2))
now holds with B counting only genuine mixed-sign irreducible-factor roots, for both regular and irregular witnesses. No principal-factor exception and no bounded-degree hypothesis on irreducible factors remain. In particular at nearest band, B/N >= 1/2-2rho+2alpha-o(1). This also forces a linear mass of nonintegral eigenvalues when the right side is positive. A rational root is a linear factor and cannot have mixed signs.

Genuine positive control for the incomplete same-sign principal factor: take a Petersen graph on labels 0..9 and a second 10-cycle in order (0,2,4,1,3,5,6,7,8,9), with disjoint corresponding internal edge sets. Match the corresponding labels across the two graphs. The result is a C4-free connected irregular graph of order 20 and degrees 3,4. A cycle of length four crossing the matching would need two cross edges and an internal edge in both graphs on the same labels, impossible. The two-cell equitable quotient is [[3,1],[1,2]], whose eigenvalues are (5 +/- sqrt(5))/2, both positive; the larger is the Perron root by a strictly positive lifted eigenvector. Thus the original exception was a real issue, and the revised exact audit checks the one-sign irrational principal correction on this graph as well as synthetic polynomial controls. This graph is not a large Ramsey-band witness.

The first audit intentionally marked the incomplete sector as bad; the second uses the corrected definition and a rational upper bound on log(P/h) from root isolation. Both are archived, with overlapping graph collections. The additional Lean module verifies the weighted aggregation and logarithmic denominator budget; factorization and asymptotic graph extraction remain mathematical.

## Stronger conclusion after exact opposite-sign cancellation

For the Ramsey-scale graphs above, the top adjacency eigenvalue is eventually unique in absolute value. Define the monic reflection of a monic irreducible integer factor f by f#(x)=(-1)^deg(f) f(-x). This preserves irreducibility. When f and f# are distinct, remove min(e_f,e_f#) copies of both; if f=f# remove the entire factor. Also discard zero roots. This exactly cancels the nonzero opposite-sign eigenvalue pairs. The principal sector does not interfere: for an irrational top root lambda0, its factor cannot equal its reflection or coexist with its reflected factor, since that would place -lambda0 in the spectrum. For rational lambda0, remove its linear factor first. Thus the remaining nonprincipal root list again consists of complete integral factors with at most the same one-sign incomplete principal factor. The norm proof and logarithmic denominator correction apply to that list verbatim.

Write E_c for the sum of U^2 over the discarded roots, E_u=E-E_c, B_u for the remaining mixed-sign irreducible-factor root multiplicity, and P_u/h for the norm of the remaining one-sign root list. Because lambda U(lambda) is odd and zero at lambda=0, its sum T is unchanged by cancellation. Consequently
    d B_u >= 2|T|-E+E_c+4d log(P_u/h)-7 sqrt(N(E-E_c)).
In the fixed-offset Ramsey regime,
    B_u/N >= 2(1-rho)-beta+2alpha+E_c/(Nd)+4 log(P_u)/N-O(d^(-1/2)).
In particular square-degree triangle-free regular nearest-band witnesses require B_u/N>=1/2-o(1), not merely a linear mass of mixed-sign factors before cancellation. Such a witness cannot have its mixed-sign factors all reflection-invariant or paired with their reflected factor at equal multiplicity. For square regular d>=10000, either nearest band, tau<=Nd/10, the preceding finite certificate also gives B_u>=N/5. The argument does not require bounding irreducible-factor degrees.

For a further check, apply the same method to the integer matrix A+I with reference d=m^2; principal absolute-value uniqueness holds for all sufficiently large d. For fixed shift 1, the first two normalized moments become T'/(Nd)=rho+1+O(1/d) and E'/(Nd)=beta-2alpha+4rho+O(1/d), by expanding U' = U+2lambda+1 and using sum lambda= -lambda0, sum lambda^2 = Nd+O(d^2), and sum U = O(d^2). Hence its remaining mixed-sign-factor mass also satisfies B'_u/N>=2(1-rho)-beta+2alpha+E'_c/(Nd)+4 log(P'_u)/N-O(d^(-1/2)). This is a complementary constraint on reflection around -1 in the original adjacency spectrum. It does not show these two reflection conditions are mutually impossible.

Exact cancellation audit: 97 genuine graphs (88 irregular), 154 reduced-factor checks, 51 graphs with strict cancellation, 14 with cancellation of mixed factors, 78 mixed-root multiplicities discarded across the controls. Twenty small graphs with irrational principal factor and reflected factor present were skipped for this particular audit, since they do not satisfy the needed top-sector condition; they are not counterexamples to the stated Ramsey-scale conclusion. Twenty-four synthetic integer polynomials exercise simultaneous distinct reflection pairs and self-reflecting irreducibles; all odd Newton sums are preserved exactly. The cancellation proof is mathematical and reuses the 11 verified scalar/logarithmic lemmas; it has not been formalized as a polynomial-factorization theorem in Lean.
