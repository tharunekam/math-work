# Simultaneous reflection cancellation: alternating paths

Scope: W9061569 / Erdős 552(ii), G26. This continues G25's separate shifted-energy cancellation estimates (shifted_energy_complement.md), not the historical leave classification. All results here are necessary conditions for actual graphs; not a solution of the prize statement.

## 1. Finite multiset theorem

Let M be a finite real multiset all of whose elements have absolute value > 1, and let h be any real number. For c=0,1, make a maximum matching of root copies under the involution R_c(x)=-x-c; let S_c be the number of unmatched copies. The two matchings are chosen independently. Put n=|M| and E=4 sum_{x in M} (|x|-h)^2.

Their union is a two-edge-coloured graph of maximum degree two, with alternating colours. There are no loops or parallel edges: a common edge of both colours would give x+y=0=1. An alternating cycle of length 2k would apply R_1 R_0 or R_0 R_1 k times, hence translate its starting value by a nonzero integer. Thus the union is a disjoint union of paths, including singletons. If C is the number of components, S_0+S_1=2C (count the two unmatched slots per path).

Every edge flips signs. Along a path the absolute values stay equal at colour 0 and change by 1 at colour 1. All the changes at colour 1 have the same direction, since traversing successive colour-1 edges starts with the same sign. Up to reversing the path and negating/translating its centred magnitude coordinate, the following lists exhaust the possibilities for a path:
* length 2l, starts and ends with colour 0: l successive values a,a+1,...,a+l-1, each repeated twice;
* length 2l, starts and ends with colour 1: endpoints a and a+l once, interior values repeated twice;
* length 2l+1: l successive values repeated twice, and one final singleton a+l.

Writing F(l)=(2/3)l(l^2-1), their respective minimum contributions to E are
F(l), F(l)+2l, and (F(l)+F(l+1))/2 + l(l+1)/(2l+1).
The formulas follow by completing the square using sums of consecutive integers and squares. For the first type the exact excess over the minimum is 8l(a+(l-1)/2)^2; for the second it is 8l(a+l/2)^2; for the third it is 4((2l+1)a+l^2)^2/(2l+1). The formulas cover a singleton at l=0. The difference of the third minimum from k(k^2-4)/12 (k=2l+1) is (8l^2+8l+1)/(4(2l+1)) > 0.

For every positive integer m set A_m=m(m+1) and B_m=(2/3)m(m+1)(2m+1). The even path support inequality follows from
F(l) - 2l A_m + B_m = (2/3)(l-m)(l-m-1)(l+2m+1) >= 0
for nonnegative integer l. Averaging the support at l,l+1 handles odd paths; the other even type costs still more. Summing gives
E >= A_m n - (B_m/2)(S_0+S_1).                       (1)
Also by the cubic lower bound on each path and Jensen, for n>0,
E >= (n^3/C^2 - 4n)/12.                              (2)

## 2. Weighted nearest-band sharpening

For m=2 the even colour-0 type costs at least 6k-20, with both unmatched slots of colour 1. The even colour-1 type has both unmatched slots of colour 0 and costs at least 6k-16, since
F(l)+2l-12l+16=(2/3)(l-2)(l^2+2l-12) >= 0 (integer l>=1).
For l=1,2 check directly; for l>=3 the second factor is positive.

The odd type has one slot of each colour and costs at least 6k-94/5. Multiply its minimum minus 6k+94/5 by 2l+1; the resulting expression is
(4/15)(l-2)(5l^3+20l^2-40l-24).
This is nonnegative for integer l>=0: test l=0,1,2; for l>=3 write the second factor as 5(l-3)^3+65(l-3)^2+215(l-3)+171.
Thus all path types obey, summing their slots,
E >= 6n - (44/5)S_0 - 10S_1.                         (3)

These finite multiset statements do not need an adjacency matrix. Equality controls: 7 length-4 colour-0 paths with magnitude offsets (-1/2,+1/2), repeated twice per path, and 2 length-6 colour-0 paths with offsets (-1,0,+1), repeated twice, have n=40, (S_0,S_1)=(0,18), E=60, attaining (1) at m=2. Distinct magnitude residue classes prevent undesired edges between the two types. One length-5 path with values h+4/5,-h-4/5,h-1/5,-h+1/5,h-6/5 has (S_0,S_1)=(1,1), E=56/5, attaining the odd contribution in (3). These spectra are abstract rational multisets, NOT graphs.

## 3. Actual graphs and outlier-safe transfer

Let G be any simple C4-free graph of minimum degree >=d at N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0 and eta in {0,1}. Write sigma=2j+3/2, degree surplus u_v=deg(v)-d and alpha=N^{-1} sum u_v. The disjoint two-walk endpoint count sum_{w~v}(deg(w)-1)<=N-1 implies max degree D<= (N-1)/(d-1)=d+O_j(1) for d>1. Thus alpha and N^{-1}sum u_v^2 are bounded uniformly.

Let lambda be the largest adjacency eigenvalue (lambda>=d+alpha by the all-ones Rayleigh quotient), remove one copy of it, and put f_mu=(d-mu^2)^2/d for other roots. Use the exact C4-free identity tr A^4=2 sum deg(v)^2 - sum deg(v). Expanding the trace,
sum_nonprincipal f_mu =
[ N(d^2+2d alpha+2 mean(u^2)-d-alpha) - (lambda^2-d)^2 ]/d.
Since (lambda^2-d)^2 >= ((d+alpha)^2-d)^2, expansion at N=d^2+(sigma-1)d+O_j(1) gives
N^{-1} sum_nonprincipal f_mu <= sigma-2alpha+O_j(1/d).       (4)

For ANY submultiset M_d of nonprincipal roots (including the roots of a selected collection of irreducible factors, counted with multiplicity), define S_c before removing outliers to count unmatched root copies in exact R_c pairings internal to M_d. Copies fixed by a reflection may pair with distinct identical copies; this convention differs by at most the number of deleted outliers. With h=sqrt(d), discard those roots with ||mu|-h|>sqrt(h). Because f_mu=(|mu|-h)^2(1+|mu|/h)^2 >= (|mu|-h)^2, (4) shows there are O_j(N/h)=o(N) such roots. On the retained multiset, |mu|>1 for sufficiently large d and f_mu >= (2-1/sqrt(h))^2 (|mu|-h)^2. Delete the removed vertices from each original matching: at most one edge of either colour per removed copy, so its new unmatched count is at most S_c+o(N); maximum rematching only improves that count. The path inequalities therefore transfer with o(N) error:
sum_{mu in M_d} f_mu >= A_m |M_d| - B_m(S_0+S_1)/2 - o(N),
sum_{mu in M_d} f_mu >= 6 |M_d| - (44/5)S_0 - 10 S_1 - o(N).
Here m is fixed; no degree bound on the selected characteristic-polynomial factors is needed.

On a subsequence with |M_d|/N -> b, alpha -> alpha0 and S_c/N -> s_c, (4) yields
(B_m/2)(s_0+s_1) >= A_m b - sigma + 2 alpha0,
(44/5)s_0 + 10s_1 >= 6b - sigma + 2 alpha0.                 (5)
The cubic/Jensen bound (2), together with truncation, yields, when b>0,
(s_0+s_1)/2 >= b^(3/2)/sqrt(12(sigma-2alpha0)+4b).
If b>0 and the left side tends to zero, use the fixed-m support inequality with m so large that A_m b>sigma; this also proves the strict positive-density obstruction without division.

Take M_d to be the full nonprincipal spectrum. For j=0, (5) gives
s_0+s_1 >= 9/20 + alpha0/5,
max(s_0,s_1) >= (9/2+2alpha0)/(94/5) >= 45/188.
The prior separate-shift bound max>=1/(4sigma) was 1/6 at j=0. This is a complementary exact matching argument; the prior signed-moment bounds themselves are preserved. For arbitrary j the unweighted support gives max >= max_{m>=1}(A_m-sigma)_+/B_m. At fixed j this is positive and scales as 1/sqrt(sigma) as j increases. In particular the cubic estimate gives max >= 1/sqrt(12sigma+4).

For a collection of mixed-sign nonlinear irreducible factors (possibly with the principal root omitted), the same inequalities apply to its own internal matches. Integer shifts/reflections map monic irreducible integer polynomials to monic irreducible integer polynomials (normalize the leading sign); roots match exactly only when the reflected factors occur, except that a reflection-stable factor can pair internally. Thus a positive-density collection cannot be asymptotically closed, in multiplicity, under both reflections. This does not force positive energy for each mixed-sign factor individually: x^2-d can have zero raw energy, but it cannot be closed under the second reflection. We do not claim unmatched roots necessarily lack a partner outside the selected collection.

## 4. Limitations

No universal nonexistence at the chosen Ramsey orders has been proved, and no new claim of external novelty or prize eligibility is made. This advance bounds simultaneous exact algebraic spectral symmetry, not arbitrary approximate symmetry. The graph-to-multiset and asymptotic steps above are ordinary mathematical proofs; the separate ReflectionPaths/ReflectionWeighted Lean modules cover finite algebraic identities and endpoint budget inequalities. The Python audit uses exact integer/rational arithmetic, including polynomial gcd and Sturm root counts for small actual graphs, and explicitly separates synthetic multiset controls from graph realizations. The positive finite RHS graph controls are disjoint unions of low-minimum-degree stars, not large near-band graphs.
