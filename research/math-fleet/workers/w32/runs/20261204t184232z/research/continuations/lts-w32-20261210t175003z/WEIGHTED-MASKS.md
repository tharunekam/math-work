# Weighted arbitrary-copy masks and exact signed-gap obstruction (research only)

Resume generation 119 from the generation-118 median-gap and combined-gap arguments. The root is not proved.

## Weighted common-index masks

Let I be any finite subset of Z^r. Write D(I)= {|h-k| coordinatewise : h,k in I}. Then |D(I)| >= |I|, with no box, genericity or coordinate-independence hypothesis. Proof by dimension induction: in one dimension any two nonempty fibers P,Q of size >= t have at least 2t-1 signed differences (sort them and concatenate the strictly increasing boundary path), hence at least t absolute differences since each absolute value has at most two preimages. In dimension r, let I_t be the set of projected (r-1)-words having last-coordinate fiber size >=t. For every gap in D(I_t), some two corresponding fibers have >=t different absolute last-coordinate gaps. Summing over t (layer cake for the number of attainable last-coordinate gaps over each projected gap) gives |D(I)| >= sum_t |D(I_t)| >= sum_t |I_t|=|I|. Empty sets and r=0 are immediate.

Now take arbitrary variable quotas A_h,B_h of unit-base points in each multilevel copy h, with all base squared radii <= X. Let q_h=min(|A_h|,|B_h|), M_d=max_{|h-k|=d} min(q_h,q_k), with an empty max zero. For I_t={h:q_h>=t}, M_d>=t iff d in D(I_t). Thus sum_d M_d>=sum_h q_h, including arbitrary non-Cartesian identical masks (q_h=|A_h|=|B_h|). Only overlapping quota mass is asserted for unrelated masks.

For W(d)=prod p_j^d_j the generation-118 prime-power coset theorem gives at most F_d=2(floor(2 sqrt(X/W(d)))+1) same-label points in one pinned copy row: divide the coset by a Gaussian generator, count horizontal integer rows in the diameter interval, and intersect each with a circle (at most two points). For d=0 use the ordinary Gaussian lattice, W=1. If W>4X the row is injective. Since valuations separate actual gap categories, K >= sum_d ceil(M_d/F_d), strengthening each W>4X term to M_d. The minimum quota is only used to ensure a pin exists and that the other copy has at least M_d points. This is a lower bound on attained labels, not an envelope.

If all quotas <= n0 and N_T counts nonnegative integer gap vectors with W<=T, unique prime factorization gives N_T<=floor(T) (can instead count only smooth integers or attainable gap vectors). Consequently
    K >= sum_h q_h - n0*N_(4X).
For equal identical masks with n points per color, if N_T<=n/(2n0), then
    K/n >= 1/(8 sqrt(X/T)+4).
Indeed large-gap quota mass is >=n/2, and F_d <=4 sqrt(X/T)+2. For sequences with n/n0 -> infinity, choosing T=floor(n/(2n0)) gives the necessary scale X/((n/n0)*log n) -> infinity for a little-o root in this family. This is different from the full-box median result; neither claims to settle disjoint index supports.

## Signed differences, not just absolute fingerprints

Write g_h=prod delta_j^h_j conjugate(delta_j)^(c_j-h_j), N(g_h)=S. For any fixed unit base pair a,b, set c=a*conjugate(b) !=0 and rho_d=g_h*conjugate(g_k)/S for signed d=h-k. Then N(g_h*a+g_k*b)=S(N(a)+N(b)+2 Re(c*rho_d)). The rational complex number rho_d depends only on d, has norm one, and has Gaussian prime valuation d_j at delta_j and -d_j at its conjugate. Equal real parts of equal-norm nonzero complex numbers force equality or conjugation. Hence if two signed differences d,e have equal actual label, either rho_d=rho_e and d=e, or rho_d*rho_e=conjugate(c)/c. Since c is a unit at every buffer prime, the latter forces e=-d; then rho_e=rho_d^(-1), and c is real. Conversely d=e always gives equality, and e=-d gives equality when c is real. This is exact, not generic.

In particular choose r=2s, heights c_j=2. Color A varies heights 0,2 in the first s slots with second s slots fixed at 1; color B vice versa. Every cross pair has the same absolute gap (1,...,1), but for a fixed common unit base singleton the actual palette is 2^(r-1)=n^2/2. For fixed non-real c it is 2^r. Thus this extreme fingerprint compression alone actually makes a quadratic palette. The finite multiple-base masks test whether other base choices can introduce enough actual reuse. These complementary examples have a common norm divisor because the gap is constant; they are not asserted primitive. The separate sparse common-index examples have gcd one and variable quotas.

Further, fix an actual pin g_h*a and equal-radius opposite endpoints g_k*b and g_l*b' (N(b)=N(b')). Equal distances imply equality of endpoints or reflection about the origin-pin line: g_l*b'=(g_h*a)/conjugate(g_h*a)*conjugate(g_k*b). Unit valuations give l+k=2h coordinatewise. This rules out same-radius cross-sign collision except at reflected indices, irrespective of base-angle choices. Cross-radius collisions remain possible and are not excluded.

## Review and limitations

The exact BigInt experiment enumerates every mixed pair, checks actual prime valuations, gap label disjointness, signed gap classification, same-radius reflection, weighted lower bounds and circle row capacities. It exhaustively checks 225 one-dimensional fiber pairs and 511 two-dimensional same-index masks. All numerical primes are small diagnostics, not an asymptotic growing-weighted-mass construction. The prime-power row theorem is taken from generation 118. The fixed seed, eight small base points and replacement schedule are exploratory design choices. No external reviewer, no root proof, and no claim of historical novelty. The next genuinely open direction is unrelated masks with varying base radii and coordinated collisions across signed gap vectors, or a construction not based on multiplicative buffer copying.
