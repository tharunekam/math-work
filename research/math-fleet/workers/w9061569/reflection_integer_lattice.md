# Integer-lattice debit for alternating spectral reflections

Assignment Erdos552.erdos_552.parts.ii. This is a partial mathematical result for actual minimum-degree graphs, not a proof of the prize root. It strengthens the previous reflection_central.md and reflection_quartic.md without repeating the old path or raw-energy bound as new. The new ingredient is the integral magnitude lattice, including the extra odd-path variance debit.

## Statements

Let h>0, r=dist(h,Z) in [0,1/2], k(r)=4 min(r,1/2-r)^2. For any finite multiset X of real numbers of absolute value >1, write n=|X|, I=number of integral copies, S0,S1=unmatched copies in maximum pairings under R0(x)=-x, R1(x)=-1-x, respectively, and E=4 sum_X (|x|-h)^2. For every positive integer m, put V_m=(2m^3+m)/3 and U_m=V_m-m. Then

    E >= m^2 n - U_m S0 - V_m S1 + k(r) I.                  (1)

In addition, for a multiset consisting entirely of integers,

    E >= (4+4r^2)n - 4 S0 - (4+8r) S1.                     (2)

No graph assumption is required for these finite inequalities. They also apply separately to the integral submultiset, since both reflections preserve integrality in both directions.

For an actual simple C4-free graph of minimum degree at least d, at order N=(d+j)^2+floor((d+j)/2)+eta with fixed j>=0 and eta=0,1, let alpha_d be mean degree surplus above d, sigma=2j+3/2, h=sqrt(d), r_d=dist(h,Z). For any selected nonprincipal spectral submultiset of size b_d N, containing i_d N integral copies, normalize its two unmatched counts as s0_d,s1_d. For every fixed m,

    U_m s0_d + V_m s1_d >= m^2 b_d + k(r_d) i_d - sigma + 2 alpha_d - o_j,m(1).      (3)

For the full nonprincipal spectrum (b_d=1-1/N), at the nearest bands (j=0), q_d=max(s0_d,s1_d) therefore satisfies

    q_d >= 1/4 + alpha_d/5 + k(r_d) i_d/10 - o(1).          (4)

If r_d -> 1/4, then liminf(q_d-alpha_d/5-i_d/40) >=1/4. In particular approaching the previous sharp 1/4 boundary forces i_d -> 0 along these infinite degree progressions. Example: d=a^2+floor(a/2) as a tends to infinity has r_d ->1/4. More generally (3) at each fixed offset adds i_d/4 in the limit on that degree progression.

From (2) applied to the integral submultiset of the full spectrum,

    (8+8r_d) q_d >= (4+4r_d^2)i_d - sigma + 2 alpha_d - o(1).     (5)

If i_d ->1 and j=0, then liminf q_d >= sqrt(13/8)-1 (~0.2747548784), uniformly over arbitrary degree residues. At r_d ->0 this improves to 5/16, and at r_d ->1/2 to 7/24. These are necessary unmatched fractions, not nonexistence of arbitrary integral-spectrum witnesses.

## Path shapes and energies

Use the existing maximum-matching decomposition from reflection_paths.md. On |x|>1 the two reflections have no fixed points, their union is an alternating union of paths, and no cycles are possible because the composition is a translation by 1. Every integral component is wholly integral, and the other components contain no integral root.

A path with 2l copies of colour 0 at both ends has unmatched counts (0,2); its magnitudes are l consecutive values each twice. The colour 1 type has counts (2,0); its magnitudes are l+1 consecutive values with each endpoint once and interiors twice. For an odd path with n=2l+1 copies, counts are (1,1); the magnitudes are l+1 consecutive values, one endpoint once and all other values twice (or the reflected version). The singleton is l=0. These lists follow by applying R1 R0(x)=x-1 repeatedly; signs do not change within each alternating parity because all retained magnitudes exceed 1.

Write c for the mean magnitude in a path, and F(l)=2l(l^2-1)/3. The exact energies are
- colour 0 even: F(l)+4n(c-h)^2;
- colour 1 even: F(l)+2l+4n(c-h)^2;
- odd: (F(l)+F(l+1))/2 + l(l+1)/(2l+1)+4n(c-h)^2.

These are elementary sums of squares of consecutive integers; the last extra term is important.

## General integral debit, all m and all residues

By the earlier ReflectionCentral support, for integers l>=0,m>=1,

    F(l)>=2l m^2-(4m^3+2m)/3+2m|l-m|.

For even colour 1 use 2m|l-m|+2l>=2m. For odd paths average the supports at l and l+1 and use |l-m|+|l+1-m|>=1. Thus the continuous minimum already pays m^2 n-U_m S0-V_m S1. For an odd component this leaves the extra l(l+1)/n in the exact energy before considering c-h.

If an even component is integral, its center c is an integer or half-integer, so the distance |c-h| is at least min(r,1/2-r). Its entire lattice penalty is at least k(r)n.

For an integral odd component let n=2l+1, t=|r-1/4| and delta=|c-h|. Choose a nearest quarter or three-quarter integer h_* to h; |h-h_*|=t. Since n is odd and n*c is an integer, |c-h_*|>=1/(4n): multiplying by 4n gives a nonzero integer, congruent to an odd number modulo 4. Consequently n(delta+t)>=1/4. Put x=n*t, y=n*delta. We have n>=1, 0<=4x<=n, y>=0, x+y>=1/4. The scalar inequality

    (n-4x)^2 <= n^2-1+16 y^2                                (6)

follows in two cases. If x<=1/4, y>=1/4-x, and the difference after substituting the latter lower bound is 8x(n-1)>=0. If x>=1/4, 0<=n-4x<=n-1 and (n-1)^2<=n^2-1. Dividing (6) by 4n gives

    l(l+1)/n+4n delta^2 >= 4n(1/4-t)^2 = k(r)n.

The singleton case is included. This supplies the same per-integral-root debit for every component, even or odd. Nonintegral components retain the previous continuous support. Summation proves (1) for all m. ReflectionGeneralLattice.lean checks the odd-quarter integer exclusion, two-case inequality, odd-support combination, finite sum, and graph-budget arithmetic.

## Integral-only tilted plane

For (2) it suffices to pay a per-component affine support with slope 4+4r^2 and penalties 4,4+8r. Reflect the magnitude offsets if needed, so the fractional part of h is r in [0,1/2]. Even colour 0 centers are integer for l odd and half-integer for l even; the opposite holds for colour 1. At l=1,2 the exact minimal energies are respectively 8r^2, 4+16(1/2-r)^2 for colour 0, and 2+8(1/2-r)^2, 8+16r^2 for colour 1. At l=3 the continuous colour-0 energy is 16, enough since 24r^2-16r<=0.

For odd lengths 1,3,5, the respective minimum energies over both endpoint orientations and integer translations are
    4r^2, 8/3+12(r-1/3)^2, 56/5+20(r-1/5)^2.
The last two follow from centers congruent to +/-1/3 or +/-1/5 modulo integers; among these, the closest to r in [0,1/2] is the displayed positive fraction. The two inequalities ((z+a-r)^2,(z-a-r)^2) >= (a-r)^2 for any integer z and a,r in [0,1/2] follow from elementary product factorizations. ReflectionIntegerLattice.lean checks them over all integers and reals in the stated ranges.

For long paths use 4+4r^2<=5. Colour 0, l>=4, has F(l)>=10l-8 from l(l-4)(l+4)>=0. Colour 1, l>=3, has F(l)+2l>=10l-8 from (l-3)(l-1)(l+4)>=0. Odd l>=3 has (F(l)+F(l+1))/2=(2l^3+3l^2+l)/3>=10l-3 since the difference numerator is (l-3)(2l^2+9l-2)+3>=0. These lower bounds pay the tilted plane. The small cases checked above pay it directly. Sum to prove (2).

## Graph transfer, including irregular degrees

Every vertex v satisfies g_v(d-1)<=N-1, by uniqueness of length-two endpoints, hence g_v=d+O_j(1). Let alpha_d=mean(g_v-d). The exact fourth-trace identity tr(A^4)=2 sum_v g_v^2-sum_v g_v and tr(A^2)=sum_v g_v imply
    sum_all (d-mu^2)^2/d = N(d+2 alpha_d-1+O_j(1/d)).
The largest eigenvalue lambda is at least d+alpha_d by the all-ones Rayleigh quotient. Its contribution is at least ((d+alpha_d)^2-d)^2/d for large d. Subtraction, using N=d^2+(2j+1/2)d+O_j(1), yields the existing raw energy upper budget
    sum_nonprincipal (d-mu^2)^2/d <= N(sigma-2alpha_d+O_j(1/d)).
This only uses minimum degree, not regularity or a prescribed spectrum.

Remove copies with ||mu|-h|>sqrt(h), including any with |mu|<=1 for sufficiently large d. Since raw energy >= (|mu|-h)^2, the removed number is O_j(N/h). Deleting one copy changes each unmatched count by at most one (maximum matching size changes by at most one); the fixed-point convention is immaterial after the removal. For the retained roots the exact raw energy is (|mu|-h)^2(|mu|+h)^2/d, with the second factor 4+O(h^(-1/2)); thus E<=N(sigma-2alpha_d+o(1)). The selected integral and total counts change by o(N). Apply (1) and (2). For (5) the integral submultiset's unmatched counts are at most those of the full multiset, because the reflections preserve integrality. This proves (3)--(5) with errors uniform in the selected multiset for fixed j,m.

For the all-integral-density-one consequence, from (5) at sigma=3/2 obtain
    (8+8r)q >= 5/2+4r^2+2alpha
in any convergent limit. Let c=sqrt(13/8)-1, so c^2+2c=5/8. Then
    5/2+4r^2-(8+8r)c=4(r-c)^2>=0.
This proves the uniform lower bound. Evaluation at r=0,1/2 gives the stronger endpoint constants.

## Audit and limits

The first exact JS audit enumerates integral, nonintegral and mixed path controls in scaled integer arithmetic, and independently extracts the complete integer-root multiset of actual positive-minimum-degree C4-free graphs by BigInt Newton identities and exact synthetic division. Actual graphs include every labelled graph on 2..6 vertices satisfying the hypotheses, and cycle, star, friendship, Petersen controls. Some graph executions overlap isomorphism types. Integer selections need not be the whole spectrum or exclude the Perron root in these finite multiset tests; no synthetic control is a claimed large near-band realization. The companion general audit checks all weighted supports on a large range of m, lengths and residues, including sharp contacts at quarter residue. Both scripts and results are archived. The strict checker companions verify scalar/integer/finite-sum pieces, not the graph extraction or asymptotic transfer end-to-end.

At m=2, (1) strengthens the earlier unsigned full-spectrum central support by k(r)I. At interior residues it excludes the sharp reflection boundary for any positive-density integral submultiset. It does not exclude unrestricted spectra or establish universal forbidden orders; in particular spectra predominantly nonintegral can still satisfy these inequalities. No comprehensive external novelty claim or prize filing is made.
