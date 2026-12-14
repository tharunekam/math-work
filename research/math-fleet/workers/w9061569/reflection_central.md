# Sharp central reflection support

This strengthens reflection_paths.md, using the same alternating-path decomposition and actual graph raw spectral budget. It does not claim a graph realization or solve the prize root.

## Weighted family

For integer m>=1 define D_m=(4m^3+2m)/3, U_m=D_m/2-m, V_m=D_m/2. The previous support with slopes m(m-1), m(m+1), both touching F(m), gives
F(l)>=2l m^2-D_m+2m|l-m|
for integer l>=0, by taking the larger affine support. This also follows directly from the two nonnegative consecutive-integer products in ReflectionCentral.lean.

For the even colour-1 type, F(l)+2l >= 2l m^2-D_m+2m: indeed 2m|l-m|+2l>=2m, separately l<=m and l>=m. For odd lengths, average the centered bounds at l,l+1; |l-m|+|l+1-m|>=1 gives F_odd >= (2l+1)m^2-D_m+m. Recall that even colour-0 paths have two unmatched R_1 slots, even colour-1 paths have two R_0 slots, and odd paths one of each. Consequently the finite weighted family is

    E >= m^2 n - U_m S_0 - V_m S_1.

Here E=4 sum (|mu|-h)^2 on any finite multiset with |mu|>1. All constants U_m,V_m are nonnegative. Transfer to actual C4-free min-degree graphs as in reflection_paths.md using the O_j(N/sqrt(d)) outlier removal and the raw energy upper bound. For any submultiset density b, limiting mean degree surplus alpha and unmatched fractions s0,s1,

    U_m s0 + V_m s1 >= m^2 b - sigma + 2 alpha,
    max(s0,s1) >= (m^2 b - sigma + 2 alpha)_+ / ((4m^3-m)/3).

At the nearest bands take m=2, b=1, sigma=3/2. Thus 4s0+6s1>=5/2+2alpha and max(s0,s1)>=1/4+alpha/5. This improves 45/188 and is optimal from just the multiset/path raw-energy budget. All earlier weighted and unsigned inequalities remain available (some are stronger at other energies or for asymmetric s0,s1).

## Sharp abstract controls

For any m take one length-2m even colour-0 path with l=m repeated offsets centered at -(m-1)/2, plus one length-2m even colour-1 path with endpoints centered at -m/2 and interior repeated twice. The magnitude residue classes differ by half an integer, so no unintended reflected pairs are possible. Both paths attain their minimum variance; n=4m, S0=S1=2, E/n=(2m^2+1)/6. The centered inequality is equality. In particular m=2 gives raw energy 3/2 and max unmatched 1/4.

An even stronger boundary warning: these sharp constants cannot be improved just by requiring the spectra to consist of complete conjugate sets of algebraic integers. For d=n^2+1 with n>=2, consider the product of four monic integer quadratics

    (X^2-X-d)(X^2+X-d)(X^2-d)(X^2+2X+1-d).

All four factors are irreducible and mixed sign: d is nonsquare and 4d+1 is strictly between (2n)^2 and (2n+1)^2. The roots of the first two factors form the even colour-0 length-4 path with H=sqrt(d+1/4) in place of h=sqrt(d); the last two form the even colour-1 length-4 path. Because 0<H-h<1/2, there are no cross reflections, and S0=S1=2 among eight roots. The exact total raw energy sum (d-mu^2)^2/d is 12+4/d: each of the first two factors contributes 2+1/d using mu^2-d=+/-mu, the third zero, and the fourth 8+2/d. Hence E_raw/n -> 3/2 and max unmatched=1/4 exactly. This is not an adjacency spectrum of a graph (its total trace is -2). No graph realization is claimed. The remaining route to a contradiction must use additional signed graph moments, incidence, or constraints beyond raw energy and full conjugate multiplicity.

The prior finite support proofs and graph-to-multiset transfer remain mathematical; the five supporting central scalar and finite-sum theorems are checked separately.
