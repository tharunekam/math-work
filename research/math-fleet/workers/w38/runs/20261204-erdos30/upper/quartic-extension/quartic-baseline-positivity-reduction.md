# Full quartic positivity reduced to one genuine-baseline inequality

Status: ordinary derivation, not Lean checked. The constructions, bounds, and reduction below are proved. The final baseline inequality is OPEN. Even proving it would complete a degree-four relaxation countermodel, not solve Erdos30.

## 1. The variable-total family and its cubic repair

Use K=2^20, t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, N=n/2, m=B/2, k=tr, p=r/B. Use the small-amplitude or heavy-tail genuine laws from variable-count-pair-law-and-fourth-tails.md. Their site moments through degree3 agree. Their covariance C has exact kernel span{1,s}, s_i=(-1)^i, and

C >=p(1-p)I/8 on {1,s} perpendicular,
||C+||<=9/p.

The small-amplitude law has color-block counts in[3r/8,5r/8]. The actual r is large enough that after conditioning on one site the selected count is still at least3r/8. Therefore the earlier conditional-variance proof applies unchanged: before AP repair the two conditioned affine-square forms have gap at least p^2/(2048t^2) on their normalized coefficient space.

The colorwise AP repair also applies unchanged because genuine distinct triples lie in[p^3/8,2p^3]. Write

Delta_3=-u+RLu,
||u||<=4p^3,
||RLu||<=72p^3/(N-4),

with u supported on AP triples. It preserves both color margins, sets AP triples to zero, keeps all non-AP triples in[p^3/16,3p^3], and changes either conditional quadratic form by at most200p^3. Since1/(2048pt^2)>511, both conditional PSD forms remain positive on the normalized space.

The following cumulant calculation checks that the conditional difference caps also survive the modified block-count law.

## 2. Uniform cumulant formulas for the color populations

For a fixed partition there are2t color populations of size m. Let their selected counts have mean mu=mp=r/2, covariance matrix Gamma, and zero central joint moments of total degree3. The last property follows from the independent sign-symmetric Z andY laws and is unchanged by the tail choice.

The covariance matrix has

Gamma_jj=sigma^2/4+nu<=9mu/16,
sum_(l!=j)|Gamma_jl|=3nu-sigma^2/4<=2mu.

For three distinct sites, direct falling-factorial expansion gives these central third moments:

- all in population j:
  (1-2p)[2mu(1-p)-3Gamma_jj]/[m(m-1)(m-2)];
- two in j and one in l:
  -(1-2p)Gamma_jl/[m^2(m-1)];
- three different populations: zero.

For the first identity, E(R)_3=(mu)_3+3(mu-1)Gamma_jj. For the second, E[(R_j)_2 R_l]=mu^2(mu-1)+mu Gamma_jj+(2mu-1)Gamma_jl. Subtracting p^3 plus p times the three pair covariances proves the formulas.

In particular every distinct-site cumulant has absolute value at most64p/B^2.

For a fixed difference graph, p times its covariance-weighted degree vector is at most(2+9/4)p^2 at each site: positive covariance entries are the diagonal and opposite-parity cross-block entries, with n beta_s<=9p/8. Endpoint corrections total at most2beta_s<=p^2/4. Summing cumulants over that graph costs at most

64n p/B^2=(64/K)p^2<=p^2/4.

Thus Cov(X_z,P_d)<5p^2. Combining the retained capacity R_d<=1-14p with the at most200p^3 AP-row repair gives both conditional difference caps exactly as in the previous cubic note.

This proves that the variable-total family has all the previous cubic properties; the heavier fourth tails do not change them.

## 3. Nonnegative quartic completion for either tail choice

For the small-amplitude genuine law, distinct fourth moments lie in[p^4/16,3p^4], so the previous quartic discrepancy bound180p^4 and residual repair bound737280p^4 apply.

For the heavy-tail law, color-block counts lie in[r/4,3r/4]. For four selected sites every sequential factor is between p/4 and3p/2, so

p^4/256<=m_Q<=6p^4.

Mask forbidden four-sets and apply the same allowed color-margin inverse. The target third margins use the SAME repaired cubic moments. On a non-AP triple the discrepancy is bounded by

Np*72p^3/(N-4)+12*6p^4<=216p^4.

Hence the fourth correction is at most3240p^4/(N-183) entrywise. Since N>=2^21, this is at most p^4/512. The allowed completed fourth moments therefore lie in[p^4/512,7p^4], and every forbidden fourth moment is zero.

All local four-bit atoms remain nonnegative, now using p<=1/128:

- 1111: y_4>=0;
- 1110: zero when its triple is AP, otherwise at least p^3/16-7p^4;
- 1100: at least p^2/2-6p^3;
- 1000: at least p-6p^2-7p^4;
- 0000: at least1-4p-12p^3.

Thus a uniform bound for either tail choice is

||G(h)|| on the color-balanced pair residual space
 <=4096*216p^4=884736p^4,

where h is the added allowed-support fourth-margin repair and G places a four-set value in all its disjoint-pair entries.

## 4. The genuine cubic cross block on the pair residual space

Let H be the space of pair coefficients with zero color-specific vertex degrees:

sum_(j of color C,j!=i)f_ij=0 for every i,C.

Let Y0 be the genuine cross-covariance matrix between site variables and pair monomials. We prove

||Y0 restricted to H||<=25p/sqrt(B)<=25sqrt(t)p^2.

For a fixed partition, the general covariance identity is p C^P V f plus an endpoint term and the distinct-site cumulant term. The first part vanishes because Vf=0.

The endpoint term is(1-2p)sum_j C^P_ij f_ij. The color-constant cross-block covariance cancels by H. The remaining within-physical-block weights have absolute value at most alpha+beta_0+beta_s<=2p/B. This incidence matrix has absolute row sums at most2p and column sums at most4p/B, so its operator norm is below3p/sqrt(B).

For the cumulant matrix, use the formulas in section2. Its absolute row sums are at most12p:

- at most8p from both pair sites in the row site's color population;
- at most2p from both pair sites in another common population;
- at most2p from one pair site in the row population and one elsewhere.

Its absolute column sums are at most40p/B. For a pair in one color population, the same-population row sites contribute at most16p/m and the other populations at most4p/m; for a pair in different populations the bound is smaller. Therefore the operator norm is at most sqrt(480)p/sqrt(B)<22p/sqrt(B).

Adding the two bounds and averaging partitions proves25p/sqrt(B). The final inequality follows from B=tr(r-1/2)<tr^2.

## 5. Change in the cubic cross block and its Schur term

Let DeltaY be the change in Y0 from the cubic AP repair. The AP-supported part has absolute row sums at most4(n-1)p^3 and column sums at most12p^3, hence norm below7sqrt(n)p^3.

The dense RLu part has at most n rows and binom(n,2) columns, each bounded by72p^3/(N-4). For N>=36 its Frobenius norm is below115sqrt(n)p^3. Thus

||DeltaY||<=128sqrt(n)p^3<=192p^2,

using np^2=r/(r-1/2)<2. Every column lies in the range of C because the cubic color margins remain exact.

On H, the change of the Schur term is bounded by

||(Y0+DeltaY)^T C+(Y0+DeltaY)-Y0^T C+Y0||
 <=(9/p)[2*(25p/sqrt(B))*192p^2+(192p^2)^2]
 <=(86400sqrt(t)+331776)p^3.

This estimate is uniform over the tail choices because their moments through degree3 agree.

## 6. Intersecting-pair entries also change

The pair Gram entries at two intersecting pairs are cubic moments. Their change has at most six AP-supported entries per row, contributing at most24p^3. The dense part contributes at most2(n-2)*72p^3/(N-4). For our parameters the total row norm is below400p^3.

This term must be included in addition to the change in the cross-covariance Schur term.

## 7. Exact final reduction and the remaining inequality

Let w be the genuine pair-mean vector, Q0 the genuine raw pair Gram matrix, and

S0=Q0-w w^T-Y0^T C+Y0.

For a selected genuine fourth-moment baseline m4, let D_bad=G(P_bad m4), the matrix of its forbidden disjoint-pair entries. Let S_final be the Schur complement of the fully repaired moment matrix. On H,

S_final = S0-D_bad+E,

with

||E|| <=(86400sqrt(t)+332176)p^3+884736p^4.

The first term includes the cross-Schur and intersecting-pair changes; the second is the uniform allowed quartic-margin repair bound.

The final exact color-cardinality identities through degree4 make every quadratic constraint (Z_C-k/2)X_i orthogonal to all monomials of degree at most2. Hence their pair coefficient vectors, the color-specific vertex-incidence rows, are exact Schur kernels. Positivity of S_final is therefore equivalent to its positivity on H. The site block C is already PSD, and its range conditions hold.

Relative to the natural margin p^2/r, the first error term is bounded by

172800/sqrt(t)+664352/t,

because pr<=2/t. This tends to zero; for t>=2^44 it is below1/16. The remaining relative error is884736 r p^2, which also tends to zero because r p^2=1/[t^2 r(1-1/(2r))^2].

Thus the one remaining sufficient inequality is:

For some fixed eta>0 and all sufficiently large allowed t, for a specified genuine amplitude law,

f^T [S0-G(P_bad m4)] f
 >=eta(p^2/r)||f||^2 for every f in H.

This inequality has NOT been proved. The earlier unweighted arithmetic spectra do not establish it. If it were established, the displayed error bound would yield a full PSD quartic extension for large t, while all support, local-probability, exact-margin, and cubic conditions are already handled.
