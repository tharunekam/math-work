# Signed differences of common-host defects

Continuation of MASS-TWELVE-DEFECTS.md at 713253f096459701861695573ea5d92e2e6e4c62. All geometry remains conditional on W102's regular ternary translation model for MO 460505. The original geometry and constructive reservations remain with W102 and prior contributors.

## Signed difference obstruction

Retain the notation f_s=e+g_s, f_t=e+g_t, with g_s and g_t disjointly supported and values 0,1,2. Both f_i are 3-divisible in the sense of the preceding divisibility theorem, and their total masses are multiples of 3. The residue of any integer linear combination of the f_i, taken pointwise in {0,1,2}, is therefore also 3-divisible with total mass a multiple of 3. In particular the two orientations of the signed difference f_s-f_t=g_s-g_t are 3-divisible independently of e. Write x,y,z,w for the numbers of double and single g_s and double and single g_t points, respectively. The first signed residue has x+w doubles and y+z singles; the opposite residue interchanges these numbers. This uses disjointness of the pure supports.

For any such nonempty reduced divisible multiset with d double and s single points, put n=d+s and N=2d+s. The projective points have rank r>=3: ranks at most 2 force all multiplicities divisible by 3 as previously shown. Also r<=5 in the quotient. Choose a full-row-rank representative matrix G on the n support points and let D be diagonal with entries 1 and 2 equal to their multiplicities. Divisibility of outside masses gives GDG^T=0 by polarization, so 2r<=n by nondegeneracy. Distinctness requires n<=(3^r-1)/2. If n=2r, the row space is maximal totally isotropic, and the determinant square class of D is (-1)^r. To see this, extend a basis of the isotropic space to a basis of the ambient space, with the last r basis vectors chosen to have identity pairing with the first r. The Gram matrix in that basis has blocks [0,I;I,B], determinant (-1)^r, independent of B. Change of basis multiplies the determinant by a nonzero square. Over F3 det D=2^d and nonzero squares are 1, hence d=r mod 2.

If r=3, all support lies in PG(2,3). Let h_j count lines of weight j. Every line weight is divisible by 3 because N and the outside mass are divisible by 3. Each line has 4 points, so only j=0,3,6 occur. Counting point-line incidences and ordered pairs gives
    h0+h3+h6=13,
    3*h3+6*h6=4*N,
    9*h3+36*h6=N^2+3*(s+4*d).
Thus h6=(N^2-9*N+6*d)/18, h3=(4*N-6*h6)/3 and h0=13-h3-h6 must be nonnegative integers. All constraints also apply to the opposite residue, interchanging d and s. For reduced masses <=12 impose the prior necessary pattern lists as well. The same restrictions apply separately to the pointwise residues of f_s,f_t, even when their original masses exceed twelve.

## Exact regression

The companion signed-defect-residues.mjs independently regenerates the previous 281 quadruples and 5279 split profiles. The signed-difference conditions alone retain 5153 splits. Enforcing the residual allocation simultaneously for both labels, including when one or both masses exceed twelve, retains 5147 splits. Within each group of charts with identical (g_s,g_t), residual allocations can be sorted nonincreasingly without losing a multiplicity profile, because the test depends only on the two multisets and the earlier a=9 constraint. As before E extra anonymous zero-defect charts suffice to represent all possible allocations of E units; this is a relaxation, not a geometric search. Every one of the 281 quadruples still has a surviving split; the weight bound is not improved. In total 132 split profiles are excluded by the new necessary conditions.

The code was executed in a JavaScript runtime. The finite-field argument above is independent of the integer profile calculation. No realization, full geometric Lean theorem, root solve or upstream filing is claimed. Independent owner review is required. The preceding arithmetic MassTwelveDefects module passed native run 48937571940, whose exact compiler evidence is archived in native-48937571940.json.
