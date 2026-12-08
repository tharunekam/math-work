# Odd-characteristic plane-null support: antipodal packing and exact weight-147 exclusion

**Scope.** Unrestricted necessary conditions for three-point lines in MO 460505. No representability, translation, symmetry, or finite model is assumed. This is not the registered existence theorem or a Lean acceptance.

## Theorem

Use the parameters and integral line-incidence theorem from PLANE-INCIDENCE-LATTICE.md (immutable revision 1d980f958cac9817d1c924453697ab4833af0f9a). Thus s=(m-1)/2>=5, t>=s, and r=1+(s-1)t is the number of lines through each point. Let f be a nonzero labeling over a field of characteristic other than 2 or 3, with sum zero on every plane. Put S=supp(f), w=|S|. Then

    5w >= 8t+4.

In particular, at v=2187,m=27,t=91, w>=147. For labelings over F_5 the weight 147 is also impossible, so w>=148. These are minimum-distance bounds for the plane-null code, not claims that the code is nonzero.

## A singleton bound for every line

For any line L with nonzero label sum d, write h=|S intersect L| (1<=h<=3). Each of the t planes on L has sum zero, so its complement of L contains at least one support point. Those complements partition the points outside L. If j of the t complements contain exactly one support point, then w-h >= j+2(t-j), or j>=2t-w+h. Each such singleton must have value -d. Writing N_c for the multiplicity of the nonzero value c, this proves the exact necessary inequality

    N_{-d} >= 2t-w+h + #{x in L : f(x)=-d}.             (1)

No assumption on how the other complements meet S is needed. This inequality is useful even when different lines use overlapping singleton witnesses, because it is applied separately to each line.

## Antipodal packing

Suppose 5w<8t+4. Then w-1<r=1+(s-1)t, as s>=5 and t>=5. At every x in S there is a line through x with no other support point: at most w-1 distinct lines through x can meet S minus x. Applying (1) to such a line, for every occurring value a we obtain

    N_{-a} >= K := 2t-w+1 > 0.

The set of occurring values is consequently closed under negation. Since the characteristic is not 2, the nonzero values split into pairs {a,-a}. Applying the same inequality to -a proves N_a>=K. Two or more such pairs would imply w>=4K, equivalently 5w>=8t+4.

It remains to exclude support using just one antipodal pair. For two points of value a, their unique three-point line cannot have third point of value zero: the line sum 2a is nonzero and (1) would require a point of value -2a, which is neither a nor -a in characteristic other than 2 or 3. It also cannot have third point of value a: its sum 3a is nonzero and -3a is neither of the occurring values. Here the lower bound in (1) is positive in both cases because K>0. Thus every pair of a-points lies on a line with third point of value -a. The same argument with signs reversed shows that every pair of -a-points requires an a-point.

Write A=N_a, B=N_{-a}. Every such full line uses two cross pairs; distinct lines use disjoint cross pairs. Hence

    A(A-1)+B(B-1) <= AB.

Using A+B=w and AB<=w^2/4, the left side minus AB is w^2-3AB-w >= w^2/4-w. Thus w<=4. This contradicts the previous general support theorem w>=t+3 (or directly the nonzero singleton line, whose t plane complements require t distinct other points). This proves the unrestricted bound.

The single-antipodal-pair exclusion just proved in fact holds whenever w-1<r, K>0 and w>4, irrespective of whether 5w<8t+4.

## Exact F_5 exclusion at weight 147, t=91

Here K=36 and w-1<r=1093. The support cannot have only one antipodal pair by the preceding argument. Over the prime field F_5 it must therefore use all four nonzero values, each at least 36 times. Their multiplicities sum to 147, so there are precisely 20 ordered histograms (four nonnegative excesses of sum 3). Scaling f by a nonzero scalar gives five orbits. Use the lexicographically least tuple (N_1,N_2,N_3,N_4) in each orbit.

Order the ten unordered support pair types as

    11 12 13 14 22 23 24 33 34 44.

Every support pair occurs on exactly one line. The possible support-value multisets L of size 2 or 3 must pass (1), unless their sum is zero. Denote by c(L) the ten-vector counting pair types among the two or three support points on L. For a histogram N, the full pair count vector b has entry binom(N_a,2) for a=a and N_a N_b for a<b. Necessarily b is a nonnegative integer linear combination of the allowed c(L). We rule out even nonnegative real combinations with the following explicit integer dual certificates y.

| N | y in the stated pair order | y dot b |
|---|---|---:|
| (36,36,36,39) | (0,0,0,0,0,0,1,2,-1,-2) | -222 |
| (36,36,37,38) | (0,0,0,0,0,0,1,2,-1,-2) | -112 |
| (36,36,38,37) | (2,0,-1,0,0,0,0,0,0,0) | -108 |
| (36,37,37,37) | (2,-1,-1,0,2,0,-1,2,-1,2) | -146 |
| (36,37,38,36) | (2,1,-1,0,-2,0,-1,-2,1,2) | -218 |

For each row, y dot c(L)>=0 for every allowed line multiset, including repeated values and zero-sum types. Direct integer enumeration of the 10 two-value and 20 three-value multisets verifies this; the respective allowed counts are 11,11,11,9,11. Dotting the necessary pair-count equation with y would give y dot b>=0, contradicting the last column. Hence no F_5 codeword has weight 147. Together with the analytic lower bound, this establishes w>=148.

The certificates were discovered using a floating-point linear feasibility/dual solver but the proof uses only the displayed integers; the independent verifier uses no optimizer and no floating-point arithmetic. No claim is made about weight 148 or above, characteristic 2 or 3, or extension fields at the finite weight-147 step. The analytic bound holds for all fields of characteristic different from 2,3.

