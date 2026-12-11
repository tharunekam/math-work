# Order-31 sparse-support lemma and rank-31 obstruction census

Independent supporting research, extending RANK-THIRTY.md at 0c5ff3ea214d15af571d0b8b639a93d32e8eb6ab. Not a stock Lean result or registered solution. The exact transfer continues to require integral im D = ker A. The common binary/ternary physical basis theorem remains established only through rank 30 on the earlier mathematical inputs.

## 1. The equality case of the two-neighborhood argument is impossible

**Lemma.** Every physical square of order at most 31 contains a row or column of support size at most three. In particular this holds for nonsingular squares.

For orders at most 30 use the previous two-neighborhood proof in RANK-TWENTY-SIX.md. For order 31 suppose all row and column degrees are at least four. Use its notation: choose a column F, with d chosen facets obtained by deleting vertices in I. Let k count its neighboring columns; S counts their incidences with rows outside F; h counts double rows; e counts unseen rows. The earlier counting inequality 4k+d+1 <= 2n, with k >= 3d, implies d <= 4 at n=31. This applies to every column and to every row by physical complementation/transposition. Thus all degrees are exactly four, k=12, S=36 and h=9+e. Each double row needs two incidences with far columns and a far column can meet at most two double rows. At least h far columns therefore meet double rows, each supplying at least two incidences with unseen rows. Thus 2h<=4e, so e>=9. The disjoint double and unseen rows lie outside the four facets of F, giving h+e<=27, hence e<=9. Consequently e=9, h=18. There are precisely 18 far columns; all meet double rows (indeed exactly two each). Every outside row seen by neighbors is double, since the h+e bound is equality.

Every neighbor is F-i+x with i in I and x outside F. Its three selected facets other than F-i must all be double rows F-i-j+x, with j in I different from i and the second neighbor F-j+x present. There are exactly three such possible j. Hence for any occurring outside vertex x all four neighbors F-i+x occur. The twelve neighbors use exactly three distinct outside vertices, forming a set J.

Every far column, because it meets two double rows, is F-i-j+x+y, where distinct i,j belong to I and distinct x,y belong to J. Indeed a far column meeting a double row F-i-j+x must add an outside vertex y different from x (adding i or j produces a neighbor), and meeting a second double row requires the other outside vertex y to be in J. There are binom(4,2)*binom(3,2)=18 such columns, so all far columns are of this form.

An unseen selected row has no incidence with F or its neighbors and has degree four by assumption. It must therefore be a facet of a far column, with both outside vertices retained (deleting one yields a row already seen by neighbors). It is F-i-j-z+x+y, with three deleted vertices of F. Any far column containing this row must restore one of those three vertices; it cannot add an outside vertex since all far columns contain exactly two outside vertices. There are at most three such columns. This contradicts degree four. The lemma follows.

## 2. Consequence for exact transfer

With the modular rank recurrence from RANK-TWENTY-SIX.md, the new lemma gives B_p(31) >= 1+B_p(28). In particular B_3(31)>=17 rather than the old certified lower bound 16; B_2(31) remains 15. Thus any failed rank-31 cut in the earlier notation with v=31 must have c>=17. This excludes the surviving tuple (28,31,28,14,13,14,16). All rank and transfer conditions here use the earlier exact physical chart and intrinsic rank argument. This is not an arbitrary-restriction primitive-implies-unit assertion.

## 3. Exact faster replay of the existing determinant bounds

check_rank31_fast.py reuses the unchanged rank-28, rank-29, rank-30 and rank-30 Fischer checkers. In its integer spectral routine, write L=num/den with den=c*10^6, num=T*10^6+isqrt((c-1)*(c*S-T*T)*10^12). Then L*((T-L)/(c-1))^(c-1) has numerator num*(T*den-num)^(c-1) and denominator den^c*(c-1)^(c-1). The integer ceiling is exactly the old rounded upper bound. No floating-point approximation or weakened constraint is used. For the clique maximum, sort the existing pre-Fischer bounds and omit a case only when its bound is <= the best already evaluated case; the omitted minimum with Fischer cannot exceed the current maximum. Distributing min over the finite max gives exactly the preceding geom4 function. The accelerated replay completes the whole rank-31 enumeration, unlike the earlier timed-out trial.

Of 317 baseline necessary tuples, 90 survive the older geometric filter, 23 survive geom3, and 10 survive geom4. The new order-31 lemma eliminates one further case. The remaining nine in established coordinate order (u,v,w,a,z,b,c) are:
    (31,22,22,6,15,15,15)
    (31,23,23,7,15,15,15)
    (31,24,24,8,15,15,15)
    (30,26,25,10,14,15,15)
    (31,25,25,9,15,15,15)
    (30,27,26,11,14,15,15)
    (31,26,26,10,15,15,15)
    (31,27,27,10,15,15,15)
    (31,27,27,11,15,15,15)
These are only necessary arithmetic cases, not counterexamples.

Local execution: python3 check_rank31_fast.py, exit 0, 23.74 seconds, SHA256 d1f8fb1f4f891674365ec327d4f2daf193d4ece7fa0f28a92952b544a70560c6, Git blob e48f72718cf6e1fd2d368b929a28fb8bb900b61b. Dependencies match the four blobs at 0c5ff3ea214d15af571d0b8b639a93d32e8eb6ab.

Historical evidence retained: rank-twelve arbitrary-restriction counterexample at 84333f09e8ed2edbd323e69c974ea834efdc4138 (successful strict run 47540822662), all-grade integral exact rank fifteen at 0744ecae5b854363f8b45174c57aadcacc31abf2, grade-specific rank sixteen at 8c4613758169299773c8d467134efbb1446bcadc and 804ecfa93d5ad625b83a589999bf5a7de533caa3, and InitialMarkedRank at eff3fa89e0637cbcaf576640b0dc51ddb7d6cc5e (successful strict run 47538492985). No new stock Lean execution, original solution, principal ownership, or filing claim. This checkpoint is on the existing isolated research branch only.
