# Exact small-chart anchor normal form for the residual elementary-nine cap

Conditional on the regular ternary translation geometry (2187,3,27), residual (beta,gamma)=(0,0) normal form. This strengthens CHART-PROFILE-AND-GAMMA-ONE-OBSTRUCTION.md and applies to all four remaining W_J=6 rows, without using the weight profiles or host packing. The unrestricted root is not resolved.

## The normal form

Use the field and chart conventions of GLOBAL-RANK-TWO-FOOTPRINTS.md, with small t0=1+i,t1=1-i and large t2=-1,t3=-i. The outside short cap comprises two selected orbits in each small chart and four in each large chart. A selected label (c,d) contains the nine projective points (c-u^2/t,d,u,t). Adding arbitrary linear functions of t to h and r centralizes K and preserves the geometry. Because t0,t1 are independent, anchor one selected label in each small chart at (0,0). Write their other labels (a,d),(b,e).

**Exact anchor theorem.** Necessarily d and e are nonzero, and a/d=b/e=:D*. This assertion needs no fixed H shorts at all. Among the 22*22=484 locally possible anchored small-label pairs, exactly 36 extend to a 12-orbit cap (each has 162 extensions). Indeed the survivors are exactly the choices d,e in {+/-1}, D* in F9, a=D*d, b=D*e.

The linear shear h -> h-D*r centralizes K when gamma=0. Apply it to normalize D*=0. Thus the small labels are precisely {(0,0),(0,d)} and {(0,0),(0,e)} with d,e independently nonzero.

In each large chart its four labels have c values at two opposite nonsquare elements, each occurring in two distinct r cells. The two large charts use the two different nonsquare projective directions. Explicitly in F9 encoding 3*Re+Im the unordered c sets are {4,8} and {5,7}, in either order. For each of those two c values, choose its two occupied r cells arbitrarily (equivalently omit one of the three r cells). **Every** such exterior cap assignment is valid. There are exactly 4*2*3^4=648 normalized labelled exterior caps; no additional quotient is imposed.

For every one, the only outside-J fixed H short slopes D with (D,1,0,0) compatible with the exterior cap are the four nonzero square elements {1,-1,i,-i}. Indeed a fixed outside-J slope conflicts with a pair of selected labels in the same chart precisely when c-c'=D(d-d') (their physical representatives can both have u=0). Direct enumeration of those differences gives the same four allowable slopes in all 648 caps. The two possible fixed J-short directions are the square axes, as in the earlier chart theorem. The remaining fixed H quadrangle has exactly two possible completions for each specified single J axis (choose three of the four slopes, avoiding the opposing pair along that axis), and four completions when both axes are selected (one slope from each opposite pair). The four square slopes themselves have no collinear triple. Thus with nonempty J intersection the 648 exterior caps give 648*(2+2+4)=5184 full labelled short caps after normalization.

## Exact cap test and independent replay

For same-chart labels, a distinct pair at the same r is forbidden if its c difference has the character of 1/t. For three distinct labels whose r sum is zero, their c sum cannot have that character or be zero. This follows by expanding (c-u^2/t,d,u,t) and taking the third affine point -x-y.

For three distinct charts a<b<c, write t_c=alpha*t_a+beta*t_b, alpha,beta in {+/-1}. A pair of labels in charts a,b forbids exactly the five third-chart labels with
    r_c=alpha*r_a+beta*r_b,
    c_c-alpha*c_a-beta*c_b in -(alpha*t_a*beta*t_b/t_c)*{0,1,-1,i,-i}.
Indeed put u_a=t_a*x,u_b=t_b*y, expand the quadratic invariant of the sum alpha*v_a+beta*v_b and complete the square; the difference is the displayed coefficient times (x-y)^2. The four chart-triple coefficients for the stated t ordering are (alpha,beta,factor) = (1,1,-1), (1,-1,-i), (-1,-1,-1+i), (1,1,1+i), respectively.

The first exact Python enumeration used these character/field formulas to generate the 22 local anchor choices and 1458 four-label caps in each large chart. For each pair of anchored small sets it filtered both large caps by the first two cross-chart tests, and then imposed the remaining two cross-chart tests. It found exactly the 36 pairs described above, even without any fixed H short. After the shear, the exact per-sign-pair count is 162, of the claimed form; all 648 caps have exactly the same allowable H-slope set.

The independent JS verifier builds the same-chart forbidden masks from the 243 actual normalized physical points in each chart and the cross-chart masks directly by enumerating x+y and x-y and normalizing t. It does not use the character formulas. It exhausts all 484 anchor pairs and all allowed four-label large caps, checks the exact survivors, shape, and slope mask. Its complete execution asserted:
    localSmall=[22,22], localLarge=[1458,1458], anchoredPairs=484,
    feasibleAnchors=36, perAnchor=162, anchoredCaps=5832,
    normalizedCaps=648, allowedSlopes=[1,2,3,6].
The independently executed JS source was published at 91d548686c21e72b2cc86354a83cc879acd29fd8, blob ffe4ecf741ed5f059b815cc14a8ec2fa10424913, and the exact generated 648-entry catalogue at 36f49bf4ee62c4721d1c21300be15f514362da79, blob 299a7917edcb91a8f6570d81a35958c61f39c85d. Both were read back with exact source equality.

This finite theorem makes a complete residual invariant host partition search much smaller. It is independent of the bare-Bose searches and W124. The 5184 normalized short caps are not full geometry witnesses; a partition of nonshort directions into host orbits, exact weights and all triangle hulls must still be established. No Lean verdict, root proof, upstream submission or reservation change is claimed.
