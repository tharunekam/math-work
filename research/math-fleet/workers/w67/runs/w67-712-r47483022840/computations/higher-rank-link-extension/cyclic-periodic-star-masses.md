# Periodic masses strictly improve the heavy-root cyclic star construction whenever gcd(k-1,r-1)>1

W67 generation 7, independent lower-construction strand. This is a mathematical lower bound, not a Lean verdict, exact registered value, or literature-priority claim.

Write m=r-1>=4, q=k-1>m, and g=gcd(m,q). The construction in cyclic-heavy-root-star-edit.md is valid for arbitrary (including empty) fibre sizes: its positive-cut proof uses only the occupancy of a k-set, not the sizes of its fibres. Its exact finite edge gain is the sum over roots j of choose(N_j,m) times (sum_{d=1}^{m-2} N_{j+d} - N_{j+m}), with subscripts modulo q. The families have disjoint unique heavy roots. Consequently for nonnegative masses x with sum q, the limiting gain over the unedited weighted construction is r/q^m times

    G(x) = (1/q) sum_j x_j^m (sum_{d=1}^{m-2} x_{j+d} - x_{j+m}).

Rational masses are realized by scaling integer fibre sizes. Nonnegative real masses follow by rational approximation and continuity, or by rounding sizes along a growing sequence. The registered extremal density limit exists; these families give lower bounds on it.

## Exact periodic reduction

As in cyclic-mass-hessian.md, if x is g-periodic and sum x=q, the unedited missing polynomial is exactly q*m^m: on the m-cycle every ordered word of length m+1 has a unique positive cyclic cut, so the sum of its canonical weighted windows is (sum of the m masses)^(m+1)=m^(m+1). The q-cycle sum is q/m times that sum, since both sums consist of repetitions of the same g cyclic window terms. This argument also applies to zero masses by polynomial continuity. Hence the unedited density is independent of the chosen periodic profile, namely 1-m^m/q^m.

Each m-window of such a profile sums to m and x_{j+m}=x_j. Thus

    G(x) = (1/q) sum_j x_j^m (m-2*x_j-x_{j-1}).

At uniform masses this is m-3. Any larger value gives the strict improvement d(k,r) >= 1-(m^m-r*G(x))/q^m. The following cases give explicit improvement for EVERY g>1.

## Case A: even g (hence even m)

Use the period-two profile (1+a,1-a), 0<=a<=1. Its gain is

    G(a) = ((1+a)^m*(m-3-a)+(1-a)^m*(m-3+a))/2.

For m=4, expansion gives G(a)=1+2*a^2-3*a^4 = 4/3-3*(a^2-1/3)^2. The maximum in this profile is attained at a=1/sqrt(3), and the exact limiting lower bound is

    d(k,5) >= 1-748/(3*(k-1)^4)  (k>5, k odd).

For k=7 this is 785/972; the previous balanced edited construction gives 1045/1296. The rational test profile a=1/2 already gives G=21/16>1. For even m>=6, take a=1, giving G=2^(m-1)*(m-4)>m-3. For k=9,r=7 this gives d>=1687/2048.

## Case B: odd g>=3

Use the g-periodic profile (3/2,1/2,1,...,1). Here m>=5. The nontrivial contributions to the sum over a period are (3/2)^m*(m-4), (1/2)^m*(m-5/2), and m-3+1/2; the remaining g-3 contributions are m-3. Therefore

    G = [(3/2)^m*(m-4)+(1/2)^m*(m-5/2)+(g-2)*(m-3)+1/2]/g.

This exceeds m-3: the first term alone exceeds 2*(m-3), since (3/2)^m>=243/32>4 and m-3<=2*(m-4) for m>=5. The remaining correction terms are strictly positive.

## Optional concentrated profiles

For any common divisor h>=2 of q,m, use the h-periodic profile (h,0,...,0). Its gain is exactly h^(m-1)*(m-2h), since only the root of mass h contributes. Whenever m>2h, this can also be compared with the preceding explicit gains. Take the maximum of all available profiles and uniform masses for a valid lower bound. No optimization over all profiles is claimed (except the displayed period-two quartic).

The coprime case has no nonconstant periodic profile of this type; it is not resolved by this argument. These bounds are improvements over the previously balanced edited cyclic family, not asserted to dominate all published constructions.

## Executed regression

The companion JS uses exact BigInt arithmetic. It compares the direct window gain with the displayed closed formulas for m=4,...,40 and q=m+1,...,3m with g>1; checks concentrated profiles; independently enumerates the full unedited missing polynomial for m<=9; and checks the rank-five quartic on rational parameters. The receipt records actual execution. Root IN_PROGRESS.
