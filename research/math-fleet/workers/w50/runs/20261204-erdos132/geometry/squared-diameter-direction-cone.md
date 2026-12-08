# Squared-length inequalities for diameter endpoints

Let the vertices of a strictly convex polygon be listed in boundary order. Write its eight length ranks as L1 through L8, and let g_j=L_j²−L_(j−1)², with L0=0. Every g_j is positive. The inequalities below are necessary conditions on the same vector g. They apply before individual lengths have numerical values.

## Subpolygon perimeter

For any cyclic subpolygon let r_e be a lower bound on the rank of each side, let M be an upper bound on the diameter rank, and put c_j=#{e:r_e≥j}. Convex perimeter is at most π times diameter, and π<22/7. If l_e is the actual length, l_e*l_f≥min(l_e²,l_f²) for every ordered pair of sides. Expanding the minimum in squared gaps gives

    484 L_M² > 49 Σ_j c_j² g_j.

This gives a squared-length constraint, compatible with the squared edge forms in the following sections.

## Pair midpoints

For four distinct vertices a,b,c,d,

    |a−c|²+|a−d|²+|b−c|²+|b−d|²−|a−b|²−|c−d|² = |a+b−c−d|².

The expression is nonnegative. It is strictly positive when segments ab and cd are disjoint because their midpoints differ.

## Direction constraints for a full antipodal matching

Suppose the polygon has 2h vertices, and i and i+h form a diameter of the same length D for every i. Indices are cyclic modulo 2h. Set v_i=P_(i+h)−P_i; thus v_(i+h)=−v_i. Every two of the h diameter chords cross, and their endpoints alternate. In the half-turn beginning at v_i the vectors v_(i+1),…,v_(i+h−1) occur in this strict angular order: the cross product of the two oriented chords is positive whenever their initial and terminal endpoints interleave in that order. Consequently, for 0<a<b<h,

    N(i,i+a)>N(i,i+b),  N(i,j)=2 v_i·v_j.

Polarization expresses N(i,j) as the squared lengths of (i,j+h) and (i+h,j) minus those of (i,j) and (i+h,j+h). In particular it is linear in the squared gaps.

Choose any k≥3 matching directions in half-turn order, and include the last step back to the negative of the first. The consecutive angle gaps θ_j are positive and sum to π. For positive x,y with x+y≤π/2, sin²(x+y)−sin²x−sin²y=2 sin x sin y cos(x+y)≥0. There is a strict step when combining k≥3 half-angles. Hence Σ sin²(θ_j/2)<1 and Σ cos θ_j>k−2. Conversely replacing two gaps by their common average can only increase their cosine sum since their total is ≤π. The maximum is k cos(π/k). This follows also at a boundary maximum by pairwise averaging: a pair of unequal gaps with sum <π increases the sum, and if a pair has sum π with all others zero, a positive gap can be paired with a zero of sum <π except at (π,0,…,0), whose cosine sum k−2 is below the equal-gap value. Thus for the cycle of k signed directions,

    2(k−2)D² < Σ N(i_j,i_(j+1)) ≤ 2k cos(π/k) D².

For k=3,4,5,6 the checker uses upper constants 3/2, 283/100, 81/20 and 26/5 for k cos(π/k). Only the first is exact. The others exceed 2√2, 5(1+√5)/4 and 3√3 respectively, as follows by squaring positive quantities.

## Exact pruning

Each positive edge coefficient is evaluated at the largest rank in its current domain and a negative one at the smallest. The resulting row is an upper bound on the true expression; strict or weak necessary inequalities therefore retain the indicated sense. Every surviving row is linear in the same eight positive gaps. Fourier–Motzkin elimination preserves strictness when one input inequality is strict. The implementation discards excess or large eliminants; contradictions using the retained rows remain valid. All products and partial sums in elimination are safe integers. This file records mathematical constraints and a finite search method. It does not certify exhaustion of the thirty six-cover graphs.
