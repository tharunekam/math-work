# Paired first-wrap agreements and record growth

Write A(m) for equality of the true singleton center at time 2m with the once-wrapped circumference-2m center. Let e(j) be the first right-front coordinate changed by time 2^j. This note concerns the distribution of A and its pairs. The registered center-frequency problem is open.

## Eight columns

If A(m) and A(m+4) hold, two moving white columns at spatial separation eight persist through the common test. Recovering a column successively westward from two temporal histories u and v uses X(0)=u, X(1)=v and X(j+2,t)=X(j,t+1) xor (X(j+1,t) or X(j,t)). Boolean evaluation of the eight-column condition forbids 0110, 0111 and 1000. At t=m+3 the adjacent eastern trace is black at the actual outer frontier. Its following black cells are therefore separated by two or three time steps throughout the interior.

Read the adjacent trace as w(i)=front(2i,m+3+i). For any n+3≤m, its first n observations belong to the following language. A nonempty word starts black. A word starting 10 continues at the next black either two or three steps later. Thus the number of length-n possible prefixes is at most P(n), with P(0)=P(1)=P(2)=1 and P(n+3)=P(n+1)+P(n). RenewalCode constructs an integer code strictly below P(n) and recovers each bit. Odd record coordinates of an actual agreement are white. Every even record observation belongs to this same trace, at index e(j)/2. The dyadic complement law independently reconstructs the unique half-size phase from r such sampled bits.

**Finite theorem.** For any starting half-size a≥n+3, if floor(e(j)/2)<n for j<r, the interval [a,a+2^r) contains at most P(n) actual pairs A(m),A(m+4). CorridorDimension.bound and its transitive kernel proofs implement the statement. CorridorCensus also gives the exact factor three for adjacent even records and CorridorProgression applies at either arithmetic alignment.

**Asymptotic deduction.** The recurrence is bounded above by a constant times ρ^n for the real root ρ>1 of ρ³=ρ+1. Apply the finite theorem blockwise, with fixed r and n=1+floor(max_{j<r}e(j)/2). Positive upper natural density δ of these pairs would imply δ·2^r≤P(n) for every r. Thus liminf max_{j<r} e(j)/r ≥ 2 log(2)/log(ρ), approximately 4.93. The finite theorem is kernel-checked. The elementary recurrence-asymptotic deduction is stated here on paper.

## Every separation

GeneralCorridor proves the reconstruction constraint at any lag d on the sampled even diagonal. DiagonalReturn reindexes the right front into odd and even temporal tracks. The exact reverse one-step map, with bit zero fixed on each track, has the packed formula A'=A xor ((A or B)<<1), B'=B xor (A' or (B<<1)). Two true agreements at half-sizes m+1 and m+d+1 force an admissible truncated orbit from an all-white odd track back to that section after d steps. The even track must have its lowest bit black. DiagonalOrigin binds the singleton trajectory to the fixed reference (A,B)=(0,1) and proves cancellation of a step on each finite prefix.

Unbounded gaps among the feasible lags would imply zero upper density of the agreement set. Indeed for a set of positive upper natural density one can form a maximal family of pairwise disjoint translates in an invariant limit along a positive-density subsequence. Its difference set, and also its set of positive upper-density differences, is syndetic. Finite computations in small truncations supply exclusions; the required unbounded-gap theorem remains open.
