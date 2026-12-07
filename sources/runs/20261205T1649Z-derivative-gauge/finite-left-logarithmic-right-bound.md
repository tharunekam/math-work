# A logarithmic bound from a finite upper left slope

Let μ be the ordinary Euler ratio law, fix an interior x, and let M=limsup_{h↓0} μ([x−h,x])/h<∞. Then

limsup_{h↓0} μ((x,x+h])/[h log(1/h)] ≤ M.

In particular a zero left upper slope gives μ((x,x+h])=o(h log(1/h)). The argument provides the coefficient 1 as an upper bound; no example attaining it is asserted.

Write H=1/h. The universal annular comparison in directional-annulus-palm-comparison.md first gives R(Dh)=O_{x,D}(h log²H/log log H), R(h)=μ((x,x+h]), for every fixed D. This preliminary bound controls collisions after prime insertion.

Fix C>0 and 0<ε<min(1,C/2). For a source value X=x+sh, 0<s≤1, consider primes with z_p=x/(ph) between s+ε and s+C−ε. These lie in a common band whose primes are all ≍_{x,C,ε} H. On setting a previously absent prime bit, the product is X−h z_p(1+sh/x), which lies in [x−Ch,x] for all sufficiently small h. Uniformly in s, the total prime odds before removing occupied primes are at least

[log((1+C−ε)/(1+ε))+o(1)] / log H.

This follows from the ordinary PNT uniformly on compact positive ranges of endpoint multipliers; the odds integral is log((s+C−ε)/(s+ε))/log H, minimized at s=1. Each removed occupied odds costs O(h), and the expected number N of occupied primes in the common band is O(1/log H), so the absolute loss is O(h/log H)=o(h).

Under independent prime insertion the weighted mass thus obtained equals the expected number of qualifying incoming edges at the destination. This is bounded by E[N 1_dest]. For integers N≥0, N≤1+(N)_2. Delete an ordered pair of marked primes on the destination; the full law of the unmarked comparison has support in [x−Ch,x+Dh] on deletion, for fixed D depending on the band. Dropping the absent-bit restrictions gives

E[(N)_2 1_dest] ≤ (Σ o_p)² μ([x−Ch,x+Dh]) = O(h/log log H)=o(h),

where the o_p=1/(p−1) sum is over the common band. The right-hand preliminary estimate and the finite upper left slope bound its central mass. Thus

[log((1+C−ε)/(1+ε))+o(1)] R(h)/log H ≤ μ([x−Ch,x])+o(h).

The positive leading logarithm first bounds R(h)/(h log H); taking the limsup gives at most MC/log((1+C−ε)/(1+ε)). Let ε↓0 and then C↓0, using C/log(1+C)→1.
