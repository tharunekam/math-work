# Two-prime gcds with matching valuations

Suppose the positive products K and V have exactly two common prime factors p,q and have equal p-valuations and equal q-valuations. Then the reciprocal equation 1/n−1/w=1/k+1/l, kl=K and nw=V, has at most two solutions with k<l and n<w. The bound of two is attained by K=600,V=24. The two solutions are (k,l;n,w)=(5,120;3,8) and (20,30;4,6).

The correspondence with the original integral inputs and the local valuation rules appear in [ReciprocalHuff.md](ReciprocalHuff.md). At either of p,q a nonzero valuation difference on just one side would force unequal valuations of the two products. If both differences are nonzero, their magnitudes agree. A prime outside {p,q} cannot enter either reduced ratio. Put λ=sqrt(V/K). At given reduced ratios R=l/k and S=w/n the equation says λ=(sqrt(S)−1/sqrt(S))/(sqrt(R)+1/sqrt(R)).

If R=S, then λ=(R−1)/(R+1) determines R uniquely. This covers zero exponent differences on either prime. Otherwise the two absolute exponent differences supply positive powers x=p^a and y=q^b. Up to inversion, one ratio is xy and the other x/y. Hence the possibilities are

    λ=|x−y|/(xy+1)              or              λ=(xy−1)/(x+y).

These two types are disjoint. The first gives λ<1/min(x,y)≤1/2. The second gives λ≥1 since (x−1)(y−1)≥2 for powers of distinct primes.

## Difference type

Within one orientation x>y the value determines x=(y+λ)/(1−λ y), strictly increasing in y. For two rows y₂>y₁ one has x₂>x₁. Cross multiplication gives

    (x₂−x₁)(1+y₁y₂)=(y₂−y₁)(1+x₁x₂).

Thus x₁ divides y₂−y₁ and is coprime to y₁. Both y's are powers of q, so y₂≥y₁(x₁+1). Yet y₂<1/λ=(x₁y₁+1)/(x₁−y₁)≤x₁y₁+1. The other orientation is symmetric.

Suppose one of each orientation existed. Rename their pairs (s,u) and (t,v), lesser entry first in each, with s<t. Then s,v are powers of one prime and u,t are powers of the other. Their equality gives (u+t)(sv−1)=(s+v)(ut−1), so s divides u+t. Put m=min(u,t)>s, M=max(u,t); then m divides M and is coprime to s. Thus s divides M/m+1 and M≥m(s−1). From λ=(u−s)/(us+1)<1/t it follows that (m−s)M<sm+1. If s≥3 this forces m=s+1. For s=2 a larger odd prime power m≥5 also violates this inequality. Hence M/m≤s, and the divisibility forces M/m=s−1. The two numbers s−1 and s+1 are powers of one prime, allowing exponent zero for the first. Their difference is two. Accordingly either s=2 and m=M=3, or s=3 and m=4,M=8. Substitution into

    v=[s(ut−1)+(u+t)]/[s(u+t)−(ut−1)]

gives 11/2 or 21 respectively. The first is nonintegral and the second is not a power of three. The difference type contains at most one orbit in total.

## Sum type

If two rows had y₂>y₁, then x₁>x₂ because x=(λy+1)/(y−λ) decreases. Again (x₁−x₂)(1+y₁y₂)=(y₂−y₁)(1+x₁x₂). Thus y₂≥y₁(x₂+1) and x₁≥x₂(y₁+1). If x₂>y₁, then λ<y₁ implies

    y₂=(λx₂+1)/(x₂−λ)<(y₁x₂+1)/(x₂−y₁)≤y₁x₂+1.

The case x₂<y₁ gives the same contradiction with the variables interchanged. Equality of the positive powers x₂=y₁ is impossible. Thus the sum type also has at most one orbit. Together with the unique equal-ratio possibility this proves the claim.

Consequently any six-input presentation whose gcd has precisely two prime divisors requires exponents at least three at both primes, by the squared-second-prime theorem. At least one of those gcd prime valuations must differ between K and V. This conclusion has no height or exponent bound.

