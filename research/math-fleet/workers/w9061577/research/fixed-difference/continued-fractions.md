# Almost-equal pairs through 10^200

For every representation P(a)+P(b)+P(c)=8782 with |a−b|≤200, the search excludes 211000≤|a+b+1|≤10^200. By permutation the designated pair can be any of the three. If |a+b+1|<211000, then both original paired odd coordinates have absolute value at most 211199, because they equal j±r for j=a+b+1 and r=a−b. The independent five-million smallest-coordinate sweep already excludes that range at all heights. Thus an actual 8782 representation with |a+b+1|≤10^200 must have |a−b|≥201. The same statement holds for each choice of the ordered pair.

Set N=24n, t=|j|, epsilon=sign(j), w=|2c+1| and alpha=cuberoot(2). If t≥N+R+2 and |r|≤R then z=2c+1 has sign opposite to j and t≤w≤2t. Indeed F(w)=2t³−2t+6t r²−epsilon*N, where F(w)=w³−w. Compare this with F(t),F(2t), using t≥N+R+2. With u=w/t one obtains

    t² |u−alpha| = |6r²−2+u−epsilon*N/t| / (u²+alpha*u+alpha²) < 2R²+2 = K.

The denominator is at least 3, 1≤u≤2 and N/t<1. The odd gcd g=gcd(w,t) divides N by the initial equation. Writing w=g p and t=g q in reduced form gives |q alpha−p|<K/(g²q). For n=8782 the four possible g are 1,3,4391,13173.

Let P_i/Q_i and P_(i−1)/Q_(i−1) be consecutive convergents of alpha with Q_i≤q<Q_(i+1). They form a unimodular lattice basis, so (p,q)=a(P_i,Q_i)+b(P_(i−1),Q_(i−1)). The determinant formula gives

    |b| ≤ Q_i |q alpha−p| + q |Q_i alpha−P_i|
        < K Q_i/(g²q) + q/Q_(i+1) < K Q_i/(g²q) + 1.

Consequently |b|≤ceil(K/g²), with the sharper upper bound q≤K Q_i/(g²(|b|−1)) when |b|>1. Each a in the resulting interval is checked unless gcd(a,b)>1. All partial quotients are computed by exact integer sign comparisons in the successive Möbius transforms of x³−2. No convergents are read from an external table.

For every candidate, the required polynomial congruence is q | g²p³−p+epsilon*N/g. Any candidate passing this congruence has its discriminant and its original signed indices checked exactly. The known positive control at n=4 reproduces (−56,−52,67) in its specified region. Negative results apply to nearly equal pairs only, leaving the full 8782 existential open.

    node close-pairs.mjs --receipt | diff -u close-pairs-receipt.json -
