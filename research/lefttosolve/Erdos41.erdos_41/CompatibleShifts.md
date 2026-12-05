# Compatible anchor lags and the variance-two obstruction

Let a shell block of a nonnegative integer B₃ set lie in J consecutive bins of width W, starting at T. Write n(j) for its bin occupancies, extended by zero on the rest of ℤ. Put q=Σn, Q=Σn², δ=JQ/q²−1, and C(d)=Σ_j n(j)n(j+d). All correlations below are ordinary integer correlations.

## The finite inequality

For positive s,t,
 
    9q² ≤ (J+s+t)[3Q+2(C(s)+C(t)+C(s+t))].

Indeed f(j)=n(j)+n(j+s)+n(j+s+t) has mass 3q, is supported on at most J+s+t integers, and has squared norm 3Q+2(C(s)+C(t)+C(s+t)). Apply Cauchy–Schwarz. More generally, for distinct offsets D={d₁,…,d_h} in increasing order with H=d_h−d₁,

    h² q² ≤ (J+H)[hQ+2 Σ_{i<j} C(d_j−d_i)].

If δ≤2−ε, 0<ε≤1, and (s+t)/J≤ε/6, then 9J/(J+s+t)≥9−3ε/2 by 1/(1+x)≥1−x. Consequently the sum of the three correlations is at least 3εq²/(4J). For fixed h the general positivity threshold approaches δ<h−1 as H/J→0. At h=3 the constant 2 is asymptotically sharp among arbitrary histograms: the indicator of a single class modulo 3 on 3k bins has δ=2, C(1)=C(2)=0, and s=t=1. This example concerns the histogram inequality alone.

## Stability for two lags in ratio two

Pad the length-J histogram by 2s terminal zeros, giving a cyclic vector v on L=J+2s sites. At distances s and 2s its cyclic correlations agree exactly with the ordinary C(s), C(2s), since every wrap pair hits the zero padding. Let f(i)=v(i)+v(i+s)+v(i+2s), and a=3q/L. Then

    Σ_i (f(i)−a)² = 3Q+4C(s)+2C(2s)−9q²/L,
    Σ_i (v(i+3s)−v(i))² ≤ 4[3Q+4C(s)+2C(2s)−9q²/L].

For the second line, telescope f(i+s)−f(i)=v(i+3s)−v(i) and use (u−w)²≤2u²+2w² on the two centered terms f(i+s)−a and f(i)−a. In particular if s/J→0, δ→2, and both correlations are o(q²/J), the distance from period 3s has squared norm o(q²/J). This necessity remains meaningful at the sharp threshold, where the scalar correlation lower bound degenerates.

## Consequence for exact signed packing

Associate an anchor x∈A, x<T, with a positive lag d if |x−dW|≤W. For endpoints b,c in bins j,j+d, one has x<b<c and |x+b−c|<2W. For the B₃ set, all signed values are distinct across distinct ordered triples (x,b,c).

Suppose that for one block there are L triples of anchor occurrences matched to s,t,s+t (the shifts may vary by triple). Assume each pair (anchor,lag) occurs at most D times across all three slots and all L triples. Summing the preceding inequality, all counted signed triples for this block have multiplicity at most D: the endpoints of a given triple determine their lag. Thus the block supplies at least 3εLq²/(4DJ) distinct signed values. The hypothesis allows the same anchor for repeated equal lags when its multiplicity is charged to D. For disjoint blocks and common W their signed values remain distinct.

It follows that only O_{κ,ε,ρ,D}(1) disjoint blocks of length M=JW can simultaneously have q≥κM^(1/3), δ≤2−ε, and L≥ρM^(1/3), for shifts satisfying (s+t)/J≤ε/6. In fact each supplies at least 3εκ²ρW/(4D) of the at most 4W+1 signed integers. The compatible-anchor hypothesis is additional. The argument does not establish that an arbitrary critical-density B₃ set provides any such family.

The companion exact integer computation enumerates all 179,604 histogram/lag cases with 1–8 bins, occupancies 0–2, and s,t positive with s+t<J. The Lean statement proves the abstract three-vector inequality; passing to zero-extended translates and applying signed packing are written steps here.
