# Sharp cycle length and isolation of two quadratic stride directions

Let A be an integer B_h row of diameter X, and take two positive moduli M,N with lcm(M,N)>hX. Map each site to the edge connecting its two residue symbols. This is a simple bipartite graph since no two sites differ by lcm(M,N). It has girth greater than 2h: on a simple 2r-cycle the alternating sum of its sites is divisible by M and by N, by grouping around shared residue symbols on the two respective sides. Its magnitude is at most rX. Thus if r≤h the sum is zero, which contradicts B_r by distinctness of the edges and padding. More generally every cycle with rX<lcm produces an exact balanced r-term integer relation. In particular every critical B₃ row with two comparable coprime quadratic strides has no four- or six-cycle for sufficiently large n; every eight-cycle supplies a genuine four-term equality on eight distinct sites. The examples of *TwoPerfectQuadraticStrideMatchings.md* at k=4 realize the shortest allowed cycles on all n vertices, giving n/8 pairwise vertex-disjoint four-term collisions.

The same examples isolate their two rich directions. For fixed k≥4 and the prime p, let M₁=B²+B and M₂=B²+1, with B as chosen in that proof. For every two positive integers a,b consider L=aM₁+bM₂. If a,b<p and
```
[2(a+b)]^φ(k) < p,
```
then at most 2k sites of the entire row have a *different* site congruent to them modulo L. In contrast the number is n for M₁ and M₂ separately. Thus the exclusion holds simultaneously on a growing two-dimensional range of mixed coefficients. More generally the bound of 2k sites holds without the displayed size restriction whenever a,b are nonzero mod p and (b−ac)/(b−a) does not lie in 〈c〉, taking zero such sites if a=b mod p. The actual divisibility argument requires positive integer a,b; it allows signed coefficients with |a|+|b|≤K|a+b| if one increases the constant in B in terms of fixed K.

Indeed, write S=max X(t)+max Y(t)+p+1 for the three digit bounds in the construction. If a gap equals d L, then |d|(a+b)≤2S because M₁/M₂<2. The relation
```
M₁(ΔX−ad)+M₂(ΔY−bd)+ΔZ=0
```
has all the low coefficients bounded in magnitude by 4S<B. Reduction mod B and division by B as before give ΔZ=0, ΔX=ad, ΔY=bd. Thus t,t' come from the same canonical orbit and b ΔX=a ΔY. Reduce the latter equality mod p; for distinct t,t' this yields
```
(b−a)tt' = b−ac .
```
The case a=b≠0 mod p has no solution. Otherwise write the required product as D. Opposite-sign sheets in the same orbit have product in 〈c〉. For same-sign sheets t'=c^j t, whence t²=D/c^j, giving at most 2k possibilities for t over all orbits. If a,b have opposite signs with the stated no-cancellation ratio, then |L|≥|a+b|B²/2 for B large in K, and |ad|+|bd|≤4KS, giving the same exact digit argument after increasing B.

For positive a,b≠0, a≠b, the integral polynomial P_j(X)=b−aX−(b−a)X^j has nonzero value at every complex primitive kth root ζ, including j=0,1. If it vanished then ζ^j would lie on the real affine line through 1 and ζ. Its only unit-circle intersections are those two points; attaining one of them forces a=0 or b=0. Consequently the product of P_j over all primitive conjugates is a nonzero integer of absolute value at most [2(a+b)]^φ(k). If D=c^j in F_p then the reduction of P_j vanishes at c, a root of the kth cyclotomic polynomial mod p, so p divides this integer norm. This is impossible under the displayed inequality. This proof is uniform in j and in the coefficient choices.
