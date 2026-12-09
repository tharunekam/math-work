# One additional distance around a regular odd polygon

Let n=2s+1≥11 and R be the vertices of a regular n-gon. If a superset of R has at most s+1 distances, the only point that can be added is the circumcenter.

Normalize the circumradius to one. A noncentral observer p has at most two vertices at any one distance. Since n>s+1 there is also some repeated distance, so p lies on the perpendicular bisector of a chord. For odd n every chord bisector is a dihedral symmetry axis through a vertex of R. Orient this axis through that vertex and let ρ≠0 be p's signed radius. Set θ=π/n. The s+1 distinct squared spokes are a_j=1+ρ²−2ρcos(2jθ), j=0..s. The s old squared chords are b_k=2−2cos(2kθ), k=1..s. Every old value must occur in the longer list: deleting one index h gives the old list, in increasing order if ρ>0 and decreasing order if ρ<0.

There are two index runs left, 0..h−1 and h+1..s. Since s≥5 one of them contains three consecutive indices. On each run in the positive case the matching target index is either k=j+1 (left) or k=j (right). The successive gap magnitudes, apart from a common factor, are sin((2j+1)θ). Two consecutive gap ratios comparing a fixed shifted and unshifted list cannot be equal unless the shift δ is a multiple of π, by

    sin(u+δ)sin(u+v)−sin(u)sin(u+v+δ)=sin(v)sin(δ).

For a positive match the target shift is δ=2θ or 0 and v=2θ. The shifted left run cannot contain three indices; a triple in the right run forces ρ=1 from any one nonzero gap. This is an already occupied vertex. On a negative match one has k=C−j throughout the run, with C=s or s+1. Ordering in reverse, the gap uses sin((2C−2j−1)θ)=sin((2j+1)θ+(n−2C)θ). The signed shift is ±θ, which gives contradictory ratios on three consecutive indices. This excludes every noncentral additional point. The center uses one fresh radius: an old unit chord would require a 60° central angle and hence 6 dividing the odd n.

## A nine-distance global cutoff

An independent finite exact computation treats all odd n=11,13,15,17,19 at the common budget of nine lengths. Let T_0=2, T_1=z, T_j=zT_(j−1)−T_(j−2) with z=2cos(2π/n). The monic polynomial 1+∑_(j=1)^s T_j has as roots 2cos(2πk/n), 1≤k≤s. Remove the factors from each proper odd divisor d≥3 to get the minimal polynomial of z: its degree is φ(n)/2 since adjoining exp(2πi/n) to the real field has degree two. All computations take place in this exact field. Each noncentral signed radius produces s+1 distinct squared spokes 1+ρ²−ρT_j, while only 9−s fresh lengths may occur. Thus at least (s+1)−(9−s) spokes have old lengths, at least two for every order listed. Two specified different old chords u,v at slots j,k determine ρ=(v−u)/(T_j−T_k). The checker enumerates every pair and tests the union of the resulting spokes and old palette in the number field. The only admitted nonzero ρ is the already occupied value 1.

| n | Extra distances beyond old chords | Different signed-radii trials | New noncentral sites |
| --- | ---: | ---: | ---: |
| 11 | 4 | 162 | 0 |
| 13 | 3 | 362 | 0 |
| 15 | 2 | 698 | 0 |
| 17 | 1 | 1,290 | 0 |
| 19 | 0 | 2,162 | 0 |

The center is allowed through n=17; at n=19 it would introduce a tenth length. This excludes all these cores on a 19–21-site nine-distance one-rare board. The only size-19 exception to the size bound is the regular 19-gon itself, whose nine chords each occur exactly nineteen times. The executable is regular-odd-observers.js at 6dc21025925f23edbfae901d1bff0a5142dbe4f8. Run it as `node regular-odd-observers.js n 9` at each listed n.
