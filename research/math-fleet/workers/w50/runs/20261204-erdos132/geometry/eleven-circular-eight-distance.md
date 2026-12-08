# Eleven concyclic sites in an eight-distance configuration

Any planar finite set with at most eight positive distances and at least eleven sites on a circle lies entirely on that circle and its center. In particular its positive lengths other than the radius each occur at most n times. This strengthens the thirteen-site cutoff previously available to the diameter-endpoint rank search.

Normalize the given circle to the unit circle and select eleven of its directions, forming B. Its ratio set U=B/B has at most seventeen elements: every nonidentity ratio has a positive chord length and that length permits only the two mutually inverse ratios. Let H be the finite stabilizer of U, write h=|H|, and let k count the H-cosets meeting B. [Kneser's theorem](https://www.sfu.ca/~mdevos/notes/misc/kneser.pdf) gives (2k−1)h≤|U|≤17, while kh≥11. Hence h≥5. If k≥2 then h≤5, so h=5 and k≥3, which violates the same bound. Thus k=1, U=H, and B consists of eleven vertices of a rotated regular N-gon with 11≤N=h≤17. Because U is the full group, *all* floor(N/2) positive squared chord lengths of the host occur in B.

Consider a noncentral site q outside the host vertices. Among its eleven distances to the eleven vertices two must agree, placing q on a reflection axis of the regular host. Set ζ=exp(πi/N) and write q=tζ^j with t real and j in {0,…,N−1}; the host vertices are ζ^(2a). The old squared lengths are 2−(ζ^(2k)+ζ^(−2k)) for 1≤k≤floor(N/2). A spoke to vertex a has squared length

    1+t²−t(ζ^(2a−j)+ζ^(j−2a)).

There are at most 8−floor(N/2) new lengths, each seen at at most two vertices since q is noncentral. Therefore at least five spokes are old, and at least three old values are distinct. Subtract two distinct old-spoke equations to write t as a quotient of differences of old lengths and of two distinct traces. Reduce ζ to a primitive (2N)-th root modulo the indicated prime. All distinctions among the host traces persist, because z+z⁻¹=w+w⁻¹ in a field implies z=w or z=w⁻¹. Thus the denominator is invertible, the specialization is defined on all relevant expressions, and different old lengths stay different. The cyclotomic ring homomorphism follows from p not dividing 2N and the exact order of the chosen residue root.

For a nonzero residue t which does not put q on a host vertex, count the host spokes with old residual values and add the largest 8−floor(N/2) fiber sizes of the other residual values. This upper bounds how many vertices could belong to B: reduction may merge lengths and can only increase this capacity. The maxima over all such t and all axes are as follows. The full host is invariant under rotation, so only axis parities j=0,1 need be scanned.

| N | prime | primitive root of order 2N | maximum vertices |
|---|---:|---:|---:|
| 11 | 67 | 3 | 10 |
| 12 | 73 | 7 | 10 |
| 13 | 53 | 4 | 9 |
| 14 | 29 | 2 | 10 |
| 15 | 31 | 3 | 8 |
| 16 | 97 | 19 | 5 |
| 17 | 103 | 3 | 4 |

A zero residue t is impossible: it sends all old spokes to the same value 1 despite at least three distinct old lengths. If t=1 with j even, or t=−1 with N+j even, compare q with the corresponding actual host vertex v. At each old spoke its residual squared distance agrees with that of v. The latter is a host chord value or zero; those possibilities reduce injectively. Therefore q and v have identical actual distances to all the old pins. Any three of them are noncollinear; subtracting the squared-distance equations proves q=v. Every other nonzero residue was excluded in the table. This proves the theorem.

The consequence for rare distances follows by intersecting a fixed site-centered circle with the host circle: each non-radius length has degree at most two on circular sites and no edge to a possible center. No classification of arbitrary eleven-point or eight-distance sets is used.
