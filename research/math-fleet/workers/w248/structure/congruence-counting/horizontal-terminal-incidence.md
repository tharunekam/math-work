# Horizontal edges in the last two projective layers control the original signed terminal ratio

For every modulus n ≥ 4 let D be the **signed** diameter, P the size of its signed penultimate sphere, and T the size of its signed terminal sphere. In the quotient by the central sign let t and q be the numbers of sites at heights D and D−1, respectively. Let E and F count undirected projective edges within those respective layers. Empty layers have zero vertices and edges. Then

    P ≥ 2q,
    P + 2E − 2F ≥ 2 ceil(3t/2).

There is no restriction on the sizes of these spheres. Writing T=2t+s with s the number of unpaired terminal signs, failure of the original last comparison requires

    2(E−F) > 2 ceil(3t/2) − (2t+s).

Thus, for example, a fully paired terminal failure requires at least floor(t/2)+1 extra horizontal edges in the last projective layer when t is even, and at least (t+3)/2 extra edges when t is odd. The integer ceiling in the displayed necessity is the exact version. On even levels both horizontal layers are empty and the additional split contribution proved in even-terminal-three-halves.md applies.

## Signed comparison at every size

A projective site has height equal to the lesser of its two signed heights. Unsynchronized heights occur only on pure translations, with positive height k and negative height min(k+2,m), where m is the mixed distance. A terminal split therefore has the form −T^(εk), ε=±1, with D=k+δ for δ=1 or 2. Let s1 and s2 count these two defects. At the levels treated by the large-modulus argument we have k≥2 and k+1<n/2. Distinct orientations and their inward or outward sites are then unambiguous.

Over the q projective sites of height D−1 the original graph has exactly 2q−s1 penultimate signs. For every defect-two split, its negative inward neighbor has height D−1 by the k+1 pure upper bound and adjacency to the split. Its projective height is k−1=D−3. For each defect-one split its negative inward neighbor is also in the penultimate layer unless it is itself a defect-two split. Write i1 for the number of defect-one splits with no such inward terminal. These i1 additional negative signs have projective height D−2. This gives P≥2q−s1+s2+i1. The exceptional defect-one splits have distinct inward defect-two splits, so s2+i1≥s1. In particular P≥2q even when t=0.

Every one of the t projective terminal sites has three distinct right neighbors; precisely 3t−2E edges go to the height-D−1 layer. Each of the latter q vertices has a neighbor at D−2 along a shortest path. Its same-level edges consume 2F of the total directed degree slots in that layer. Hence 3t−2E ≤ 2q−2F.

There is a further loss of one slot at the outward site of each defect-two split whose outward site is not itself a defect-one split. Let c count these. By the signed split-star theorem the positive outward shear T^(ε(k+1)) has height D−1, so its projective site has the predecessor T^(εk) at height D−2. Its negative sign has height at least D−1, and by the definition of c has height exactly D−1. Its shortest word cannot have its last step from the aligned inward site: only the corresponding right shear can traverse that edge and its signed predecessor would be the negative split at height D. Thus a second, distinct, projective neighbor is at D−2. The c outward sites are distinct. Counting slots now gives 3t−2E ≤ 2q−2F−c and consequently

    P ≥ 2 ceil((3t+c)/2) + 2F − 2E − s1 + s2 + i1.

The initial result follows by omitting the nonnegative corrections. The argument includes t=0, the case of a single orientation in the finite direct checks, and arbitrary terminal populations.

## Boundary checks

At n≥1341 the proven large-level cutoff k≤93n/200 gives k+1<n/2. Even n from 54 through 1340 are covered by the archived twelve-frame Euclidean word certificate in verify-even-three-halves.cjs. For each of the 644 odd n from 53 through 1339 the new verifier multiplies out a Euclidean mixed word with translation residue of absolute value b and cost a≤b. Appending a shear at k0=ceil((b+a)/2) gives a mixed word no longer than k0, and k0<n/2. Both signs are available on every subsequent exponent through the midpoint, so every split has k<k0. The signed radius-three ball is too small for any level n≥4 and D≥4 implies k≥2. The literal physical four-generator traversal at every n from 4 through 53 directly establishes both displayed unrestricted inequalities. It also checks the sharper formula whenever the actual split positions satisfy the nonwrap condition.

Run `node verify-horizontal-terminal-incidence.cjs` to reconstruct all 66 physical calibrations, including the defect-two split at n=81, the defect-one split at n=87, the empty projected terminal layer at n=89, and both defects at n=101. At n=101 the original signed counts are T=32 and P=234, with t=14, E=6 and F=43; the horizontal-incidence bound gives 116. These inequalities apply to the original penultimate signed sphere and do not presume full unimodality.
