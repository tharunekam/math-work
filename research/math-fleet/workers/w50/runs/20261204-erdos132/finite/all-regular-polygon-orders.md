# A uniform linear bound for two complete concentric regular polygons

Let the two orders be n ≥ m ≥ 1, let N=n+m and let R count the positive distances occurring on at most N unordered pairs in their union. The center, relative rotation, and distinct positive radii are arbitrary. The argument below gives N ≤ 20R+30. It proves divergence for this full family. It is a mathematical derivation pending formal integration of the ordered chord lists and the physical counting lemmas.

## The three spectral lists

Write O and I for the within-polygon spectra of the order-n and order-m polygons. Let C be the set of cross distances. Each length has at most n occurrences inside the first polygon and m inside the second. A fixed angular quotient occurs exactly gcd(n,m) times. At most two quotients give the same cross distance, since a circle and a vertical line have at most two intersections. Squaring is order-preserving throughout.

If m does not divide n, n*m ≤ 2*gcd(n,m) *(R+|I|), since a cross distance outside I has multiplicity at most n+2*gcd(n,m) ≤ N. Inverse pairing gives 2|I| ≤ m. The integer order bounds 2*gcd(n,m) ≤ m and 3*gcd(n,m) ≤ n imply 2N ≤ 5R.

For the remaining cases m divides n. The angular quotients form all n-th roots. If the unit relative phase t satisfies t^(2n) ≠ 1, equal cross distances give identical angular quotients. Consequently |C|=n and every cross length outside I occurs at most n+m times. Thus n ≤ R+floor(m/2), and N ≤ 4R. This includes n=m.

## An obstruction to three consecutive matches

For finite ordered sets X,Y, read their sorted union and write one mark for a common entry and one gap for every entry of the symmetric difference. If the common entries have no run of three consecutive marks, s=|X∩Y| ≤ 2(|X△Y|+1). As |X|+|Y|=2s+|X△Y|, this gives

    |X|+|Y| ≤ 5|X△Y|+4.

A mark run of length three gives three consecutive values simultaneously in both ordered sets. Suppose each list is sampled at angular pitch θ from a curve A−B*cos(α+jθ), in increasing order, and the centers A of the two curves differ. Every consecutive triple x,y,z satisfies

    x+z−2*cos(θ)*y = 2*(1−cos(θ))*A.

For θ=2π/n and n≥2 the factor 1−cos(θ) is nonzero. Thus three consecutive marks are impossible, independently of either amplitude or initial phase. Lists of length less than three satisfy the same conclusion immediately.

## Divisible unequal orders, exceptional phases

Here n≥2m and t^(2n)=1, so the n cross angles have offset 0 or π/n modulo 2π/n. Folding the angles into [0,π] lists C in ascending order with pitch 2π/n. For n=2k the two cross list sizes are k+1 and k. For n=2k+1 both sizes are k+1. O has k=floor(n/2) entries and the same pitch. O has its squared-distance center 2a², while C has center a²+b². The radii a,b differ.

Every distance in O minus C is rare because its only contributions are within the two polygons. A length in C minus O has at most 2m cross pairs and m inner pairs, totaling at most 3m ≤ N. Hence |O△C| ≤ R. As |O|+|C| ≥ 2 floor(n/2), the obstruction gives n ≤ 5R+5. In particular N ≤ 20R+30.

## Equal orders, exceptional phases

Now n=m, k=floor(n/2), and |C| ≤ k+1. Both internal spectra have k elements. They have equal angular pitch but different centers 2a² and 2b². Write D=|O△I|. The obstruction gives 2k ≤ 5D+4. Since |O∪I|=k+D/2, at least D/2−1 internal distances lie outside C. All of them are rare. Thus D ≤ 2R+2, then n ≤ 10R+15, and finally N ≤ 20R+30. Orders n=1 and n=2 already satisfy the asserted bound.

Neither bound on a cross spectrum requires an order relation between the physical radii. Choosing the order-n polygon as the first ring therefore loses no configurations.
