# No nonabelian generalized-dihedral group acts regularly on a 32-mark equality packing

Let A be an abelian group of order 16 and let G be its generalized dihedral group, with an involution s acting by inversion. An equality packing would consist of 72 four-element blocks on G, with the left regular action preserving the blocks and every unordered pair used at most once. Every point lies in nine blocks and therefore has 27 covered neighbours among its other 31 points. At the identity at least 12 of the 16 neighbours in the reflection coset As must be covered.

For any base block B, the stabilizer acts freely on its four elements and has order 1, 2 or 4. The translates of B cover an ordered pair (u,v) exactly m/|Stab(B)| times, where m counts ordered pairs (x,y) in B with right difference x^-1 y = u^-1 v. Each such pair prescribes the unique left translation taking x to u. Each translated block arises |Stab(B)| times among all translations. Thus a right difference can occur at most |Stab(B)| times.

If the stabilizer is trivial, no involution can be a difference, since reversing an ordered pair gives the same difference. All reflections are involutions. Every such block therefore lies in one coset of A and covers no reflected difference.

A block with stabilizer of order two is impossible. Normalize it to contain the identity and write t for its stabilizing involution. If t belongs to A, it is central in G. The two disjoint pairs in the two orbits of left multiplication by t give four occurrences of the same right difference t. If t is a reflection, the block is {1,t,x,tx} with x in A other than 1. The distinct unordered pairs {1,tx} and {x,t} have right difference tx in both orientations, since x^-1 t = tx and tx is an involution. Both cases give four occurrences with a stabilizer of size two.

A stabilizer of order four gives the coset orbit of a subgroup H of order four. Each such H contains a nonidentity element of A[2]. If H meets the reflection coset, its intersection with A has order two and H covers exactly two reflected differences. Different selected subgroups share no nonidentity element by pair uniqueness.

If |A[2]| is at most 4, at most three compatible subgroup orbits can occur. Together they cover at most six reflected neighbours of 1. Twelve are required. If |A[2]|=8, only eight elements of A are noninvolutions. A free block orbit would require twelve distinct noninvolutory differences inside A. Nine subgroup coset orbits are then necessary to obtain 72 blocks, although only seven nonidentity elements of A[2] are available.

This excludes all four nonabelian generalized dihedral groups of order 32, with rotation groups C16, C8 x C2, C4 x C4 and C4 x C2 x C2. For rotation group C2^4 the whole group is elementary abelian C2^5. Abstract packings then exist and their ambient geometric exclusion was proved separately.

The independent JavaScript verifier constructs the full group table, checks every associativity triple and develops all 35,960 four-subsets in each group. It detects collisions using actual unordered point pairs. It then checks the central rotation inventory and the reflected neighbours of the identity. Run `node check-dihedral-orbits.mjs` and compare stdout with dihedral-literal-orbits.json. The computed inventories also agree with a separately implemented Python enumeration.
