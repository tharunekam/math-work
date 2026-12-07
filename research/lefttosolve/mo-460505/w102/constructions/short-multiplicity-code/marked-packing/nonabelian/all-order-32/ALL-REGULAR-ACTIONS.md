# No regular permutation group on the 32 marks of an ambient equality packing

In the regular ternary model at a weight-twelve pivot, the other squared weights sum to at most 288. Equality forces 32 marks of weight three. The 72 selected nonpivot hosts each determine a block of four of these marks. A pair belongs to at most one block, and each mark belongs to nine blocks. Under these hypotheses no permutation group preserving the 72 blocks acts regularly on the 32 marks. The action in this result may be purely combinatorial.

A regular group is identified, by the orbit of a chosen mark, with its own left-translation action on its 32 elements. The seven possible abelian presentations were handled independently in the sibling binary, cyclic, and mixed-abelian proofs. This directory certifies the conclusion for all 44 nonabelian possibilities.

## The regular-action census

Every group of order a power of two has a central subgroup of order two. The class equation gives even center size, and a finite group of even order contains an involution. We recursively extend every smaller quotient group H by a central binary kernel. With a normalized section, group multiplication on H times F2 takes the form (x,e)(y,d)=(xy,e+d+f(x,y)). Normalization sets f(1,x)=f(x,1)=0. Associativity is exactly the linear system f(x,y)+f(xy,z)=f(y,z)+f(x,yz). Changing the section adds a coboundary h(x)+h(y)+h(xy). Exact binary row reduction enumerates one representative of every normalized cocycle modulo these coboundaries. The program then tests group isomorphism by extending images of a generating sequence, checking multiplication by each generator throughout the generated subgroups. The recovered numbers of classes at orders 2, 4, 8, 16 and 32 are 1, 2, 5, 14 and 51. Distinct central quotient presentations are deduplicated by actual isomorphism.

For each nonabelian group, develop every orbit of labelled four-subsets. Reject an orbit having any repeated unordered pair. Left invariance lets us decide compatibility of any two surviving orbits using the disjointness of the sets of neighbours covered at the identity. A stabilizer acts freely on four elements, so each orbit has 8, 16 or 32 blocks. All compositions of 72 into these sizes were tested. Seventeen of the 44 nonabelian groups admit no abstract packing. Across the other 27 labelled regular actions, there are 38,288 packings, partitioned into 306 orbits by the actual group automorphisms. A single unlabelled incidence system may occur for several regular actions.

## Ambient chart restrictions

For a hyperplane missing the pivot, let X be the nonpivot marks on it and n=|X|. The equality geometry requires 8<=n<=18, exactly n-8 whole marked blocks inside X, and no block with exactly three members in X. There are 729 such hyperplanes. Each mark occurs 243 times and each pair 81 times. A triple containing a covered pair has 27 occurrences. For a triple with all three pairs uncovered, the possible count lies from zero to 27.

For n>=10, X contains at least two original host planes. Two disjoint marked blocks span disjoint original planes, since ordinary points belong to a unique host. Their rank-six span has only one containing hyperplane. If no two entire blocks are disjoint, two intersecting distinct host planes span rank five, admitting at most three hyperplanes missing the pivot. Thus the multiplicity of such a labelled X has a directly checkable upper bound of one or three.

The sum of P(n)=14n-6 binom(n,2)+binom(n,3)=n(n-8)(n-13)/6 over the 729 hyperplanes is at least 1,728-27u, where u counts wholly uncovered triples. Its positive terms arise only at n>=14. The fixed-block checker enumerates all complete traces containing a representative block from each orbit, weighting by orbit size. Each eligible X is counted exactly n-8 times. This double count uses the abstract action on candidate subsets; it imposes no action on actual ambient hyperplanes. It excludes 168 automorphism classes. A second exhaustive positive-part test supports every integral linear combination of the first four binomial moments. Its explicit strict witnesses exclude a further 75 classes. The scalar verification uses exact integer arithmetic.

Literal point permutations transport these results and previously proved abelian incidence obstructions. Each stored permutation maps the entire source block set bijectively to the target block set. After transfers, 300 of the 306 classes are excluded. The six outstanding action classes contribute 320 labelled packings and are all isomorphic to a single incidence system, group 10 class 4 in this particular enumeration. Its five orbit bases are {0,1,8,9}, {0,2,16,18}, {0,3,7,20}, {0,5,24,29}, and {0,6,11,17}.

## The final twelve hyperplanes

Every triple of marks in the remaining incidence system has a covered pair, so the required cubic total is exactly 1,728. There are 256 candidate subsets of size 14, eight of size 16, and none of size 15, 17 or 18. A direct membership branching calculation and an independently written fixed-block orbit calculation recovered the identical 264 labelled subsets.

The 256 size-14 subsets divide into four families of 64. Every member of each family contains the same two disjoint complete blocks. The underlying original planes span a common rank-six subspace, so at most one physical hyperplane can realize any member of that family. Each of the eight size-16 candidates also contains two disjoint complete blocks and hence has multiplicity at most one. Consequently the contribution of all positive terms is at most 4 P(14)+8 P(16)=568. This contradicts the required total 1,728. The certificate gives the two common four-point blocks and every member bitmask in each of the twelve families.

## Reproduction

Run `bash replay-all.sh` in this directory. Node.js and ordinary Unix comparison tools suffice. It independently regenerates the groups, all labelled incidence inventories, orbit representatives, the two finite moment censuses and the last rank-six span check. The final audit applies all 138 explicit relabelings to actual 72-block systems, then propagates verified exclusions in both directions. The sibling abelian tests are separate archived prerequisites for those transfers.

This result excludes regular groups on the 32 equality marks. It leaves asymmetric equality block systems and transitive groups with no regular subgroup open. The registered incidence theorem still requires a complete solution.
