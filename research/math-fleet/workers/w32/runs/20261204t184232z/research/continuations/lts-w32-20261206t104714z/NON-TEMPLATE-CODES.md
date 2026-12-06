# Antipodal-free non-template CRT codes: actual balanced construction and vector-syndrome obstruction

Research only. No exact root proof or official checker acceptance.

## Construction and exact binary optimum

For each of m distinct split primes choose ONE oriented slot f_j(x,y)=x+s_j y (mod p_j), with s_j^2=-1 mod p_j, and two distinct residues in it. A binary word labels a Gaussian CRT coset of index P=product p_j. Two words match in some designated slot iff they are not bitwise complements. Consequently, for arbitrary binary word families C,D, complete designated-slot cross coverage is equivalent to C intersect complement(D) being empty, so |C|+|D|<=2^m. In the balanced case the sharp maximum is 2^(m-1), attained by choosing one representative of every antipodal pair and using the same family on both sides. Lifting to Gaussian cosets allows disjoint physical color sets even with shared word labels. This is not a claim about unrestricted residue families.

A common template is a single tuple of residue values such that every cross edge matches that template in at least one slot. Not all optimal binary codes admit a common template. For four slots, for instance C={0,1,13,12,11,10,6,7} in low-bit-first integer notation, verified by exact exhaustive enumeration. The code contains no complementary pair. The independent enumerator explicitly tests every one of the 16 possible binary templates. Values outside the binary alphabet cannot create new matched slots. All 256 choices of one representative per antipodal pair were enumerated: 152 admit no template, 104 do. This finite result is checked independently by a second exhaustive recursion.

For the actual Gaussian construction use two separated blocks of four distinct primes and a code of size eight in each. There are 64 tag cosets, each of index P across the eight oriented primes. Select nearest lattice representatives of all tags using Gaussian integer CRT. Both colors use the same tag universe, alternating distinct nearest points. Complete cross coverage holds in each block even for different tags. The masks are actual points, not necessary conditions or envelope counts. Their occupied radius is O(sqrt(P)*sqrt(1+n/64)) for equal quotas up to a constant; exact finite experiments use nearest alternating selection rather than enforcing quotas. For n=o(P), the radius is far below the full rational CRT period P. No sum(log(p)/p) growing-family asymptotic gain is established.

For finite actual masks it is essential to check both orientations, since the unused orientation can create accidental matches. The exact template search branches on the first uncovered cross edge, trying each available slot-value match. If a previously assigned slot mismatches, that slot cannot be used on that branch. Induction on unassigned slots proves completeness of the search. Every one of the 108 tested masks fails to admit a common template even allowing both orientations. For all 18 selected block certificates the independent review finds a much simpler witness: two edges each have exactly ONE matching oriented slot, the same slot but with different residue values. No single template can cover both. The saved witness indices refer to the saved A,B arrays, zero-based. This proves non-template status for the actual coordinate masks, not only their nominal code families.

## Difference syndrome lower bound

For arbitrary code families and tag quotas a_c,b_d>0, the oriented difference syndrome determines the signed coordinatewise binary differences (since the two residues differ and p_j is odd). Distinct signed difference patterns have disjoint sets of Gaussian difference vectors. For each pattern sigma, take any tag pair c,d giving sigma. The finite sets A_c,B_d in the torsion-free additive group Z[i] satisfy |A_c-B_d|>=a_c+b_d-1, by sorting both along an injective real linear functional and taking a monotone chain. Thus

    |A-B| >= sum_sigma max_{c-d=sigma}(a_c+b_d-1).

This generalizes the injective ordered-tag-pair bound to collisions among code pairs. With equal quota q and same code family C, |A-B| >= (2q-1)|C-C|. Independent four-slot code enumeration gives:

    template status     |C-C|   number of optimal codes
    admits template      27       8
    admits template      39      96
    no template          39       8
    no template          45      80
    no template          47      64

For k independent four-slot non-template codes with all 8^k tags occupied and equal quota q, |A-B| >= (2q-1)39^k. Dividing by R_X=max_{1<=d<=X} r_2(d), for X an actual squared height bound, gives a lower bound on the ACTUAL scalar palette, but without a sufficiently strong uniform upper bound on R_X this does not exclude the root. No claim that the syndrome count equals the scalar palette. This code family uses rational planar coordinates rather than a common independent multiquadratic sign cube.

## Experiment and review

108 deterministic parameter choices: three separated prime systems, n=32,64,128, twelve residue offsets/code choices each. All are primitive (gcd of actual squared distances 1), full coverage in both blocks, and non-template in both blocks. Complete histograms on 774144 pairs reproduced by separately formulated BigInt dot-product recount. Best palettes 714,2413,6960 respectively; much worse than compact grid and preceding complete-cover constructions. All nine selected winning histograms and 18 two-edge witnesses checked by independent BigInt subtraction and oriented equality. The second enumeration uses all 81 ternary vectors and tests realizability, rather than inserting pairwise difference patterns. Source and outputs committed; independent human review not available. The selection of twelve deterministic trials, offsets, and nearest-point tie-breaks is discretionary; no global optimality over all physical masks.

Two elementary standalone Lean lemmas encode binary agreement and the two-edge contradiction. They are staged only, not compiled. Repaired 468-declaration workflow 47629907306 still queued at observed job 146019819256. Clean 450-declaration receipt remains authoritative. Local lean/lake unavailable. Root page still open, canonical exact proof absent at current upstream main lookup, pending API inaccessible; no submission.
