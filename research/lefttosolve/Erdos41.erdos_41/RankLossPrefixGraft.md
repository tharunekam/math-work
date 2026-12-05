# Cubic-cardinality dilation with bounded rank loss in arbitrary prefix grafting

Written theorem, not a kernel certificate. This refines DiameterIndependentPrefixes.md at the price of a bounded number of deleted input terms and an additive height intercept. It gives a diameter-independent eventual cubic cost of order m^3 instead of m^6; it does not replace that note's stronger zero-loss all-deadline statement.

## Statement

Let P be a nonempty finite nonnegative integer B3 set of size m, diameter maximum M, and let T=(a_i) be any finite or infinite strictly increasing nonnegative integer B3 row, indexed from 1. Define

    B=m(m+1)/2,  R=2m^2,  q=m+1,
    L=6R+1,  Q=qL=(m+1)(12m^2+1),
    K=B(B-1)+3mB.

There is a subset of at most K indices of T to delete. On the retained indices j_1<j_2<... there exist offsets 0<=r_i<=R, and an integer C in (3M,3M+q], such that

    b_i=C+Q a_(j_i)+q r_i,

and P followed by the b_i is a strictly increasing B3 row. In particular j_i<=i+K. The number of deletions and the dilation factor are independent of the values of the prescribed prefix and of the length of T. All statements allow repeated summands in the triple uniqueness condition.

Consequently if a_i<=D i^3, the new tail obeys

    b_i <= 3M+q(R+1)+QD(i+K)^3.

For an infinite input with limsup a_i/i^3 <= D this gives limsup b_i/(m+i)^3 <= QD. For finite n, a minimizing input of length n+K yields a rooted row of length m+n with precisely the old prefix and this shifted-deadline bound using D=d_(n+K). This is a conditional transfer of the unrestricted cubic-budget problem to any finite prescribed prefix, with lower dilation at the cost of a rank shift. It does not assert an unshifted minimax bound with factor Q.

## Proof

Choose a missing residue t of P modulo q, and take C to be the first integer greater than 3M in that residue. All trial values b are greater than 3M and strictly increase with the input index because L>R.

For any fixed nonnegative u,v, a *reduced record* of type (u,v) is a pair of multisets I,J of input indices with disjoint supports and cardinalities u,v. Its unperturbed value is z=sum_(i in I) a_i - sum_(j in J) a_j. Two properties follow immediately from B3:

* If 1<=u+v<=3, for fixed u,v,z there is at most one reduced record. Indeed compare two records by moving all negative terms to the opposite side, obtaining equal multisets of length u+v by padding the equal sums to length three. Their signed multiplicity functions are equal, and reduction uniquely determines their positive and negative parts.
* If u+v=4, for fixed u,v,z and a fixed index i, there is at most one such record with i on its positive side and at most one with i on its negative side. In the same comparison, cancel a shared occurrence of a_i from both sides before applying B3 at length three. This is the shared-vertex observation of DiameterIndependentPrefixes.md.

Take any prospective triple-sum equality on the graft, with old multisets O,O' and k,l new terms. Cancel common new indices, if any, and pad both sides back to length three by copies of a fixed member of P. This operation does not turn a genuine multiset collision into a trivial equality. We may therefore assume that the new index multisets are reduced, with cardinalities k,l. If either side is old-only and the other is not, its sum is at most 3M while the other exceeds 3M. Old-only equalities are trivial by B3. If k=l=3, the equality implies |L(sum a - sum a')|<=3R<L; hence the input triple sums, and thus the multisets, agree. If {k,l}={3,2}, reduction modulo q forces the single old entry to be congruent to t, impossible. These exclusions leave k,l>=1 and 2<=k+l<=4.

For every fixed old-data choice O,O',k,l the prospective equality forces

    |Qz - (sum O' - sum O + (l-k)C)| <= 3qR.

The interval for z has length 6R/L<1. Thus there is at most one possible integer z, independent of all choices of offsets. This is true for negative z as well.

### Delete the globally unique short records

For k=l=1, the two old multisets are unordered pairs. If they agree, equality is trivial (the input indices are distinct in a reduced record). Otherwise orient the two distinct old pairs in any fixed order. There are at most B(B-1)/2 choices, each giving at most one reduced input record of type (1,1) by the first uniqueness property. Mark its at most two indices for deletion.

For k=2,l=1, orient the equality so the side with two new terms is first. There are mB choices of the old singleton and old pair. Each gives at most one reduced record of type (2,1); mark its at most three indices. This handles the reversed orientation too.

Delete the union of marked indices. Its cardinality is at most 2[B(B-1)/2]+3mB=K, even for an infinite input. No choice of offsets on the remaining indices can now cause a genuine collision of these short types.

### Handle the four-slot records by a bounded online choice

For k=l=2, the old singleton values must differ: if they are identical, the no-carry comparison of two input pair sums recovers identical new pairs (B3 implies B2). Orient the two distinct old values once; there are m(m-1)/2 choices.

For k=3,l=1, orient the side with three new terms first. There are B choices of the old pair. Together these are exactly m^2 old-data choices. For each choice the possible z is unique. The second uniqueness property shows that a fixed retained index occurs in at most two reduced records of that type and value (at most one per sign). Hence at most 2m^2=R records containing the current index can cause a new collision.

Process the retained indices in increasing order, preserving the B3 condition. A newly created genuine equality must involve the current index after cancellation, since otherwise the padded reduced equality uses only previously placed elements and would already violate the induction hypothesis. For each potentially conflicting record containing the current index, the exact offset equation is affine in its trial offset with a nonzero coefficient (the record is reduced). It therefore forbids at most one integer trial offset. At most R offsets are forbidden among the R+1 choices, and the least allowed one extends the row. This induction also works on every finite stage of the infinite retained input.

The resulting row is B3, by induction, including all triple multisets with repeated entries. At most K original indices were deleted, so j_i<=i+K. The height bounds follow from C<=3M+q, r_i<=R and the asserted input bound. In the limsup version, use any D'>D for all sufficiently late input indices and let D' decrease to D. This completes the written proof.

## Sharpness of the missing-residue step within this method

There is no uniformly smaller upper bound than m+1 on q if the rule is to require a residue missed by every m-point prescribed prefix. Let U=lcm(1,...,m). Choose increasing p_0,...,p_(m-1) with p_i congruent to i modulo U and p_0=0. They can be chosen to form a B3 set by taking p_i>3p_(i-1): all triples with different multiplicity of the largest entry are then separated, and equality at the same multiplicity reduces to a shorter old sum, which is unique by padding. Every modulus 1<=q<=m is covered, since it divides U and the first q indices give all residues. The m+1 step is therefore sharp for this particular tagging construction. No claim of optimality for the overall graft factor is made.

## Audit

Independent exact BigInt regression script verify_rank_loss_graft.mjs (commit 97a31c8217fe00d0acd5354bd9c8f4aca7bcd87e): 284 graft instances; 377149 reduced short records checked for uniqueness; 1453 deletions in 158 cases; 2206 retained tail points and 2232 direct full-triple candidate checks; 26 nonzero offsets; 24 planted four-slot configurations and 16 extremely large-diameter prefixes. All final B3 checks passed. The script uses direct unordered triple-sum enumeration for every trial, rather than the four-slot conflict proof, and does not redo any finite minimax search.

Before this work the branch tip inspected was 4778f094353b14765d6ba860bd2eb711a64f513f. Its diameter-independent prefix result and subsequent concurrent structural/certificate work were preserved. The official root page and generated desk brief report open with no active desk agent; the latest other-agent notes give a checked constant upper bound (27/2)^(1/3) for the liminf, not its vanishing. No new desk lease or duplicate numerical shard was taken.

Original depth-15 hosted run 47496292885: all four range jobs and tally succeeded. Individual committed final receipts again reconcile contiguous ranges [80,9732), [9732,19385), [19385,29037), [29037,38690), with matching source hashes; visits 1420726015+1520066998+952479364+1508493540 and the local opening 33608892 give 5435374809. The independent strict replay aggregate and the exact positive-witness kernel receipt were read. None establishes the unrestricted root. The present theorem is not Lean-verified; neither the numerical global lower bound nor an uninspected composed fixed-prefix certificate is promoted to a kernel claim.

Remaining gap: arbitrary prefixes are conditionally extendible at eventual cost O(m^3 D), but the factor still depends on m. There is no argument forcing the unrestricted minima to diverge or constructing an infinite critical row. In particular the rank-shift transfer cannot be iterated as a density-preserving graft across unbounded prefix cardinalities.
