# Affine symmetries of the bare sample 227

The forbidden assignment assigning defect 30 to projective direction 980 has
a singleton orbit under all affine coordinate changes preserving the sample's
bare table. This table contains 218 signed entries before any first host is
fixed. The numerical labels are the usual seven base-three digits. The
forbidden assignment itself is absent from the symmetry input.

Let D(d) be the prescribed sum of the three points on a Steiner line containing
a pair of difference d. An affine map with linear part T carries the table to
itself precisely when its domain is preserved and D(Td) = T D(d) throughout
that domain. The translation term disappears from differences and from triple
sums in characteristic three. The vertical projective direction is the unique
one prescribed defect zero. Thus T acts by (x,z) ↦ (Ax,ℓ(x)+kz), with A
invertible, ℓ linear and k equal to 1 or 2.

The horizontal projection of the domain away from zero is exactly the set R
of 72 ordered differences of the nine cap points K. Any possible A preserves
R. Since zero belongs to K, the image A(K) is a nine-clique through zero in
the Cayley graph with connection set R. The verifier lists its eight other
vertices in increasing order, extending a partial list only by common
neighbors and pruning when too few remain. Exactly 18 cliques occur: the
nine sets K−p and the nine sets p−K for p in K. Consequently A is the linear
part of an affine symmetry of K, or the negative of such a part.

The row with index 3 is the origin. Rows 1, 0, 7, 2, 8, 6, in that order,
are its six coordinate basis vectors. All indices are zero-based. For each
of the 362,880 row permutations, the image of this affine frame determines
a candidate affine map. Requiring the two further rows to map correctly
leaves 144 affine cap symmetries. The signed alternatives have 288 distinct
linear parts. For each part the verifier enumerates 729 forms ℓ and both
possible k. Of the resulting 419,904 maps, exactly the identity sends every
signed prescribed pair to a prescribed pair of the correct defect. As a
second necessary check, only the positive horizontal identity preserves the
multiset of projected defects over every horizontal direction.

Hence the full affine group of the bare table consists of all 2,187
translations. The original 27-point plane is the full preimage of K, and the
Sidon cap has no nonzero horizontal translation symmetry. Marking that plane
leaves precisely the three vertical translations. All these transformations
fix the direction and the oriented defect, so the orbit of (980,30) consists
of (980,30) alone.

Run `python sample-227-stabilizer.py` from the constructions directory.
The verifier checks the Git blob identities of its original inputs before
reconstructing the bare table. Its complete output is in
`sample-227-stabilizer.json`.
