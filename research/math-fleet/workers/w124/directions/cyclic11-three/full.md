# Exhaustion of all three-transversal C11 direction quotients

The companion census.md explains the two possible fibre types and the
complete enumeration of 53 tactical quotients. All 53 have now been tested
for unrestricted label assignments in F11. Each fibre of type A allocates
five distinct within-fibre differences among five 2-subsets in 120 ways.
A fibre of type B has 20 choices, as in the four-transversal search. After
normalizing the first transversal row and first fibre column to zero, each
other column contains two distinct nonzero residues. The two affine
classes of three-element subsets give two choices for an arbitrarily
selected first pair of fibres, by row permutation, change of zero row and
common nonzero scalar. We choose a restrictive pair independently for each
quotient and test both cases. The second column labels are the two remaining
elements of its affine representative, in their displayed order.

For every pair of fibres the three transversal differences leave eight
unused residues. Each shared sparse row contributes a translated difference
set of its two internal shapes. For the pair to occur in a design, these
sets must partition the eight residues. The allowed shifts also give a
necessary condition across each sparse row. Namely, if two fibres in that
row have coordinate origins u and v, then v−u is among the pair's allowed
shifts for this row. Every chosen set of three or more fibres must admit
such consistent origins in each of its shared rows. Origins in separate
rows can be treated independently as a necessary condition.

exhaustive.cpp computes all realizations of each eight-residue target and
extracts its marginal shift sets. It extends a partial assignment of
transversal column vectors and within-fibre shapes, requiring every affected
row to admit all of its pairwise marginal differences simultaneously.
The 106 complete searches rejected 7,919,753 partial assignments. There
are no complete records satisfying these row conditions.

cross_rows.cpp and marginals.hpp recompute the pair tables by fixing the
first difference set at offset zero and then restoring every global shift.
They use the weaker triangle sumset obstruction during partial assignments,
which generates a different search tree. For any assignment reaching six
fibres they exhaust the offsets of all points in each sparse row relative
to its first fibre. The 106 searches rejected 8,007,555 partial assignments
and again left zero complete records. No full ambient proof is asserted.

    g++ -pipe -O2 -std=c++17 -Wall -Wextra -Werror -pedantic exhaustive.cpp -o row-search
    g++ -pipe -O2 -std=c++17 -Wall -Wextra -Werror -pedantic cross_rows.cpp -o cross-rows
    for q in $(seq 0 52); do
      for t in 0 1; do
        ./row-search "$q" "$t" -1 candidate- < input.txt
        ./cross-rows "$q" "$t" -1 candidate- < input.txt
      done
    done

The first integer in input.txt is the number of quotient classes; the
second is the number of initial affine classes. The file lists all six
columns of the matrices in quotients.jsonl, followed by the two affine
representatives. The two aggregate JSONL receipts each contain exactly one
completed record for every pair of quotient and affine-class indices.
Together with the independent exclusions for four or more transversal
rows, this proves that a C11-invariant Steiner 2-(66,6,1) design, if it
exists, has at most two transversal base block orbits.
