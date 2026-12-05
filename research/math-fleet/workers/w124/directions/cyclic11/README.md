# Transversal orbits in a cyclic-order-11 direction design

Fix a semiregular C11 action in a Steiner 2-(66,6,1) design. There are six
point fibres of size 11 and thirteen base block orbits. Each base block is
represented by its six fibre cardinalities. Translating all labels in a
fibre, or simultaneously translating a whole base row, changes only the
choice of coordinates or representative. A transversal base block contains
one point from each of the six fibres.

The replication and within-fibre pair equations give sum a=13 and sum
binom(a,2)=5 for each fibre column. No row uses four points in one fibre,
since six unordered pairs would exceed the five difference classes. The
two column types are (0^5,1^3,2^5) and (0^4,1^6,2^2,3). Distinct columns
have dot product 11. Six transversal rows force all columns to have the
second type with no remaining ones. All cross contributions are then 4, 6
or 9, unable to sum to 5. Seven transversal rows already contradict the
column types.

## Five transversal orbits

After five transversal rows each column has one triple, two pairs and one
singleton left. Distinct columns must contribute 6 to their dot product.
Two triples cannot share a row. Therefore each of the six triple-bearing
rows has either 3+2+1 or 3+1+1+1. There are only six singleton incidences,
so all six have 3+2+1. The remaining two rows have 2+2+2. The latter rows
give six distinct pairs of fibres contributing 4. They consume all six
contributions of 2 from the 3+2+1 rows. Six other pairs are covered by
one contribution of 6 apiece. Thus the remaining three pairs each require
two contributions of 3. The fibre of the singleton and the fibre of the
triple in every 3+2+1 row form a pair in a perfect matching of the six
fibres. Label this matching i ↔ i xor 1. quotient5.py enumerates the
two three-fibre supports and every placement of the 2-subsets on these
constraints, reducing under the matching stabilizer. There is one quotient.
The triple→pair map is (3,2,5,4,1,0), with directed cycle (0,3,4,1,2,5).
The two last rows lie on (0,2,4) and (1,3,5).

Normalize the first transversal row to all zero by shifting each fibre;
then normalize the first fibre to zero in all transversal rows by choosing
row representatives. Each other fibre has a five-vector of row values,
with its first coordinate zero. The four other coordinates must be distinct
and nonzero, giving 5,040 possibilities. The corresponding five differences
must be distinct for every pair of fibres.

For a triple→pair edge the remaining six cross differences must be Y−X for
a three-set X and pair Y, and X must use three different internal distances.
Translate the incidence row to set Y={0,d} with 1≤d≤5. Direct enumeration
gives 220 different six-difference sets with such factors, each with unique
factors. The 220 complements have two affine classes of five-sets. Their
representatives are (0,1,2,3,5) and (0,1,2,3,6). On the first directed
edge normalize the five-vector to one of these by global nonzero scaling,
permuting the five transversal rows, and changing the zero row coordinate.
This imposes no symmetry on the design or on the table.

Build the five remaining column vectors along the directed cycle. Every
edge fixes its triple and pair shapes. In fibre i, the three internal
distances in its outgoing triple and the distance of its incoming pair
must be disjoint. The final pair's distance is the remaining one. In
opposite cycle vertices the two singleton positions must give two triples
of differences partitioning the residual six between their fibres. Finally
the remaining two 2+2+2 rows require consistent offsets around each of the
two three-fibre supports; both programs enumerate all offsets directly.

The two first-edge cases give 139 and 152 closed tables after admitting all
partner witnesses; no table completes the sparse rows. The Python and C++
programs agree on every partial count. Thus every C11-invariant 2-(66,6,1)
design has at most four transversal base block orbits. The argument does
not rule out designs having four or fewer.

    python3 -B quotient5.py
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic rank3.cpp -o rank3
    ./rank3 candidate-5- 5 0 5041
    ./rank3 candidate-6- 6 0 5041
    python3 -B check_full.py

sparse_lift.hpp constructs and counts the complete developed design if an
offset assembly succeeds. check_full.py independently enumerates the same
partial tables with NumPy and tests all translates of the two final rows
in F11. linear5.py supplies its elementary modular set operations.
The receipts all5.jsonl, all6.jsonl and full-check.jsonl record the two
independent complete calculations. The affine-class count can be reproduced
by testing all three-subsets and pairs in F11 or by comparing all affine
images of each of the 462 five-subsets in F11.

## Four transversal orbits

Four transversal rows again force the second column type. Each of the six
columns in the remaining nine rows has a single triple, two pairs and two
singletons, and two triples cannot share a row because their product would
exceed the residual dot product 7. Label the first six sparse rows by the
fibre of their triple. quotient4.cpp enumerates their columns and rejects
pairs with wrong dot product, rows of wrong size and a further transversal.
It fixes column labels already assigned while permuting unassigned labels
and the three remaining unmarked rows. A final simultaneous permutation
of the six marked fibres and arbitrary permutation of the last three rows
gives three quotient classes. The computation determines the quotient
incidences; existence of a lift is a separate condition.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic quotient4.cpp -o quotient4
    ./quotient4
