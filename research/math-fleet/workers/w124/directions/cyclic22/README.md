# Cyclic order 22 in a Steiner 2-(66,6,1) direction design

An element of order 11 acts without fixed points, and any nonidentity
automorphism fixes at most 16 points, as proved in the order-eleven notes.
An involution commuting with the order-11 element fixes a whole 11-fibre
whenever it fixes the fibre setwise. Its action on six fibres swaps all of
them in pairs, since two fixed fibres would give at least 22 fixed points.
Thus the C22 action is semiregular on three copies of Z/22.

## Block sizes and parity

An orbit shorter than 22 has length 11 and consists of blocks fixed by the
involution. Such a block is a union of three antipodal pairs. Two pairs in
one fibre would overuse the unique antipodal-pair orbit of that fibre.
Thus a short block has one antipodal pair per fibre; only one such orbit
is possible, and one is required since 143/11 is odd. Shift fibre origins
to normalize its base block to {0,11} in each fibre.

The six remaining length-22 block orbits give a 6×3 matrix A of cardinalities
in each fibre. Each row sums to 6, each column sums to 12 by replication
and sums to 32 in squares by coverage of its ten within-fibre difference
classes. Listing all columns and identifying row and column permutations
yields five possible matrices. For each row form a second matrix B whose
entries are even counts minus odd counts in each fibre. The ten within-fibre
differences have five even and five odd representatives. Summing over the
rows gives ΣBᵢⱼ²=12. The 20 allowed differences between distinct fibres
are the residues other than 0 and 11, again equally split by parity, so
the columns of B are orthogonal.

parity22.py enumerates all integral B with the required parities and bounds
and all five matrices A. Exactly one A survives, with three rows of type
(2,2,2) and the three cyclic rotations of (4,2,0). Subsequent construction
permits all label parities on this A.

## Finite compatibility graph

Each fibre appears with four points in one row, two in four rows, and zero
in one. A 4-subset uses six distinct within-fibre differences in {1,…,10};
there are 80 such subsets modulo translation. Assign the remaining four
difference sizes to the four labelled 2-subsets in 24 ways. A record is
one of these 1,920 choices. Normalize each 2-subset to {0,d}, independently
per incidence; shifting offsets between fibres is considered later.

Label the three sparse rows by the fibre on which they have four points.
After relabelling, this row has two points in the next fibre modulo 3.
On fibres x and y=x+1 there are four shared rows. The sparse row yields
eight differences and each of the three dense rows yields four. They can
be translated independently at this pairwise step. A directed edge in the
compatibility graph means they cover exactly Z/22 excluding {0,11}. A
design would require a closed directed walk of length three, allowing
repeated shape records.

cyclic22.cpp uses simultaneous unit multiplication and permutations of the
three dense rows to reduce the first shape to one of 32 representatives.
The 61,440 pair tests expand to 5,640 directed edges. There are no closed
walks of length three. crosscheck.py independently recomputes edge validity
by shifting the patterns directly while excluding the forbidden residues;
it explicitly enumerates closed walks on the full graph.

    python3 -B parity22.py
    python3 -B shapes.py
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic cyclic22.cpp -o cyclic22
    ./cyclic22 candidate- < shape-data.txt
    python3 -B crosscheck.py

These computations exclude an automorphism of order 22 for the direction
design. They leave the cyclic order-11 action and the general existence
question open.
