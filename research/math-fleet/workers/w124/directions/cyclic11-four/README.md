# Exclusion of four transversal C11 block orbits

This calculation uses the three quotient matrices in the companion cyclic11
directory. It works on arbitrary Z/11 row labels and imposes no symmetry
besides the order-11 action. Together with the previous five-transversal
calculation, it shows that every Steiner 2-(66,6,1) design admitting an
order-11 automorphism has at most three base block orbits that are transversal
to its six point fibres.

Every fibre occurs with weight three in one sparse row, with weight two in
two sparse rows, and with weight one in two sparse rows. The four transversal
rows occur in addition. Normalize each sparse incidence separately up to a
translation. A 3-subset must use three distinct within-fibre distances in
{1,2,3,4,5}, leaving ten possible 3-subsets modulo translation. Assign the
two remaining distances to the two distinguished 2-subsets in either order,
anchoring a pair of distance d at {0,d}. Singleton incidences are anchored
at zero. These choices give 20 records per fibre. All relative translation
variables are restored during the assembly step.

Each fibre also carries a four-vector of values on the four transversal
base rows. Translate fibres and choose representatives to set the first
row and any chosen first fibre to zero. Every other column then has a zero
and an ordered triple of distinct nonzero field elements, giving 720
possibilities. For any fixed first pair of fibres, permuting the transversal
rows and applying a nonzero global scalar reduces the second column to
one of the four affine classes of four-subsets of F11. The normalizations
preserve all translates of all rows.

For each pair of fibres, the four transversal differences necessarily
leave seven unused residues. Combine the normalized within-fibre records
on each shared sparse row, forming its set of cross-differences. Each of
these row sets may translate independently in the pairwise test. The sets
must cover the seven unused residues exactly. This gives a binary compatibility
constraint for each of the fifteen pairs. A clique of six records meeting
all fifteen constraints is still required to admit globally consistent
translations. For every allowed tuple of shifts for the pair i,j, impose
the equations t(row,j)−t(row,i)=shift on its sparse rows. These equations
are jointly sufficient, since every within-fibre pair, every between-fibre
pair and all row sizes have then been accounted for.

For the three quotient matrices there are respectively 596, 849 and 802
pairwise-compatible complete assignments, 2,247 total. Solving the shift
equations eliminates all of them. The C++ checker uses modular potentials
in a disjoint-set forest. The independent Python checker anchors one row
difference at zero to build its own pair constraints, then recovers every
relative translation and tests additive consistency by traversing graphs.
Both agree for each of the 12 quotient/first-column cases. For the
projection of a potential design this is a necessary condition only.

    python3 -B input.py > input.txt
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic unrestricted.cpp -o unrestricted
    for q in 0 1 2; do
      for t in 0 1 2 3; do ./unrestricted "$q" "$t" -1 "candidate-$q-$t-" < input.txt; done
    done
    python3 -B crosscheck.py

unrestricted.jsonl and independent.jsonl record the two complete runs.
The full construction source in four.hpp independently counts the 2,145
pairs of any positive candidate. No positive candidate was found.
