# Checking larger finite affine boards

The five-by-five run excludes a counterexample with 11 through 25 sites, on every nonsingular real affine image of the board. The 40 unsigned displacement types yield 464 feasible collision lines and 7,265 intersection forms up to board symmetries. The specialization argument in ../grid/AFFINE-GRID.md gives completeness of this finite list. A specialization may only decrease the number of rare classes for a fixed subset: merging classes cannot increase their rare contribution.

For a form and target cardinality n, compute the multiplicity of each length in the full board. A length with full-board multiplicity at most n must remain rare whenever realized in a subset. Consequently, if a subset has at most one rare length, its pairs are all among full-board frequent colors plus at most one other color. For each possible exceptional color the program enumerates all n-cliques in this allowed-pair graph and recounts their squared-length spectra exactly. It includes the graph with all globally frequent edges if no exceptional color exists. Counts in the receipt include harmless repetitions between exceptional-color choices. With 15 sites there were 856 cliques to recount and with 16 sites there were 12. For 17 through 25 sites the allowed-pair graphs already rule out a counterexample.

Reproduce the five-by-five result by running the following commands in the finite directory of this research packet.

    python3 ../grid/gram_forms.py 5 > /tmp/erdos132-forms5
    c++ -O3 -std=c++17 grid_cliques.cpp -o /tmp/erdos132-grid5
    /tmp/erdos132-grid5 11 < /tmp/erdos132-forms5

For the six-by-six board the same argument gives 60 signed-up-to-negation displacement types, 1,044 feasible lines and 38,252 Gram forms up to symmetry. The completed run excludes counterexamples with 15 through 36 sites. At 15 sites the exact recount covered 1,802,358,432 candidate cliques, including repetitions. Reproduce it with side 6 in the Python command, compile the C++ file with -DGRID_SIDE=6, and pass 15 as the minimum cardinality.

As a positive control, the same program on the 2×2 board with Gram coefficients (1,1,1) finds the four-site example of multiplicities 5 and 1. With coefficients (1,0,1) it correctly excludes a one-rare example on the square.

This exhaustive integer computation has not been incorporated into a Lean theorem.
