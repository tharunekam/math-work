# Checking larger finite affine boards

The five-by-five run excludes a counterexample with 11 through 25 sites, on every nonsingular real affine image of the board. The 40 unsigned displacement types yield 464 feasible collision lines and 7,265 intersection forms up to board symmetries. The specialization argument in AFFINE-GRID.md gives completeness of this finite list. A specialization may only decrease the number of rare classes for a fixed subset: merging classes cannot increase their rare contribution.

For a form and target cardinality n, compute the multiplicity of each length in the full board. A length with full-board multiplicity at most n must remain rare whenever realized in a subset. Consequently, if a subset has at most one rare length, its pairs are all among full-board frequent colors plus at most one other color. For each possible exceptional color the program enumerates all n-cliques in this allowed-pair graph and recounts their squared-length spectra exactly. It includes the graph with all globally frequent edges if no exceptional color exists. Counts in the receipt include harmless repetitions between exceptional-color choices. With 15 sites there were 856 cliques to recount and with 16 sites there were 12. For 17 through 25 sites the allowed-pair graphs already rule out a counterexample.

Reproduce the five-by-five result by running the following commands in the directory containing the scripts.

    python3 gram_forms.py 5 > /tmp/erdos132-forms5
    c++ -O3 -std=c++17 grid_cliques.cpp -o /tmp/erdos132-grid5
    /tmp/erdos132-grid5 11 < /tmp/erdos132-forms5

This exhaustive integer computation has not been incorporated into a Lean theorem.
