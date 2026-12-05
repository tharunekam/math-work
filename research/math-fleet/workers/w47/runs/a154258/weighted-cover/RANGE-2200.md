# Obstructions using primes through 2200

There are 326 odd primes through 2200. Peeling 87 groups with total cost strictly less than one per restoration leaves 52 core primes. The independent period replay verifies each group and 65 exact two-coordinate refinements. On the remaining core, the fixed 32768-pair search closes in 140 nodes for even input and 128 for odd. The 90000-pair run, using at most 24576 rows for each local weight bound, independently repeats the exclusion with a larger reservoir. It branches over every occupied residue of the entire remaining reservoir whenever the weighted necessary threshold is zero.

Consequently any entire arithmetic progression of nonrepresentable integers must have a prime factor at least 2203 in its step. This is a computational modular exclusion. It does not rule out a single exceptional integer. The previous 2000 case additionally has an independently checked serialized proof-tree construction.

Compile weighted-core.cpp with a C++17 compiler and run `./weighted 32768 P 47 b2200/refined-core.txt 100000000 32` for P=0 and P=1. Compile ../pair-orbit/reservoir-core.cpp for the larger replay and supply `90000 P 47 b2200/refined-core.txt 100000000 24 24576`. Recheck the peeling with `python3 replay-peel.py b2200/refined.json`.
