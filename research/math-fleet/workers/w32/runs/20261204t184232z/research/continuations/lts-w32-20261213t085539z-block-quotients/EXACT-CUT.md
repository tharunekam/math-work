# Exhaustive complement-reduced cut search
For the two input configurations with n<=25, enumerate all binary orientations fixing vertex zero at sign zero. Complementation swaps the colors and preserves the entire palette. Gray order visits all remaining orientations exactly once; flipping one vertex updates the counts of the labels of incident pairs, retaining the diagonal. Duplicate shifted labels are counted twice and removed twice. This is equivalent to full union counting by the cut lemma.

Run from this directory:
    cp independent-replay.py independent_replay.py
    g++ -O3 -std=c++17 exact-cut.cpp -o exact-cut
    python exact-cut.py > exact-cut.json

Executed locally. The full quotient case n=25 has exact minimum 56, unique modulo global color swap (16,777,216 orientations); greedy had 79. The redundant n=24 case has exact minimum 86, unique modulo swap (8,388,608 orientations); greedy already achieved it. Direct Python all-edge enumeration of the winning signs agrees. These minima are ONLY for the fixed paired coordinate sets, not global planar minima. The exhaustive C++ search is not independently repeated by another implementation; the winning palettes are directly checked. No improvement over compact checkerboard disks. The choice of these two cases is a runtime-budget decision, not selection by favorable output.
