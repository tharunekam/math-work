# Finite certificate for A292570.R1.H1

The complete certificate consists of 1,784 integers in `templates.txt`. Its SHA-256 digest is `34fec173f9e1bc319d87a0088f9f3e144da048ff4998305e3cfe5b31ba5bcc36`. The script `replay.py` verifies all 3,265,920 eligible ten-digit inputs, reconstructs a concrete ten-digit summand for each and verifies the decimal digits of each sum.

To regenerate the exact templates from this directory, run `g++ -std=c++20 -O3 -mpopcnt cover.cpp -o cover`, then `./cover .`. Assertions must be enabled. The generator uses one thread and a fixed integer random stream. Run `python replay.py` to regenerate the decoded table, binary adjacency masks and `certificate.json`. The latter records every split size and one sample addition from each split. A full verification reconstructs all additions and retains only these 252 examples.

A code is `1024 * rank + incoming`, where `rank` is the zero-based lexicographic rank of the partner permutation and bit `a` of `incoming` is its required input carry at digit `a`. With `b[a]` the partner, divide `a + b[a] + incoming[a]` by ten to obtain the outgoing carry and written digit. A valid decimal word starts with incoming carry zero at its units digit and joins outgoing to incoming at every successive digit. Both numbers have a nonzero leading digit. When the last carry is zero the sum has a nonzero highest written digit. When the last carry is one it supplies an eleventh digit.

The search splits the ten input digits into five low and five high places. There are 252 splits and 120 orders of each half. For each input without a known template, it solves a small digit-assignment problem and chooses a template that covers many remaining cells. The independent Python replay rebuilds ordered digit-pair adjacency masks over the template indices, intersects them for each actual input permutation, selects an admitted summand and verifies ordinary integer addition. Among these selected sums, 55,121 have ten digits and 3,210,799 have eleven.

These programs produce an ordinary finite certificate. Lean kernel verification uses separate formal definitions and is tracked independently.
