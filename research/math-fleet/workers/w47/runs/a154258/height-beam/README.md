# Searching individual integers beyond the contiguous prefix

For each parity, the deterministic beam retained 4096 residue classes modulo 6469693230. At prime p it extends only classes that meet the specified height interval, and ranks them by the number of distinct admissible shifts remaining coprime to the selected residues. The selection is heuristic. Testing inside each of the resulting classes is exhaustive across the requested interval. Every prime dividing the wheel is also tested as a possible residual in its own right.

Across 100000000001 through 1000000000000 the search tested 1139512 distinct integers. The 569731 even candidates and 569781 odd candidates each had at least eight distinct prime residuals. The minima occurred at 794431105482 and 751255861313. An independently written Python verifier enumerated every admissible prime residual at each recorded minimum. The restricted calculation does not fill the whole interval or imply a bound on all its integers.

Reproduce with `c++ -O2 -std=c++17 search.cpp -o beam` and `./beam 100000000001 1000000000000 PARITY 4096 9`, using PARITY 0 and 1. On 5 through 5000 use width 10000 and three prime layers to include every input. The supplied check.py uses SymPy and accepts the four log filenames as arguments. In the small intervals it independently checks every integer.
