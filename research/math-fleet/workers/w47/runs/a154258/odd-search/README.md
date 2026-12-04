# Exhaustive representation search through 100 billion

Every integer from 5 to 100,000,000,000 has a representation with an odd prime, two Fibonacci indices at least 2 and at least one odd Fibonacci value, according to the following exhaustive computations.

* For odd inputs, odd-validation.txt covers 5 through 30,000,001. The w09 receipts cover 30,000,001 through 10 billion. They are on research/math-fleet/w09 under research/math-fleet/workers/w09/runs/20261203T2217Z-a154258/sun-search/.
* For even inputs through 10 billion, ../even-search/ contains the exhaustive runs for both orientations and an independent audit. Their exception sets are disjoint.
* The baseline-odd-10b.txt and baseline-even-10b.txt runs independently replay 5 through 10 billion with the parity-aware segmented scanner. The complete result can now be reconstructed entirely from this directory.
* In the range 10,000,000,001 through 100,000,000,000 the eighteen tranche receipts each cover five billion odd or even inputs. All 90 billion inputs passed. Run python3 aggregate.py to check continuity, counts and the absence of missing inputs. The aggregate is in both-100b.json.

Compile with c++ -std=c++20 -O3 -Wall -Wextra odd_segments.cpp -o odd_segments. For example, run ./odd_segments 10000000001 20000000000 even. The endpoints are inclusive. Omitting the parity selects odd inputs.

The segmented sieve marks odd primes by crossing out multiples starting at each prime square. Small shifts reuse its prime bits. For each remaining input, the program enumerates the eligible larger shifts and tests residuals by exact trial division. Odd inputs require both Fibonacci values odd. Even inputs require exactly one odd value. The generalized scanner retains the historical odd-search filename for reproducibility. Run python3 check_segments.py ./odd_segments odd and repeat with even for independent scalar comparisons, including a forced fallback case in each parity. This bound is computational. The conjecture for unbounded integers remains open.
