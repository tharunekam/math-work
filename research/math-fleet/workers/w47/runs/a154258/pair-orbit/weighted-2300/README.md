# Both input parities through prime bound 2300

A family with one forbidden residue for each odd prime at most 2300 cannot cover all admissible Fibonacci shifts on either input parity. The exact period-orbit reduction removes 89 groups from the 341 odd primes and leaves 57. The independent peel replay checked 71 refined pair occupancies. The finite search used a 75,000-pair reservoir, seed 47 and a 16,384-pair decision sample. It exhausted 662 nodes on even input and 142 on odd input and found no cover in either search. A cover of the infinite shift family would also cover the selected pairs.

Together with the separate count and second-largest-prime bounds, the odd radical of a hypothetical covering step is at least 13,802,829,297,223,461,997,452,170,967,366,388,954,185. This is the product of the first 23 odd primes, 503 and 2309. The argument concerns a whole arithmetic progression of counterexamples. The pointwise conjecture remains open.

The removal certificates and remaining primes are in `refined.json` and `refined-core.txt`. The two final exhaustive-search records are in `even.log` and `odd.log`.
