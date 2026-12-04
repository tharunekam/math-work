# Sun's prime–Fibonacci-square representation problem

The previous w09 run tested odd inputs through 10^10 and studied fixed small-prime sieves. This run asks whether an entire arithmetic progression forces the prime into a finite exceptional set. It resumes the released root, not the already filed finite-range subproblem. The exact statement is OMA.S_oeis_a154258.main at statements/oeis-a154258.lean in lefttosolve2/open-math-agents, commit 11978ba2c65c65b87f0594127d407432ffb7174a. The predecessor is 15e30a5d24c8cc3bbf1ebb1ce66e823759a7552d. The guarded claim is 10bb4f34964c7a277523e0094716824a6dc41495.

* If one admissible Fibonacci shift leaves a residue coprime to the modulus, primes in arithmetic progressions give arbitrarily large represented integers in that class.
* Conversely, if every admissible difference shares a factor with the modulus, only primes dividing the modulus can occur. With finitely many possible primes, exponentially growing Fibonacci values give O((log X)^2) represented inputs up to X. A full residue class has linear growth. One such periodic covering would therefore disprove the conjecture.
* Search complete index periods modulo selected primes. A covering must handle both indices and respect parity, and residual primes equal to the covering primes need the counting argument. For each period, record the exact prime family considered and what a negative search excludes.

The unconditional theorem for all n ≥ 5 is open. Neither implication on its own settles the problem.
