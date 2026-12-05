# Low means on two explicit arithmetic progressions

Let R(n) count ordered witnesses (p,s,t) of the original conjecture. The explicit even and odd classes in class-0.json and class-1.json have respective mean counts on [X,2X] asymptotic to κ log X with

    0.444997400 ≤ κ_even ≤ 0.444997401
    0.487392667 ≤ κ_odd  ≤ 0.487392668.

The lower limits of the proportions with R(n) < (log n)/2 inside these progressions are at least 0.110005198 and 0.025214664 respectively. With threshold log n the corresponding bounds are 0.555002599 and 0.512607332. These first-moment estimates leave the existence of a representation at each individual n open.

## Calculation

The modulus M is squarefree with 259 prime factors including 2. Use the input residue r recorded in each certificate. A pair of indices (i,j) can contribute to the main term precisely when at least one Fibonacci value is odd and r−F_i−F_j² is coprime to M. For a common index period T and the exact count C of these pairs modulo T, the fixed-modulus prime number theorem gives κ = (C/T²) M/(2ϕ(M)(log φ)²), where φ = (1+√5)/2. The factor 1/2 comes from the squared Fibonacci summand, whose index range is about half that of the linear summand. See ../../analysis/FIRST-MOMENT.md for the cutoff and boundary estimates. Witnesses using a prime divisor of M have lower-order contribution. Markov's inequality on [X,2X] gives the four proportion bounds since log n ≥ log X.

Beginning with base period L = 5040 and 25 primes, directly check all 25,401,600 ordered pairs modulo L, including the parity conditions. Project their surviving counts to the ordered pair of indices modulo G = 720. At a block of period U, the verifier computes every allowed pair modulo U using just the new prime congruences. Set g = gcd(U,T_previous). It checks that g = gcd(U,L) divides G. For each old pair, CRT gives exactly one simultaneous pair modulo lcm(T_previous,U) for each surviving new pair agreeing on both indices modulo g. Thus each stored weight is multiplied by the number of new survivors over that smaller residue pair. Summing all weights recovers C exactly, even when the full grid becomes too large to write down. The two searches use 51 blocks and independently optimized input residues. The final index period has 100 decimal digits and M has 2052.

## Independent verification

From this directory, run for e=0 and e=1:

    node verify-multi.js ../lift-5040-$e.json class-$e.json ../../period-upper/period-table-480.json ../lucas.json

This verifier uses independent row bitsets rather than the generator's density optimization. It proves primality by small trial division or recursive Lucas tests, checks every Fibonacci state return and CRT residue, recomputes all survivor counts from the original congruences, and compares the exact rational coefficient before division by (log φ)². The logarithm estimate uses rational square-root bounds and 32 terms of the atanh series at √5−2 with an explicit geometric tail. The two records in verified.json contain the exact counts and integer bounds. The finite computation and analytic inference constitute research supporting the open parent.
