# Local square sieves of radii 2 through 20

The odd sieving modulus is the least positive odd integer Q for which there is a unit root class modulo Q such that at each nonzero even displacement d in [−B,B], some prime divisor q of Q divides m²+d throughout that class. At odd prime roots the odd offsets are already even. The square at the center is composite. The search concerns covers by fixed divisors of the modulus.

| Radius | Least odd modulus | Least number of distinct odd primes |
| --- | ---: | ---: |
| 2 | 21 | 2 |
| 4 | 105 | 3 |
| 6 | 1155 | 4 |
| 8 | 1785 | 4 |
| 10 | 19635 | 5 |
| 12 | 255255 | 6 |
| 14 | 255255 | 6 |
| 16 | 4849845 | 7 |
| 18 | 111546435 | 8 |
| 20 | 111546435 | 8 |

For radius 20 the modulus 111546435 is the product of the first eight odd primes, through 23. Set m≡1 modulo 3,5,7,11,13,17,19, and m≡5 modulo 23. Each even shift in the full window has a fixed odd divisor. The sharp lower bound has a short argument. Among the positive displacements 2,6,8,10,12,14,18,20, no two of the integers m²−d at a prime m>20 can share a prime divisor. Every such divisor divides an even difference of at most 18. The odd possibilities are 3,5,7. Checking nonzero squares modulo each of them rules out simultaneous divisibility; 2 divides none. Thus a fixed sieve needs eight distinct odd primes, and their product is at least 111546435. More generally the same argument works for any root coprime to 210 once the differences are genuine integer differences. In proving minimality for any reduced class one may choose an arbitrarily large prime root by Dirichlet, or choose an odd representative coprime to 210 by CRT.

The exact optimizer also handles the radii whose least modulus exceeds the product of the smallest primes of the required count. Repeated prime factors of Q can be discarded. For each odd prime q one selects one nonzero square class u²; its mask consists of exactly those displacements d such that q divides u²+d. CRT makes the selections independent. An inclusion-minimal cover uses at most as many primes as there are displacements, since each chosen prime needs its own exclusively covered displacement. For q>2B there is at most one covered displacement. The finite normalization threshold in the evidence contains n distinct eligible prime choices for each displacement, where n is the number of displacements. Every larger singleton prime in a minimal cover can therefore be replaced with a smaller unused prime. The dynamic program minimizes the product over all unions, with different local residues treated as mutually exclusive. The witness file also names a residue and its actual displacements for every selected prime.

For the actual A154258 input m²+2, another eight pairwise coprime odd residuals are given by displacements 78,96,112,168,180,222,240,384. The corresponding Fibonacci indices are (10,5),(11,4),(11,5),(2,7),(7,7),(10,7),(13,4),(14,4), respectively. These eight residuals are positive for every prime m>20, and the statement quantifies over infinitely many such roots. If all eight residuals are composite, their least prime factors must be eight different primes. The eight-element family was found by exhaustive compatibility-graph search through all 35 eligible even positive displacements up to 512. This does not settle the unrestricted conjecture.

The finite modulus results were computed with exact integer products below 2^53. A Python integer replay is included. Stock Lean verification of the companion coprimality statements is pending.
