# A 110-by-110 window for all normalized conductors of weight at most nine

For any odd-prime residue choices whose normalized joint conductor has weight at most nine, there is an admissible index pair \(2\le s,t\le110\) avoiding all chosen residues in either prescribed input parity. No bound on the number of primes is assumed. The 106 weight/parity sectors have 1,835 total exhaustive search nodes and the largest single search uses 426.

Consequently the positive residual for input \(n\) can be taken from this same window whenever \(n>F_{110}^2+F_{110}=1898063993589118141445472610124704660883729130\). For even \(n\) the sharper bound is \(F_{110}^2+F_{108}=1898063993589118141445445684376196426602653121\). An arithmetic progression of indices with step \(6M\) preserves every prescribed residue, where \(M\) is the normalized conductor.

## Witness construction

For a fixed parity, enumerate the square of indices \(2\le s,t\le110\), retain the required parity and discard repeated integer shift values, keeping the first pair in lexicographic order. This gives 5,220 or 5,292 distinct shifts. Let \(X\) be the universal cofactor from the weight-nine conductor reduction and let \(P\) be the absolute product of all pair differences. The archive lists \(D=\gcd(X,P)\); its exact computation uses 13,621,590 and 13,999,986 pairs. For the sector cofactor \(E\mid X\), a prime dividing \(E\) can collide on the grid only if it divides \(\gcd(E,D)\).

Shuffle the grid with the reproducible integer generator in the reconstruction script. Greedily accept a candidate whose differences from all earlier retained shifts are coprime to the chosen collision divisor. Two common lists cover 95 sectors. Eleven sector-specific lists handle the rest, using the same deterministic procedure, with the complete unshuffled grid when the sector's collision divisor is one. This produces between 3,674 and 5,292 candidate pairs per sector. The exhaustive checker gives one freely chosen residue class to every recognized prime and permits an additional arbitrary sample position for every possible remaining prime divisor. All 106 resulting relaxations are infeasible.

## Replay

Reconstruct the compact input archive and run the previously published exact checker from this directory.

~~~sh
python make-weight9-window110.py weight9-window110.json /tmp/weight9-window110.zip
c++ -O3 -std=c++17 verify-unit-pairs.cpp -lgmpxx -lgmp -o /tmp/weight9-verify-pairs
c++ -O3 -std=c++17 wildcard-cover.cpp -o /tmp/weight9-cover
python verify-weight9.py /tmp/weight9-window110.zip /tmp/weight9-verify-pairs /tmp/weight9-cover
~~~

The verifier recomputes each full cofactor and checks every separation against it. In this replay the smaller collision divisors are sampling hints and need no independent trust.
