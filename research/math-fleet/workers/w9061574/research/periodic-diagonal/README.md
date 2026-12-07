# Periodic exponent pairs for Erdős 203

For the fifteen-prime construction, let `m = 1051009078428736115045390774100643` and `A = 2446025221773956749641352067531010`. The fourth-diagonal construction uses `m = 6624304891442473520361023103181260045804081973340170543` and `A = 21446403769481187309058488331222107520450901987919438510`. Each entry concerns the same multiplier throughout its stated exponent set. A finite additional list of positive coefficients can be prescribed first and can change the multiplier.

| Exponent pairs | Exact density | Percentage |
| --- | ---: | ---: |
| Quarter class and selected lower rows | 12482803/32011200 | 38.995111% |
| Quarter class and selected lower and middle rows | 397003818199/880030569600 | 45.112503% |
| Same, including the seventh-power grid | 59022167557/128337791400 | 45.989702% |
| All fifteen ordinary-prime fibers | 433852069331/754311916800 | 57.516269% |
| All fifteen fibers and the seventh-power grid | 896484590567/1540053496800 | 58.211263% |
| All twenty-four fourth-diagonal fibers | 22218933884041781/34680904709724000 | 64.066765% |
| All twenty-four and the seventh-power grid | 52322012890415729/80922110989356000 | 64.657252% |
| Previous row plus a phase modulo 23 | 60414223989351329/89014322088291600 | 67.870229% |
| Previous row plus a phase modulo 47 | 64460329538819129/93060427637759400 | 69.267175% |

For the final two rows choose the multiplier to be `−1` modulo each new prime. The old congruences and the extra congruences have a simultaneous seventh-power solution by CRT, since `(−1)^7 = −1`. Each rational is the exact density of the named sufficient tests in squares `[0,N)²`. It is a lower bound on the proportion of composite values for their particular multiplier. The complement of any listed test can still contain composite values.

## Selected rows

For each l residue modulo 16, the lower diagonal divisor d also works whenever `k−l ≡ 1 (mod ord_d(2))`. The individual periods are 3, 36, 648, 8 and 49400. For the middle rows, reduce l modulo 36 and use `k−l ≡ 0 (mod ord_p(2))`. The periods for primes 43, 31, 13, 97, 19, 2467, 46441, 73 and 541 are 14, 5, 12, 48, 18, 2466, 645, 9 and 540. The quarter class is `k−l ≡ −1 (mod 4)`. For a fixed l row, each compatible subset of classes in k−l has proportion `1/lcm(periods)`. Compatibility means that each pair of residues agrees modulo the gcd of its periods. Inclusion–exclusion followed by averaging over 144 l rows counts every overlap. To add the algebraic seventh grid, average over 1008 rows and add the class `k−l ≡ 0 (mod 7)` whenever 7 divides l.

## Complete fibers

For each prime p the script checks primality by trial division and constructs a primitive root g by enumerating its entire orbit. It enumerates discrete logarithms of 2, 3, and `−1/m` and divides the three exponents and `p−1` by `gcd(log(2), log(3), p−1)`. Thus one prime divides `2^k 3^l m+1` precisely on a linear congruence `a k+b l ≡ c (mod n)`. The reduced base is g raised to that gcd. The executable prints every row and its horizontal period, along with all raw rational numerators and denominators.

An affine lattice has points `(x+A s+B t,y+C t)`, indexed by integer parameters s and t. Substitution of one congruence gives `u s+v t ≡ h (mod n)`. Let `d=gcd(u,n)` and `e=gcd(v,d)`. Exactly when `e|h`, t must lie in one residue class modulo `d/e`. For each such t, s has one residue class modulo `n/d`. The checker computes those residues by modular inversion and updates its triangular basis. The determinant gives the reciprocal density of that intersection. On a common coordinate period K, an index-I intersection contains exactly `K²/I` points, all counted in integer arithmetic. Periodicity then gives the same density in the limit over expanding squares.

The fifteen ordinary fibers have 216 nonempty intersections of nonempty subsets. The twenty-four ordinary fibers have 1855. The checker also represents the seventh-power grid as one event defined by two congruences. It independently exhausts a common residue square for every union and intersection of a six-event subfamily. The final two primes have image orders 11 and 23, each coprime to the preexisting common period and to one another. Their complement factors 10/11 and 22/23 thus give a second calculation of the final two rows.

## Reproduction

Run these from this directory using Node.js 18 or later. Each command first performs the independent six-event grid checks.

```sh
node density.mjs
node density.mjs --fourth
node density.mjs --p23
node density.mjs --p47
```

`PeriodicDiagonal.lean` proves the selected row divisibility and the finite-extension witness. `AffineFiber.lean` contains the generic congruence-to-divisibility theorem, and `CompleteFibers.lean` gives the fifteen- and twenty-four-prime tables. Their shared import `DiagonalCover` is the worker's parent module. The algebraic seventh-grid theorem lives in the neighbouring `seventh-powers/SeventhPower.lean`. The exact intersection counts are computed by the executable JavaScript verifier.
