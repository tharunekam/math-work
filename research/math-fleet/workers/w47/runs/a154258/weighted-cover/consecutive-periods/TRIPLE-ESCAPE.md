# Three distinct residuals escaping each Fibonacci state modulus through 10,000

Write \(G_D=\gcd(F_D,F_{D+1}-1)\). For either input parity and every integer \(1\le D\le10,000\), choose one residue class independently for every odd prime divisor of \(G_D\). There are at least three distinct integers of the form \(b=F_s+F_t^2\), \(s,t\ge2\), with at least one Fibonacci term odd, \(b\) opposite to the input parity, and \(b\le9\cdot10^{18}\), that avoid all the chosen classes.

As a consequence, for every integer \(n>8,988,619,653,838,762,418\) and each such \(D\), three distinct admissible odd residuals \(n-b>1\) are individually coprime to \(G_D\). The three witnesses may depend on both \(D\) and \(n\). For odd input \(n\), the sharper sufficient threshold is \(n>8,927,313,863,117,150,827\). These thresholds use the actual largest available shifts in the two parity samples.

Indeed, take the chosen residue to be \(n\bmod p\) at every odd \(p\mid G_D\). The residual is positive, exceeds one, and is odd, so every prime divisor is excluded by construction. The state-pair return criterion \(p\mid G_D\Longleftrightarrow T_p\mid D\) implies that every prime divisor of each selected residual has true Fibonacci period failing to divide \(D\). After arbitrarily discarding **any two** of the admissible shifts from the finite parity sample, select any one prime divisor from every remaining residual (its minimum prime factor is one choice). The least common multiple of the true periods of the selected primes exceeds 10,000. Otherwise that least common multiple itself is an admissible \(D\); one of the three shifts that escape it survives the two deletions. Its chosen prime has period not dividing the asserted least common multiple, a contradiction.

## Exhaustive verification

The top-level receipt is `triple-complete.json`. Odd \(D\) have no odd state-period prime: a Fibonacci matrix return has determinant \(1=(-1)^D\bmod p\). Both parity samples have more than three shifts. Among the 5,000 even periods, the 403 in the normalized weight-eleven domain were exhaustively checked with two arbitrary extra points, as documented at W47 commit `958d5d7bc85f8da463edce110c76bcfd6c177c9b` in `third-largest/joint-census/residue-covers/TRUE-PERIOD-HEIGHT-9E18.md`.

For the other 4,597 periods, first reserve two arbitrary marks in the integer capacity bound described in the companion README. This disposes of 9,022 parity sectors directly and 145 additional sectors after trial division through one million. Twenty-seven of 9,194 parity sectors require a full residue assignment search. Independently rerun both parities of all sixteen corresponding periods, retaining the height clip and both extra singleton slots. The 32 exhaustive searches all reject in 56,524 total nodes. The 1,813- and 1,853-element samples have respectively 1,642,578 and 1,715,878 unordered pairs. The larger of their maximum shifts is exactly \(8,988,619,653,838,762,417\).

The result concerns three distinct shifts. It proves neither primality of any residual nor the requested root Fibonacci-prime representation. The separate large-index replay in `direct-15-periods.json` used a larger height and was not needed for this bounded-height theorem.

From `weighted-cover`, the complete new calculation is

~~~sh
python3 consecutive-periods/conductor_census.py pointwise36/three-hit-periods.json --clipped --wildcards 2
~~~

The 4,597-period receiver needs the existing complete three-hit catalogue. It does not use the analytic private-grid period sieve or any conjectural factorization. The pure integer pair/cofactor/branch calculation for a selected period can be reproduced independently of the catalogue using `--wide-only` and keeping the two flags above.
