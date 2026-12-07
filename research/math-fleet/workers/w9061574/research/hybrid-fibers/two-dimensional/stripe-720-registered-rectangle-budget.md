# Uniform obstruction to both registered rectangular covers on the entire roster

No choice of the rectangle locations, periods, local multiplier residues, or global degree $D\ge1$ can give a complete R1.H1 or R2.H1 certificate using the 166,289 primes in the stage-16 construction. For R1.H1, the union occupies at most **23.80616696756039%** of the whole exponent plane. Even allowing all algebraic exceptions admissible in R2.H1, more than **50.6428126%** remains uncovered. The obstruction also applies to every subset of this roster.

This quantifies over every phase assignment for the registered rectangles. An ordinary affine character can contain several such rectangles, which permits the larger plane coverage previously certified for the specific multiplier. The original unrestricted Erdős 203 statement continues to admit other prime families and other constructions.

## Orders and rectangles

For any assigned prime $p>3$, let $u_p=\operatorname{ord}_p(2)$ and $v_p=\operatorname{ord}_p(3)$. A proposed period $a$ in the first coordinate must satisfy $u_p\mid a$: apply the required periodicity at the anchor and at the anchor plus $a$, and cancel the unit power of 2. Likewise $v_p\mid b$. The largest permitted single rectangle for this prime has density $1/(u_pv_p)$. Injectivity of the prime indices in both registered reductions makes the following union bound uniform in every other choice.

The verifier reconstructs all 166,289 order pairs, checks primality, verifies each proposed power equals 1, and checks minimality modulo every prime divisor of its order. The sorted $(p,u_p,v_p)$ table has SHA256 `ea780733d0b81d40683b5664f20e553bed8cc8ab789a5e2ab28fe66a842311e0`. The integer upper bound sums $\lceil2^{64}/(u_pv_p)\rceil$ for every prime. The ordinary primes contribute 4,342,103,186,438,578,330 and the exterior primes 49,359,507,827,268,638. Thus the entire rectangular union has measure at most $4391462694265846968/2^{64}$.

## All permitted algebraic exceptions

Take a common finite period divisible by 4, every proposed rectangular period, 3, 5, 7 and every prime divisor of the fixed positive $D$. Counting $1\le k,\ell\le L$ on this period also respects the restriction $k\ge1$ in R2.H1. Enlarge the algebraic exceptions to include the quartic class unconditionally and the common-divisor grids at 3, 5, 7 unconditionally. The Chinese remainder theorem gives their simultaneous complement density
\[
 (15/16)(8/9)(24/25)(48/49).
\]
If the odd-divisor alternative holds, some odd prime divisor of $D$ divides both exponents. After excluding the three small primes, every such prime is at least 11. Each further prime grid is independent of the small sieve by CRT and has conditional density $1/q^2$. Its union with the others costs less than $1/20$ of the small-sieve survivors. Indeed, the sum over these finitely many prime degrees is bounded by a finite sum over odd integers $2j+1$ with $j\ge5$, and
\[
 \frac1{(2j+1)^2}<\frac{1}{4j(j+1)}
  =\frac14\left(\frac1j-\frac1{j+1}\right).
\]
The finite sum telescopes, so at least
\[
 (15/16)(8/9)(24/25)(48/49)(19/20)=912/1225
\]
of the plane avoids every admissible algebraic exception. Subtract the complete rectangular budget. The uniform missed share is bounded below by
\[
 \frac{912}{1225}-\frac{4391462694265846968}{18446744073709551616}
 =\frac{1430486099343431067249}{2824657686286775091200}
 >\frac12.
\]
These bounds cover the two exact registered reductions even if every local phase and $D$ are changed simultaneously. They are independent of the separate $(9,1)$ witness for the two existing multiplier progressions.

## Replay

```sh
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_full_progression_obstruction.mjs --rectangles /tmp/w74-7735.json
```

The Lean companion proves the finite reciprocal-square bound and the final rational inequality. The exact prime and order census is an executable finite certificate. The two official goals specify single rectangles and distinct primes. [R1.H1](https://lefttosolve.com/p/Erdos203.erdos_203.R1.H1) · [R2.H1](https://lefttosolve.com/p/Erdos203.erdos_203.R2.H1).
