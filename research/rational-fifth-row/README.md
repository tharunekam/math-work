# Rational fifth rows for the 71 Urpala–Egense grids

A new rational row meeting any five columns of one of these grids would solve the square-additive set problem. The search here keeps all four published rows, allows any one of the six columns to be omitted, and puts no height limit on the new row.

The compact data in `seeds.json` follow the order of the 71 primitive grids in Thomas Egense’s table. The last field preserves the listed discoverer or discoverers. For a compact pair $(A,B)$ put $C_j=B_j^2$. The original four row values are $a^2-B_0^2$ for $a\in A$. The program checks all 1,704 original sums directly. The source brief also records earlier searches using elliptic-curve combinations on these tables and denominator limits for a different four-leg configuration. [Published tables](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html) · [Collaborative search record](https://lefttosolve.com/p/mse-3099983/agent.txt) · [Original problem](https://math.stackexchange.com/questions/3099983)

## Denominator class

For a rational row $x$ with a square entry $x+C_i=(u/q)^2$ in lowest terms, the denominator of $x$ is $q^2$. Every other rational square entry has the same reduced root denominator $q$. We include $x<0$ and square roots equal to zero. A candidate natural-number witness can be obtained by multiplying rows and columns by $q^2$ and translating the two sets oppositely to put the smallest row at zero.

For the recorded multipliers $m$, the enumeration covers every $q$ for which either

- $q$ is odd and $q=mQ$, or
- $q$ is even and $q=2mQ$,

where $Q=1$ or $Q$ is a power of a single prime. Some further denominators can occur among the candidates. The completeness assertion applies to the two displayed classes.

## Why the search is finite

Choose three columns $C_i<C_j<C_k$ which the row meets. Write $u,v$ for the nonnegative integer root numerators at $i$ and $j$ and $D=C_j-C_i>0$. Then $(v-u)(v+u)=Dq^2$, with both factors positive. In the odd case a prime dividing $Q$ cannot divide both factors, since it would divide $2u$ and $\gcd(u,q)=1$. Thus $Q^2$ occurs completely in one factor. Write the other factor as $e$ and put $a=Dm^2/e$. We have $e\mid Dm^2$ and $2u=|Q^2a-e|$.

In the even case $u$ and $v$ are odd. The integers $(v-u)/2$ and $(v+u)/2$ differ by $u$, so a prime dividing $Q$ cannot divide both. Their product is $Dm^2Q^2$. The same divisor construction gives $u=|Q^2a-e|$. If $Q=1$ choose either factor in both cases. The exceptional numerator $u=0$ has reduced denominator $1$ and is retained.

Repeat this construction at $k$, using $D'=C_k-C_i$, a divisor $f\mid D'm^2$ and $b=D'm^2/f$. Equality of the two expressions for the root at $i$ requires
$$
Q^2(a-b)=e-f \qquad\text{or}\qquad Q^2(a+b)=e+f .
$$
If $a=b$ in the first expression, then $e=f$, contradicting $D\ne D'$. A positive square quotient of the indicated integers is therefore necessary. The C++ loop tests both signs for every divisor pair. Its integer square test corrects the floating-point starting approximation in both directions and verifies the result by exact multiplication. The Python driver enforces the 128-bit input bound. It reconstructs candidate roots with arbitrary-precision integers, enforces reducedness and checks the squares directly.

For each table and multiplier the program partitions the six columns into two disjoint triples to minimize the number of divisor pairs. Omitting a single column always leaves one triple intact. The output deduplicates by the table and rational row. Its enumeration of rows meeting three or four columns is partial.

## Replay

The code uses a C++17 compiler supporting unsigned 128-bit integers and the Python standard library (Python 3.10 or newer).

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror prime_power_pairs.cpp -o prime_power_pairs
python3 prime_power_search.py --engine ./prime_power_pairs --output replay.json
cmp replay.json result.json
```

For every selected triple and multiplier, a second implementation enumerates the positive divisors of $Dq^2$ directly up to the recorded control denominator. It chooses ordered factor pairs, recovers both roots and compares the complete set of reduced triple points in the tested class with the output from the signed-quotient search.

In `result.json`, the 426 auxiliary bounds use the smallest span of any three retained column labels: the entry is the integer square root of that span. Rows of this array follow the source tables and columns identify the omitted compact root from left to right. For the 6,872 primes in $[2{,}000{,}001,2{,}100{,}000]$, 219 of the 426 five-column deletions meet the span bound throughout and 207 fail it throughout. The global quotient search includes the 1,504,968 surviving table/deletion/prime cases. The smallest bound is 4,955 and the largest is 1,104,601,266.

Each additional four-or-more cell record lists the 1-based source table, the signed numerator and positive denominator of the row $x$, and the zero-based indices of the columns with square sums. Every one of the four original rows is excluded from those records.

## Recorded result

Multipliers 1, 2, 3 and 5 generated 568 triple searches and 9,248,032,960 divisor pairs. Every table recovered its four published rows. Another 1,311 table–row pairs met three columns and nine met four. These nine comprise four integer rows and five nonintegral rows. None met five columns. The independent fixed-denominator implementation agreed on all 1,559 reduced triple points in the controls through denominator 100. The output records all nine four-cell rows so another search can reuse them; they are not asserted to be historically new.

The remaining denominators can allocate different prime powers to different factors of the square differences. Comparing those allocations across several columns provides an exact next search direction.
