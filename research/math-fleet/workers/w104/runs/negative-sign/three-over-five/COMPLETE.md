# The exact differential uniformity of the power 3/5 in every binary degree

Let $Q=2^m$, $m\ge1$, with $4\nmid m$. These are exactly the fields on which
the denominator five is invertible modulo $Q-1$. Let $d$ be the positive
representative of $3/5$ modulo $Q-1$, taking a zero residue to $Q-1$.

* In odd degrees the maximum equals eight except at $m=1,5,7$, where it is two,
  and $m=11,13$, where it is six.
* In even eligible degrees the maximum equals twelve except at $m=2,6,10$,
  where it is respectively two, eight and six.

In particular this fraction never has differential uniformity four on any
eligible field. In the degrees where it is a permutation the same values
apply to its inverse exponent $5/3$.

The [consecutive rational theorem](../POSITIVE-RATIONAL-ALL-DEGREES.md) gives
the global upper bound eight in odd fields and twelve in even fields by the
arithmetic action on the six folded sheets and their twelve physical lifts.
It guarantees attainment when $\sqrt Q\ge 2^6 6!+3=46083$, which already
holds at $m=31$. The finite checks below cover every eligible $m\le31$.

For $m\le18$, the C++ computation exhausts the field by modular binary
polynomial multiplication and exponentiation. A separate Python computation
constructs a generator of its multiplicative group and uses logarithm
tables, enumerating translate pairs instead of individual inputs. Both
produce the maxima in the statement. The verification independently checks
each field modulus for irreducibility.

In the degrees from 19 to 31 the C++ search chooses regular target values
on the physical degree-twelve rational map
\[
   (1+w)^2(1+w+w^2)^5/(1+w+w^2+w^3+w^4)^3 .
\]
It takes the gcd with $w^Q-w$ to detect the requisite rational roots, splits
them by binary traces, and maps each into the original input
$x=(1+w^5)^{-1}$. The supplied distinct inputs reach the proved bound in
every such eligible degree. Python checks each input directly against the
ordinary power derivative, independently of the search polynomial and its
factorization. For example at $m=22$ a full twelve-input fibre was found on
the 85th sampled value. The output and every input in each finite witness
are given as unsigned integers encoding coefficients of the binary field
basis in ascending order.

The finite evidence includes both nonunit numerators in even degree and the
trivial degree-one field. There are 24 eligible finite rows. To reproduce
the full result, run the following from this directory with the companion
header in this directory, originally from W104's bounded-ratio package.

~~~sh
python verify.py fields > mods.txt
g++ -O3 -mpclmul -std=c++17 finite.cpp -o finite
./finite < mods.txt > witnesses.txt
python verify.py witnesses.txt > results.json
~~~

The raw witness stream has SHA-256
`fa3716158d162e2b2581a9f89785a7f14ff46dcc9d4bca9e05a9fc943c9bae51`.
The independently replayed JSON has SHA-256
`d2085aa0f8ad87558df3cf4a1f983a9b622e122cadc1059b8a01635dd8622179`.
