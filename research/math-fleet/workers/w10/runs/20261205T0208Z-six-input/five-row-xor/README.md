# Four prescribed marks with all three coefficients free

The input is the twelve published five-mark models in the sibling published/table.json. For each model, hold its four smallest inputs fixed. All three candidate coefficients vary independently in one frozen set. The set contains every positive integer through 1,000,000 plus fourteen larger integers. Those fourteen come from the original slopes and their immediate neighbors, and from original positive marks at most a billion. The complete list is in input.json.

For each prescribed five-set, add the positive differences and greatest common divisors of successive sorted marks, removing repeats and the five inputs already present. This selects 58 candidate sixth inputs across the twelve models. Each surviving coefficient triple is also tested on the entire union of its five original inputs and all its proposed additions. Any six distinct squares anywhere in that union are recorded with their ordinary integer roots. The classification of triples attaining the first four marks uses no assumption on a prospective fifth or sixth input.

## Result

For each of the twelve fixed sets of four smallest marks, the published triple is the **unique** three-element subset of the frozen slope pool giving four square products. Each family permits 166,673,166,751,000,364 unordered coefficient triples, including its positive control. The algorithm examined 1,545,618,998 supported partner pairs across the twelve rows. The signature lookup returned exactly twelve triples and all twelve passed ordinary integer square tests. Each had its original five marks and none of the 58 proposed sixth inputs. Thus within this coefficient pool even changing two or all three original slopes cannot retain the four smallest marks. The complete search does not restrict other four-mark sets, slopes outside the pool or unrestricted elliptic fibers.

The twelve cubic-loop controls checked 1,714,560 triples independently. A separate repeated-coordinate control recovered 6,535 direct-square triples, including cases with equal signatures and multiple qualifying partners. Full per-row records include the five original integer ordinates.

## Exact search

Fix four marks and write the sorted prospective slopes as $a<b<c$. If a prime $p$ occurs to odd exponent in $1+ax$, then at least one of $1+bx,1+cx$ must also be divisible by $p$. As $p$ cannot divide $x$, that partner is congruent to $a$ modulo $p$. For each possible smallest slope in the dense interval the search takes the largest odd-exponent prime it finds on the two smallest marks. If it finds none, it uses every partner. The sparse supplementary slopes can also be the smallest and in that case the search uses all larger partners. In the dense interval all primes through the square root of the largest marked value are sieved along the progression $ax+1=0$ modulo each prime, with complete removal of their powers. The remaining factor, if greater than one, is prime and has exponent one.

For each of the four fixed marks and each of 16 odd primes, remove all powers of that prime from the marked value. Record one bit according as the remaining unit is a quadratic nonresidue. Each bit is a homomorphism from positive rational squareclasses to the additive group of two elements. The concatenated 64-bit signatures of any viable three slopes must therefore sum to zero. After choosing one eligible partner, the exact XOR of its signature and the smallest slope's signature indexes a table of all eligible third slopes. The hash table stores the complete signature and keeps every collision in the corresponding bucket. If both larger slopes satisfy the pivot congruence, increasing order visits the pair only once. Direct integer square roots evaluate the actual products for every fingerprint collision.

With these frozen bounds every marked value used by the C++ filter fits in an unsigned 64-bit integer. The much larger fifth marks and adjacent differences are tested using arbitrary-precision integers in Python. Each ordinary six-mark candidate is saved in its own JSON file after recomputing all roots. A finished row gets its own atomic result and source hashes. The small reference test enumerates all $\binom{96}3$ coefficient triples by direct integer arithmetic independently on each row. The original 60 ordinates provide positive controls including large slopes outside the dense interval.

The earlier signature experiment treated coefficients 2 through 24,000 and pairs of inputs at most 12. The earlier replacement theorem fixed two original coefficients. The Campbell construction imposed a special relation among the six signed points. Here every coefficient in the frozen set is available in every position. Some small triples overlap earlier bounded work, but the new four-mark classification and the domain above slope 24,000 do not follow from those searches.

## Reproduction

From this directory with a C++20 compiler and Python 3.10 or newer:

```bash
python3 -B freeze.py
c++ -O3 -std=c++20 -o /tmp/mo511399-five-row-join join.cpp
python3 -B search.py --binary /tmp/mo511399-five-row-join --out results
python3 -B audit.py /tmp/mo511399-five-row-join
```

The input and source hashes identify the mathematical computation. Elapsed seconds in a newly generated row can vary by machine.
