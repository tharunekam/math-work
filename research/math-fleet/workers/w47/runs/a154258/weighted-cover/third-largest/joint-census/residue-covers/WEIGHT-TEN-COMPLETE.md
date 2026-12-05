# All normalized conductors of weight at most ten admit a surviving shift

Write `T_p` for the Fibonacci period modulo an odd prime and let the normalized joint conductor be the least common multiple of `T_p/gcd(T_p,6)` across the proposed collection. Set

\[
 W(M)=v_2(M)+[2\nmid M]+\tfrac12\sum_{q\mid M,\, q\;\mathrm{odd}}(q-1)v_q(M).
\]

For *any* finite collection of odd primes with normalized joint conductor of weight at most ten, for *every* independent choice of one prohibited Fibonacci-shift residue per prime, and for either specified input parity, there are admissible indices avoiding every prohibited residue. They can be chosen in the union of the two rectangles `[2,110] × [2,110]` and `[2,214] × [2,108]`. There is no bound on the number of odd primes in the collection. Every actual modular covering of the full admissible shift family therefore has normalized weight at least eleven.

There are 74 divisibility-maximal candidate conductors, with maximum 39,366. A prime whose period divides a divisor of `6M` divides `gcd(F_(6M), F_(6M+1)−1)`. Giving a cover every odd prime divisor of that integer is an enlargement. All 148 conductor/parity sectors are infeasible. The 128 ordinary wildcard sectors and the final 20 partition sectors are disjoint, and together their covering searches visit 10,718 nodes. The largest single search uses 4,229. For the even-input conductor 2,520, the record includes every one of the fifteen independent assignments modulo 3 and 5, which accounts for 1,071 total tree nodes; the replay checks every class on both moduli.

The usual pointwise consequence uses exactly the weight-nine threshold despite the larger linear index. The upper bound on the second rectangle is
\[
 F_{214}+F_{108}^2=513444970604499657727691955414875813703424943,
\]
which is smaller than the even and odd bounds from the first rectangle. Thus for odd `n > 1898063993589118141445472610124704660883729130`, or even `n > 1898063993589118141445445684376196426602653121`, the surviving shift may be taken strictly smaller than `n`. Choosing the residue of `n` modulo every prescribed prime gives a positive odd residual divisible by none of those primes. The residual is not proved prime.

## Complete independent replay

Run these commands in this directory. The first Python checker reconstructs and tests the earlier 128 sampled exclusions. The second verifies the 204 period-group partitions on the full grids, checks the 148-sector union, and replays the final 20 branch computations. All support and wildcard bounds use exact integer arithmetic. The period-quota and pair-product checks can also be replayed as described in their respective source and receipts.

```sh
c++ -O3 -std=c++17 verify-unit-pairs.cpp -lgmpxx -lgmp -o /tmp/weight10-units
c++ -O3 -std=c++17 wildcard-cover.cpp -o /tmp/weight10-cover
python verify-conductor-window.py weight10-expanded-checkpoint.json /tmp/weight10-units /tmp/weight10-cover
python verify-conductor-partitions.py weight10-residue-partitions.json /tmp/weight10-units --covers weight10-basis-covers.json --cover-checker "$PWD/sparse-column-cover.mjs"
```
