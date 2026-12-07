# Mixed ternary conductors for every prime q ≥ 11

For (q=11), fix arbitrary natural numbers (A,J), a finite list of odd prime characteristics (p), and one chosen residue modulo each (p). Suppose every normalized Fibonacci pair period (d_p=T_p/\gcd(T_p,6)) divides (2\cdot 11^A3^J). On the sixteen input-compatible phase grids, the proportion of ordered Fibonacci-plus-square shifts escaping all chosen residues is **at least 0.0866712040% for even inputs** and **at least 4.3066036461% for odd inputs**, where the displayed decimals are rounded down. In combination with the preceding (q\ge13) theorem this gives a uniform strict lower bound of **0.0866% for every prime q ≥ 11**, for both parities and arbitrary exponents.

The two exact rational lower bounds have common denominator 4384774218245998506830196999592441181071184493033204970684416. Their numerators are 3800336608698061664241502125234445139519747438717070999552 and 188834846356452627312954171962116478838228275774463871549440, in even and odd order.

## Joint low periods

The regular-core sample has four translates of four compatible mod-six phase pairs. Its ten small fields have index period dividing 54. Joining the four (11)-primary fields of pair periods 22, 44, 66 and 132 gives width 594 and 5,645,376 positions. The certified survivor counts are at least 3,530,127 and 3,752,681 for the two parities. `ELEVEN-CORE.md` proves the four exact prime supports and explains the conditional branch search. The remaining finite regular fields are charged against this new starting core exactly as before, since their deletions on any subset have at most their original total size. If their previous count was O on the width-39366 grid, the lifted count is at most 121·O on its index-11 extension. The existing higher regular-period tail is unchanged. The four already-accounted-for groups are removed from the subsequent union bound.

## Remaining 11-primary layers

For (h=a\,11^m3^k), (a=1,2), the remaining periods are (2h). We use the two-divisor primitive product proved in `EXTEND-13.md`, the previously verified full order-sieve data `deep-candidates/11.tsv`, the terminal geometric-series bounds after (k=64) and (11^m\ge2^{42}), and the higher linear cutoff rows for (k=12,13). For the explicitly factored primitive groups the checker verifies the factor divisibilities and recognizes only certified primes or single-factor intervals guaranteed by the proven cutoff. It recomputes 104 recursive Pocklington nodes and 15 elliptic prime certificate roots. Unresolved primitive cofactors retain their unconditional size-based factor budgets.

The prime 26,731 has exact pair period 5,346 and normalized period 891. Over all sixteen phase grids, its largest single residue population is 790 on the even side and 640 on the odd side, with common denominator (16\cdot 891^2=12,702,096). The checker builds these two finite histograms directly. It replaces only this one field's generic upper bound. The independent composite-ring work on other possible characteristics of period 5,346 is unnecessary for the stated conclusion.

`node check-11.mjs` verifies the four small-period supports, both joint lower bounds, every new prime certificate, the phase histograms, the regular contribution, all mixed period layers and both final exact fractions. `eleven-results.json` stores the charged totals by 11-adic exponent.
