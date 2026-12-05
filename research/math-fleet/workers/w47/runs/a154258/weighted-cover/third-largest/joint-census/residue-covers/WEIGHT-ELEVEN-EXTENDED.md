# Larger finite grids in the weight-eleven conductor search

The enlarged search tests ordered shifts from 2 ≤ s ≤ 320 and 2 ≤ t ≤ 164. It places the previously certified 214 by 108 rectangle first, then shuffles all new distinct shifts by the documented 32-bit linear congruential generator. The first enlarged pair of tests appends 4,608 new shifts per parity. After removing positions with potentially repeated residues modulo as-yet-unidentified primes, 14,210 even-input and 14,229 odd-input shifts remain.

The 24 additionally certified primes in 21 primitive-period groups reduce the remaining uncertainty. This correction uses recursive Pocklington certificates, whose product and witness gcd conditions are independently checked in `check-pocklington.py`. A further support element strictly below the square of its primitive group's prime lower bound provides one new explicit prime on the even grid. Every other prime in a remaining component is given one arbitrary position. Different residual components receive separate prime count bounds.

The range manifests calculate the product of pair differences contributed by each appended row over all its predecessors. The gcd with the joint unknown cofactor contains precisely the primes that can collide on that range. Taking the lcm of these gcds and the original grid support preserves the union of all collision primes even when their multiplicities across ranges vary. The companion verifier does not need this optimization: it directly checks every selected difference against the whole joint unresolved cofactor in GMP. Its unit calculation also verifies the admissible index pair attached to every selected shift. The independent residue-cover search then works on the fixed matrix of all explicit prime classes.

```sh
c++ -O3 -std=c++17 verify-unit-pairs.cpp -lgmpxx -lgmp -o /tmp/weight11-units
python verify-weight11-extended.py weight11-extended-covers.json /tmp/weight11-units "$PWD/sparse-column-cover.mjs"
```

The first eight enlarged-grid exclusions complement the 174 smaller-grid results. The union covers 182 of 202 conductor/parity sectors. The first larger rectangle reaches several sectors in which an explicit feasible assignment had already shown that the smaller relaxation alone could not prove exclusion; the corresponding earlier positive witnesses remain reproducible in `weight11-window-limits.json`.
