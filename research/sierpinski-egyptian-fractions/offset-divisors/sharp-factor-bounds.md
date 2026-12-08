# Sharp factor counts in the modulus-19 rows

Suppose every divisor of a positive integer lies in its permitted residue row modulo 19. Count factors whose residues are outside the group of cube roots of unity, which consists of 1, 7 and 11. Factors may repeat and their product need only divide the integer. The exact upper bounds depend on the row for the denominator $p$.

| $p$ mod 19 | Upper bound | An integer attaining the bound in this row |
|---:|---:|---:|
| 1 | 6 | 195112 |
| 2 | 5 | 6728 |
| 7 | 0 | 7 |
| 8 | 3 | 8 |
| 10 | 5 | 97556 |
| 11 | 0 | 11 |
| 12 | 3 | 24389 |

The examples establish sharpness for the divisor-row hypothesis. The attached JSON lists every positive divisor and the full prime factorization in each example. Their role is independent of the additional conditions on an upstream candidate prime.

For a selected factor list, record the residue classes of products of its sublists. The empty list realizes 1. Adding an integer of residue $q$ retains all existing residues and adds their products with $q$. A transition leaving the permitted row exhibits a violating divisor. The other transitions increase a bounded rank. There are 81 states and 1,296 transitions outside the three cube-root residues. Of these, 1,124 return a violating divisor and 172 increase the rank. SharpRowCore.lean independently validates that every transition has the advertised effect and proves the universal list-length bound by induction. SharpRows.lean transports the exact statement to the registered bounded-divisor problem via the residue construction in OffsetNineteen.lean.

In particular the previously unrestricted row $p=1$ modulo 19 admits at most six factors of $(p+19)/20$ outside the cubic group in a hypothetical failure. The example $2^3 29^3$ attains six for the abstract divisor-row condition.
