# Two complete degree-46 slices and their inverse orbits

Let q=2^23. A normalized pair (s,r) fixes d modulo q−1 and q+1 up to the full Frobenius action. The independent base23 census fed the complete two-slice sieve and raw six-value replay in workflow 47512733169. Its first two artifacts each cover 2,796,202 normalized torus choices and leave 24. The new witness tables settle every one of these residuals. Positive identifications use the classical Gold and Kasami families.

| Base s | First-pass six-input exclusions | Additional six-input exclusions | Surviving torus r | Family |
| --- | ---: | ---: | --- | --- |
| 3 | 2,796,178 | 22 | 1, 7 | Gold 22, Kasami 22 respectively |
| 5 | 2,796,178 | 23 | 5 | Gold 2 |

Together these account for 5,592,404 distinct normalized classes and leave exactly three positives. Their inverse base representatives 2,796,203 and 1,677,723 are different from each other and from both direct bases. Inversion preserves differential uniformity, so the four base representatives together account for 11,184,808 distinct normalized classes with exactly six positives. The other 22 direct slices in the 24-slice census do not enter this count.

For r a Frobenius power, normalize the original map to x·N(x)^i. If T is the imaginary component of the desired derivative and B is the relative trace of an input, the norm ratios z satisfy z^i+(z+1)^i=T/(B(B+1)^i). A sparse lookup on B produces three pairs with the same output. The quadratic-tower arithmetic replays the original d at each candidate. The cubic exceptions have a second construction. For the normalized map x^(2^j)N(x) the imaginary derivative is B^(2^j)(B+1). Writing u=1/(v^(2^j)+v+1) gives B=uv and C=B+u with the same imaginary derivative. The real derivative in each trace slice is an affine binary-linear function of the real input. Solving the two binary linear systems gives explicit common fibres. One remaining orbit in the first slice uses the six-point q+11 certificate archived at 7cb566551ae8778da4387044e882507ca25ebbf2.

Each certificate row records the original exponent, output and three distinct representatives. Their partners are obtained by adding one. The low 23 packed bits encode a, the high 23 bits encode b, and the element is a+bω with ω²+ω+1=0. The base uses the irreducible polynomial X²³+X⁵+1. The final verifier uses independent shift-and-add arithmetic, checks all six values, compares the complete residue inventory to the known orbit set, and requires every nonstandard survivor to occur exactly once. The two final files check 270 individual input values.

    python3 verify_finished.py survivors-0.csv witnesses-0.csv
    python3 verify_finished.py survivors-1.csv witnesses-1.csv

The official raw screening artifacts are 15931324123 (slice 0, ZIP SHA-256 2bd589f93828067999c207d387b7049d66c5c9d5c712f112eb43c75858f5f824) and 15932311197 (slice 1, ZIP SHA-256 c0760f98f3b79ceda266620939aad68b0befaa17583a2404d8153a38538ac9e4). The scope is the degree-46 census. The registered all-even theorem remains open.
