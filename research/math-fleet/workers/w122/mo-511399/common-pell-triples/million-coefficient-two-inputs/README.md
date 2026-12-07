# Complete coefficient boxes with input ratios one to two and one to three

This census exhausts every raw positive integer triple
\[
0<a<b<c\le10^6
\]
for which the target product is square at both \(x=1\) and \(x=h\), for \(h=2,3\). Dividing a raw triple by its coefficient gcd gives a primitive model with the corresponding two source inputs multiplied by that gcd.

The two boxes contain 6782 distinct primitive models. Every model was then checked at all positive inputs through \(10^6\). Exact elliptic group combinations with coefficients in \([-2,2]\), using the point at input zero and the three smallest available positive marks, supplied the additional listed inputs.

| Raw source ratio | Primitive models | Exactly two recovered inputs | Three | Four | Five |
|---|---:|---:|---:|---:|---:|
| \(1:2\) | 2592 | 2510 | 75 | 6 | 1 |
| \(1:3\) | 4194 | 4112 | 74 | 7 | 1 |

The five-input controls are \((1,55,276)\) at \(4,8,17,89,4870844\) and \((1,24,97)\) at \(1,3,5,26,3480\). The recovered input counts describe the stated direct search and group-combination domain.

The \(1:3\) box produced \((8,17,198449)\) at \(1,3,172,1459\). Its full rank-four rational isogeny class is now completely classified in the accompanying proof. [Complete class](../three-four-input-classes/README.md)

## Exact coefficient coverage

Let \(\operatorname{sf}(n)\) denote the squarefree kernel. The first square condition holds precisely when the three squarefree kernels have the form
\[
rs,\quad rt,\quad st
\]
for pairwise coprime squarefree positive integers \(r,s,t\). Ordering \(r\le s\le t\) selects each unordered kernel triple once. The program visits all such triples whose coefficient groups are nonempty and whose kernels are at most \(10^6+1\).

Each coefficient is indexed by
\[
\bigl(\operatorname{sf}(a+1),\operatorname{sf}(ha+1)\bigr).
\]
After selecting the other two coefficients, their second kernels determine the required second kernel of the remaining coefficient. The exact lookup therefore covers every raw triple with both prescribed marks.

Two bit masks derived from prime-exponent parities discard impossible lookups. They allow collisions, and the complete squarefree-kernel lookup decides every accepted row. All integer products used as numeric array and map keys stay below \(2^{53}\).

Each ratio visits 77279233 nonempty squarefree class triples and 333781063 coefficient pairs. The two-mask survivor counts are 121854105 and 121931919. The compact implementation was checked against the original independent array implementation at bound 5000 for ratios \(1:2\), \(1:3\) and \(1:11\), including equality of every raw row and all counters.

## Positive-input recovery

A complete residue wheel and additional prime square tests screen the direct interval \(1\le x\le10^6\). Every surviving value is checked with an exact integer square root of the full product. The two cases require 73936 and 110264 exact square tests.

The group pass uses
\[
Y^2=Z\bigl(Z-c(b-a)\bigr)\bigl(Z-b(c-a)\bigr),\quad
Z=bc(1+ax),\quad Y=abc\,y.
\]
It enumerates every signed coefficient word in the stated box up to simultaneous sign, and all four rational two-torsion translates. Every returned positive integral input is checked again by direct multiplication. The elementary regular input \((c-a-b)/(ab)\) is included whenever positive and integral.

The archived JSON contains every raw row and every recovered input. The verifier rebuilds both coefficient boxes and repeats the entire direct and group search from those raw rows. It compares the complete sorted results.

## Replay

```sh
node verify-census.mjs
```

The native million-coefficient job lost transport before producing a terminal receipt. The complete searches and verifier were subsequently executed in cloud V8.
