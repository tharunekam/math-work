# Which gaps can the three fixed covers reach by dilation?

For the 127-row, 177-row and 131-row tables used by **nonadjacent.mjs**, multiplying every residue by the same positive integer $d$ preserves all three covering properties if and only if $\gcd(d,72930)=1$. This criterion concerns these tables and this transport construction. Other tables can reach different gaps.

For a finite family $a_i\bmod e_i$ with positive periods, consider the dilated rows $d a_i\bmod e_i$. They cover all integers exactly when the original subfamily with $\gcd(e_i,d)=1$ covers all integers.

To prove sufficiency, let $M$ be the least common multiple of the retained periods, with empty least common multiple one. Multiplication by $d$ permutes the residues modulo $M$, so the dilated retained rows cover. For necessity, suppose $x$ escapes all retained original rows. Let $R$ be the product of the distinct primes dividing $d$, also using empty product one. Since $\gcd(M,R)=1$, the Chinese remainder theorem supplies $y$ with $y\equiv d x\bmod M$ and $y\equiv1\bmod R$. On a retained row, $y\equiv d a_i\bmod e_i$ would imply $x\equiv a_i\bmod e_i$. Every discarded row has a prime $p\mid \gcd(d,e_i)$, while $y\equiv1\bmod p$ and $da_i\equiv0\bmod p$. Thus $y$ escapes every dilated row. Any common translation of the row phases leaves the covering question invariant.

The six direct witnesses are listed below. For each row of this table, the indicated integer escapes every class of the original list whose period is coprime to the prime. If that prime divides a proposed gap $d$, the classes coprime to $d$ form an even smaller subfamily, and the same integer still escapes.

| Prime | Original list | Noncovering integer | Rows with period coprime to the prime |
|---:|---|---:|---:|
| 2 | First layer | 0 | 26 of 127 |
| 3 | First layer | 10 | 78 of 127 |
| 5 | First layer | 1 | 58 of 127 |
| 11 | First layer | 15 | 51 of 127 |
| 13 | Second layer | 34 | 105 of 177 |
| 17 | Second layer | 14 | 114 of 177 |

Conversely every positive $d$ avoiding these six primes is a unit modulo each of the three list periods, which proves full coverage. The first and second lists alone witness necessity for every excluded prime.

Run from this directory.

    node gap-obstructions.mjs | diff -u gap-obstructions-receipt.json -

