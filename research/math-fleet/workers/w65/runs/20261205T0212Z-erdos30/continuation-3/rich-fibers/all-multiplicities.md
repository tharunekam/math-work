# All translate multiplicities for the Gold power

Use the notation and proof in `rich-fibers.md`. Fix a power of two $b ≥ 4$, an odd positive integer $n$, $q=b^n$, and the multiplier $u=b^2+1$ on the Bose line modulo $q^2-1$. Write $N_i$ for the number of translates meeting the original line in exactly $i$ points. There are five possible sizes, with a multiplicity allowed to be zero.

| Size | Multiplicity |
|---:|---:|
| $b+1$ | $R=(q-b)^2/[b(b^2-1)]$ |
| $b$ | $S=q/b$ |
| 2 | $T=(q-b)(bq+b-2q)/[2(b-1)]$ |
| 1 | $U=q^2/b+(b-3)q+b$ |
| 0 | $q^2-1-R-S-T-U$ |

The rich-fiber argument gives the first two rows and excludes all omitted sizes. Counting two ordered points, one on each chart, gives the first moment $q^2$. The second factorial moment is $q(q-1)$. In fact, each nonzero difference outside the base-field subgroup occurs once in each chart, and multiplying by the unit $u$ preserves this subgroup. Thus $2T=q(q-1)-b(b-1)S-b(b+1)R$ and $U=q^2-2T-bS-(b+1)R$, which simplify to the displayed formulas. The row for zero follows by counting all $q^2-1$ translates.

For $b=8,q=512$ the predicted tuple in order $0,1,2,8,9$ is $115359,35336,110880,64,504$, agreeing with the independent enumeration in `correlations.json`. At fixed $b$ and odd $n$ tending to infinity, the density of translates with at least three common labels tends to $1/[b(b^2-1)]$. Its positive limiting proportion follows from the $b+1$ row, whereas the size-$b$ row has vanishing density.
