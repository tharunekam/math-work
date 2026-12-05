# Finite upper bounds in the four square windows

Use the exact zero-phase Bose residue pools and irreducible polynomials from the certificate in this directory. Put $V=q^2-1$ and $W=(q+2)^2$. For a fixed order of four piece types, take the four consecutive windows of $W$ sites starting at zero. These caps apply to any ordinary Sidon subset in the allowed sites, including repeated lifts of a label.

| $q$ | Size of the target interval | Maximum upper bound over the six orders |
|---:|---:|---:|
| 32 | 4,624 | 68 |
| 128 | 67,600 | 260 |
| 512 | 1,056,784 | 1,020 |
| 2,048 | 16,810,000 | 3,914 |

For $\Delta=W-V$, the four regions where a $W$-window assignment can differ from its $V$-window assignment are $[jV,jW-1]$, $1\le j\le4$, because $4\Delta<V$ at these orders. The last region lies beyond the shorter target. In region $j$ the original chart has type number $j$, counting from one. The eligible residues are its labels below $j\Delta$. Remove these candidates and apply the independently certified upper bound for the same ordering of $V$-windows. Also, each additional occurrence of the same typed label gives a distinct physical distance divisible by $V$, of which there are at most $\lfloor(4W-1)/V\rfloor$. This gives the other upper bound $2q+\lfloor(4W-1)/V\rfloor$ used in the table.

At $q=512,2048$ the restricted construction falls strictly below $2q$ in the natural square target. A single ordinary Bose construction at the prime power $2q$ gives at least $2q$ marks in that target, as $(2q)^2<4(q+2)^2$. This comparison concerns the listed zero phases and the specified generator, while the unrestricted Sidon extremum remains open in general.
