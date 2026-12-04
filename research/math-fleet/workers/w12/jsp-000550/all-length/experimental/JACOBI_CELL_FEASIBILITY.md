# All length-five cell-character reciprocity systems are feasible

This is a limitation of one full-support approach. Assigning quadratic
characters to the 25 large-prime packets and all 300 pairs of packets
imposes coupled conditions, but those conditions remain feasible for
every eligible reduced coefficient ratio, even after fixing all relevant
local data of the two interval starts at 2 and 3.

For length five, strip the full powers of 2 and 3, writing
$N_i=n+i=s_i A_i$ and $M_j=m+j=t_j B_j$ with $s_i,t_j$ positive
$\{2,3\}$-units and $\gcd(A_iB_j,6)=1$. Every prime base at least
5 divides at most one term of each block. A collision gives pairwise
coprime packets $W_{ij}=\gcd(A_i,B_j)$ with row products $A_i$ and
column products $B_j$. Also $a\prod_jt_j=b\prod_i s_i$. Here $i,j$
run from 1 through 5.

Let $\lambda_e(z)\in\mathbb F_2$ denote the sign bit of the Jacobi
symbol $(z/W_e)$ and $\pi(U)=(U-1)/2\bmod2$. On signed
$\{2,3\}$-units, each $\lambda_e$ is specified by three bits, its
values at $-1,2,3$. These bits are equivalent to the unit residue of
$W_e$ modulo 24. Put $C_i=\prod_{r\ne i}(r-i)$, so
$(C_1,\ldots,C_5)=(24,-6,4,-6,24)$.

## Coupled equations at a single cell

Fix $e=(i,j)$, $W=W_e$, $A_i=W A'$, $B_j=W B'$. At $W$ the product
equation divided by $W$ gives
$$
 \left(\frac{A'B'}{W}\right)
 =\left(\frac{ab C_i C_j s_i t_j}{W}\right).
$$
For $l\ne j$, the congruence $M_j\equiv j-l\pmod{W_{il}}$ specifies
$(B_j/W_{il})$. For $r\ne i$, the congruence
$N_i\equiv i-r\pmod{W_{rj}}$ likewise specifies $(A_i/W_{rj})$.
On the other hand, quadratic reciprocity yields
$$
 \left(\frac{B_j}{A'}\right)\left(\frac{A_i}{B'}\right)
 =(-1)^{\pi(A_i)\pi(B_j)+\pi(W)}
    \left(\frac{A'B'}{W}\right).
$$
Combining the signs gives a linear equation in packet characters
at all cells in row $i$ or column $j$:
$$
 \sum_{l\ne j}\lambda_{il}((j-l)t_j)
 +\sum_{r\ne i}\lambda_{rj}((i-r)s_i)
 +\lambda_{ij}(-ab C_i C_j s_i t_j)
 =\pi(A_i)\pi(B_j).
$$
The minus sign in the last character accounts for $\pi(W)$.
In addition the three character coordinates must add along each row
and each column to those of $A_i$ and $B_j$. This is the first linear
system, with 75 unknown bits.

For fixed packet characters from a solution, introduce the 300 sign
bits of $(W_f/W_e)$ for unordered pairs $e,f$ in one fixed orientation.
Reverse orientation adds $\pi(W_e)\pi(W_f)$. For each $e=(i,j)$ and
each $r\ne i$ impose
$$
 \sum_l \lambda_e(W_{rl})=\lambda_e((r-i)s_r),
$$
and for each $l\ne j$ impose
$$
 \sum_r \lambda_e(W_{rl})=\lambda_e((l-j)t_l).
$$
These are the quadratic characters of every off-row or off-column
congruence between a term and an owner packet. Summing them over
$r\ne i$ and $l\ne j$ also gives the complement-symbol relation at $e$,
since the extra smooth scalar is a square by
$a\prod_jt_j=b\prod_i s_i$. This is the second linear system.

## Completeness of the signature enumeration

For each start retain the maximum 2- and 3-adic exponents attained
in its five entries, the sums of these exponents, the parity exponent
vectors of $s_i$, and the residues of $A_i$ modulo 24. Equal local
LCM valuations require the two maxima to agree, respectively.
The ratio of the two smooth products must reduce to one of the seven
allowed $b/a$, and the products of the rough parts must agree modulo
24. These are necessary local filters, not a demand that the actual
integer products be equal.

There are finite representatives even though owner exponents can be
arbitrarily large. If the maximum 2-adic exponent $E\ge5$, its owner
is unique; replace $E$ by 5 or 6 with the same parity. Prescribe the
owner's 2-adic unit modulo 8 unchanged. At every other index its
valuation is at most 2 and its unit modulo 8 is fixed by the index
difference, so the replacement preserves it. At the prime 3 the same
argument applies to $E\ge2$ with representatives 2 and 3, preserving
the owner's unit modulo 3; the other valuations are at most 1.
Apply the replacement to both starts with the same maxima. This keeps
the differences of total valuations, hence the reduced smooth-product
ratio. The factors removed at the *other* prime act on units modulo
8 and modulo 3 with order at most two, so their parities suffice.
This leaves all character coefficients and all right-hand sides
unchanged. The two local choices combine by the Chinese remainder
theorem. Starts modulo $2^{6+3}3^{3+1}=41,472$ suffice after replacing
the maxima, and the code discards representatives with larger maxima.

The enumeration retained 2,024 distinct single-start signatures and
39,240 pairs with matching maxima and total rough character. After the
positive admissible-ratio filters, all 14,864 remaining systems were
feasible in both stages. The checker substitutes each returned bit vector
back into every equation.

| $b/a$ | Feasible pairs | Infeasible pairs |
|---|---:|---:|
| $2$ | 4,176 | 0 |
| $3$ | 2,624 | 0 |
| $4$ | 3,712 | 0 |
| $6$ | 1,152 | 0 |
| $12$ | 1,024 | 0 |
| $3/2$ | 1,152 | 0 |
| $4/3$ | 1,024 | 0 |

A feasible assignment can be realized by 25 *distinct prime values*
for the formal packets. Inductively choose the next prime in its
prescribed unit residue class modulo 24. For each previously chosen
prime prescribe a nonzero residue having the assigned Legendre symbol.
The Chinese remainder theorem gives a unit arithmetic progression,
and Dirichlet's theorem supplies a new prime larger than all preceding
ones. Quadratic reciprocity supplies every reverse-oriented symbol.
This establishes feasibility of the quadratic symbols even with all
cells occupied. The constructed row and column products need not be
the consecutive interval entries, and the exact congruences before
taking Jacobi symbols can still fail.

The related calculation in ../../general/reciprocity_grid.py tests
quaternion Hilbert symbols with cancellation of all tame residues;
the calculation here explicitly assigns the individual cell and
inter-cell characters.

An additional check evaluates both systems on the actual Jacobi symbols
of the coprime packets for 1,504 equal-LCM examples with $0\le n<1500$
and $n\le m\le n+5$. Four controls have distinct, overlapping starts,
with $n=0,4,9,14$ and $m=n+1$. The checker uses a binary Jacobi
algorithm independent of the mod-24 character table. All controls pass.

~~~sh
python jacobi_cells.py > jacobi-cells.json
python verify_jacobi_system.py > jacobi-systems-complete.json
python verify_jacobi_controls.py > jacobi-controls.json
~~~
