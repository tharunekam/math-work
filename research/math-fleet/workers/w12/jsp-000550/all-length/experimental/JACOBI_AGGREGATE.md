# The aggregate complement-packet reciprocity law is an identity

Fix $k\ge2$ and suppose the two intervals have the same LCM and
$aP(m)=bP(n)$. Extract the full $k$-smooth parts
$s_i$ and $t_j$ of $n+i$ and $m+j$, writing $n+i=s_i A_i$ and
$m+j=t_j B_j$. Each prime greater than $k$ occurs in at most one entry
per block, so the odd large-prime parts $A_i,B_j$ form a packet matrix
$W_{ij}=\gcd(A_i,B_j)$ with pairwise coprime cells and
$$
 A_i=\prod_j W_{ij},\qquad B_j=\prod_i W_{ij},\qquad
 T=\prod_i A_i=\prod_j B_j .
$$
This packet convention discards all prime bases at most $k$. It agrees
with the large-base part of the prime-power packets in the earlier
support argument. The following identity permits cells of value 1.

Put $C_i=\prod_{r\ne i}(r-i)$ and $\pi(U)=(U-1)/2\bmod2$ for odd
positive $U$. At $W=W_{ij}$, all other terms in each block are
congruent to the corresponding index differences. After dividing the
original product equation by $W$ this gives
$$
 a\,t_j C_j\,\prod_{r\ne i} W_{rj}
 \equiv b\,s_i C_i\,\prod_{h\ne j} W_{ih}\pmod W .
$$
All factors displayed are coprime to $W$. Taking the Jacobi symbol with
denominator $W$ gives a quadratic condition coupling every cell to its
row and column neighbors. The symbol on the product of the two constants
$a b s_i t_j C_i C_j$ equals the product of the symbols of those neighbors.
Jacobi symbols with denominator 1 are taken to equal 1.

Multiplying the conditions over all cells pairs each directed neighbor
symbol with its reverse. Quadratic reciprocity leaves a sign whose
exponent is the sum of $\pi(W_e)\pi(W_f)$ over unordered pairs in the
same row or the same column. Because $\pi$ is additive on products of
odd integers, this equals
$$
 \sum_{i<r}\pi(A_i)\pi(A_r)+\sum_{j<h}\pi(B_j)\pi(B_h)
 \pmod2 .
$$
Indeed the sum over different rows is $\sum_{i<r}\pi(A_i)\pi(A_r)$;
the sum over different columns is its column analogue. Adding these
two sums agrees modulo 2 with adding the sums over same rows and
same columns.

The constant-symbol side produces exactly the same sign:
$$
 \prod_i \left(\frac{C_i s_i}{A_i}\right)
 =
 \left(\frac{\prod_i s_i}{T}\right)
 (-1)^{\sum_{i<r}\pi(A_i)\pi(A_r)} .
$$
To see this use $C_i\equiv\prod_{r\ne i}s_r A_r\pmod{A_i}$ and apply
quadratic reciprocity to each unordered pair of row products. The
corresponding column identity follows identically. The leftover scalar
symbol then has numerator $ab(\prod_i s_i)(\prod_j t_j)$, a square
because $a\prod_j t_j=b\prod_i s_i$. It equals 1.

This disposes of the most direct global quadratic-product obstruction:
it reduces to row/column reciprocity together with the original product
equation. A nonuniform choice of these complement equations leaves
unknown quadratic symbols between cells: at full support, the graph
joining row/column neighbors is connected, and to cancel each directed
symbol with its reverse the corresponding endpoint weights must agree.
This does not establish that all other reciprocity constraints are
tautological.
