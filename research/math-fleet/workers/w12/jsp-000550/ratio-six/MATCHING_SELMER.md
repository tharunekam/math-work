# New Selmer classes for the two coefficient-six twist pairs

The coefficient-six marked cubic over the degree-15 pair field contains a second degree-15 field, the matching field. A 29-dimensional space of explicit matching-field classes has the following exact intersections with the elliptic 2-Selmer groups.

| Elliptic curves over the pair field | Previous independent classes | Dimension in the measured matching space | Independent new classes |
| --- | ---: | ---: | ---: |
| $E_0,E_3$ | 3 | 7 | 4 |
| $E_{40},E_{43}$ | 4 | 6 | 2 |

The two measured intersections meet in dimension four. One common new class is the mask $17314086976$, the product of columns 7, 28 and 35 of the 36-element list in data.gp, using one-based column indices. The mask is independent of the previously known three classes on $E_3$ and the previously known four on $E_{43}$. The values 7 and 6 are unconditional lower bounds on the full elliptic 2-Selmer dimensions. The elliptic Mordell–Weil ranks remain open.

## Global representatives and their images

Let $K$ be the coefficient-six pair field and $L/K$ its irreducible marked cubic. On the reduced sextic the sum of the two products from a partition of the four complementary roots generates $L/K$. Adding the product of the distinguished two roots gives the sum of all three matching pair-products. Its minimal polynomial has degree 15, so it generates the matching field $J$. The program checks the reduced defining polynomial and its embedding in $L$. The field $J$ has signature $(3,6)$ and discriminant $359780495622668851640558062668638760000000000000000$. It has 27 primes over $S=\{2,3,5,7,71,2141\}$.

The 36 rows of data.gp are integral-basis coordinates in $J$. They were found by compressing a candidate S-unit system modulo squares and shortening its representatives. Verification uses only the 36 integer vectors, exact valuations, and independent quadratic residue characters. Each representative has even valuation at every prime outside $S$. The verifier factors its rational norm and checks every prime over the remaining rational support. Its 36 independent characters come from simple degree-one reductions with unit values. Sign and valuation parities give the rational norm. The norm map has rank seven. The kernel on these representatives consequently has dimension 29.

For $u$ in this kernel put $\gamma=\iota(u)$, where $\iota:J\to L$. Its elliptic Kummer representative is
\[
 V(u)=\gamma N_{L/K}(\gamma)\pmod{L^{\times2}}.
\]
Its cubic norm is $N_{L/K}(\gamma)^4$. Its valuations outside $S$ are even, so it is in the unramified local cohomology at all good odd places outside $S$. The local Kummer group there is precisely the unramified subgroup. The program takes the relative cubic norm even for constants, so $V(-1)=1$.

The 201 good flag evaluations inspect a simple pair root and a simple resolvent-cubic root over the same finite field. At each flag the verifier evaluates the product formula above, together with all nine old linear representatives from the [existing transfer calculation](../extra-symbols/EXTENDED_SELMER.md). The 29 independent joint flags, together with the seven rational norm rows, give rank 36 on the matching columns. In particular $V$ is injective on the displayed norm kernel. For every earlier class, old_relations.gp multiplies its Kummer representative by the predicted product from the matching field and finds an exact square root over $L$. Each of the nine equality masks is also checked against every bad-place and real-place row. This binds the newly added dimensions to the earlier bases.

## Local groups and the two intersections

For a finite place $v$ of $K$, let $k$ be the number of factors of the cubic above $v$. Nonzero local two-torsion points correspond to the cubic roots of the marked equation. Thus $\dim E(K_v)[2]=k-1$. The dimension of the local elliptic group modulo two is $k-1$ at odd places and $k-1+[K_v:\mathbb Q_2]$ at dyadic places, by the local formal group. The program encodes both the valuation parity and the squareclass of the remaining unit. At odd residue characteristic the residual quadratic character suffices. At two the even invariant factors of the unit group modulo $\mathfrak p^{2e+1}$ give all unit bits by Hensel's lemma.

For an integral basis vector with rational denominator $d$, multiply the field element by $p^{v_p(d)+(v_p(d)\bmod2)}$, a square. Its coordinates are then rational $p$-integers. The implementation removes the prime-to-$p$ denominator modulo $p^N$ and uses a small integral representative. For every local factor the error has valuation at least $Ne$. The accepted representative has valuation strictly below $Ne$ at odd $p$ and strictly below $Ne-2e$ at two. Thus it has exactly the original local squareclass. Unresolved precision aborts the computation.

The local witness spans start with the earlier proved classes. Additional abscissas on a minimal elliptic model are accepted only after verifying that the completed-square ordinate is a local square. The cubic-root shift is transported by the same Weierstrass change of coordinates. The formal-series candidates at two merely generate abscissas. Each accepted abscissa undergoes the exact local square test. At a place where the invariant twisting scale is a square, the two targets have identical local Kummer images. The short equations are related by $(x,y)\mapsto(sx,s^{3/2}y)$, multiplying $x-r$ by the square $s$.

At each real pair-field place with three real roots the Kummer image requires positive sign at the smallest root and positive total norm. This follows by inspecting the two possible abscissa intervals. With one real root, its sign is positive. real.gp identifies the relevant roots using rational separators and exact algebraic signs. For a matching unit, the sign of $V(u)$ at a real flag is the sign of that matching value times the signs of all real factors above the pair place. The omitted complex factors have positive product.

At all 30 finite places the measured matching space is restricted by linear squareclass tests. Native witness spans of the exact theoretical dimension are full local images. One place above seven on $E_{43}$ has a proper witness span. The verifier computes the lower bound by enforcing that span and the upper bound by omitting its condition. These lower and upper spaces agree, giving the two dimensions in the table. The previously proved equality of the Selmer groups under the everywhere-unramified character passes the results to the respective partners $E_3,E_{40}$.

## Remaining rank and pairing questions

Let $c_J=\dim_{\mathbb F_2}\mathrm{Cl}_S(J)[2]$. The exact S-unit sequence gives $\dim J(S,2)=36+c_J$. Since the measured subspace already has full rational norm image, it has codimension $c_J$ on the full rational norm kernel as well. Consequently the full pure matching contribution to each elliptic Selmer group has dimension at most its displayed dimension plus $c_J$. Other components of the degree-45 cohomology can occur. No class-group certification of $J$ is assumed.

On $E_3$ the anchorless class $b$ annihilates the old three-dimensional subspace. Its pairing with any of the four independent new classes can supply an obstruction. In particular a nonzero value against the three-column class above would exclude a global point on the anchorless quartic. On $E_{43}$ the old four-dimensional restriction had rank zero. After quotienting the six measured classes by the two verified rational-point classes, five independent off-diagonal entries of the resulting four-dimensional alternating form remain to be computed. The previously verified zero is its sixth off-diagonal entry. [Anchorless pairing](../anchor-pairing/ANCHOR_PAIRING.md) · [Overlap-curve pairing](../ct-conics/type-method/COORDINATE_FREE_PAIRING.md)

## Replay

From this directory run the following with PARI/GP 2.17.2. Both GP replays must exit zero with empty stderr. Compare the first stdout to receipt.txt and the second stdout to relation_receipt.txt. The relation replay uses none.gp to skip the redundant finite local enumeration.

    gp -fq -s 650M ../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp field.gp data.gp units.gp local.gp real.gp compare.gp
    gp -fq -s 700M ../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp field.gp data.gp units.gp none.gp local.gp old_relations.gp
    python3 combine.py receipt.txt | cmp - result.json

The Selmer computations do not classify rational points on the measured coverings. The coefficient-six disjoint-interval problem and the all-length prize statement both remain open.
