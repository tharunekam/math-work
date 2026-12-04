# A 4-Selmer lift for the coefficient-six root class 3

Over the degree-15 pair field $K$, the class $b$ of the locally soluble covering $C_3$ lies in the image of $\operatorname{Sel}_4(E_3/K)\to\operatorname{Sel}_2(E_3/K)$. Consequently it pairs to zero with **every** class in $\operatorname{Sel}_2(E_3/K)$, including the new matching class of mask 17314086976. The rank of $E_3(K)$ and the existence of a $K$-point on $C_3$ remain open.

## Equations and cover map

Use the monic sextic $H(T)=T^6+32T^5-900T^3+2592T+26244$. In its sextic root field let $\theta$ be the root identified in pair.gp and let $\beta$ be the representative of mask 3 in the certified basis. Its rational norm is $9$. Over $K$ write $H=QV$ with $Q$ the marked quadratic and $V$ the complementary quartic. The product of the two marked conjugates of $\beta$ is $\chi=\delta_3$. Write $A=K[r]/V(r)$, and $B\in A$ for the image of $\beta$ under $\theta\mapsto r$. The replay verifies $N_{A/K}(B)=9/\chi$ and that $\chi$ is nonsquare in $K$. The covering under consideration is $C_3:w^2=V(T)/\chi$ with Jacobian $E_3$. Its identification as the 2-cover representing $b$ is in [the anchorless quartic certificate](../../mask3/CLASS3_UNRAMIFIED.md).

In $\mathbf P(A)$ take the curve $D$ where $Bz^2=U-D_1r$ for scalars $U,D_1$. Specifically, set the $r^2$ and $r^3$ coefficients of $Bz^2$ to zero. The verifier constructs both symmetric matrices in the basis $1,r,r^2,r^3$ and checks the pencil determinant is a separable quartic. With weighted projective coordinates $[U:D_1:W]$ of weights $1,1,2$, the map to $C_3$ sends

$$
[z]\longmapsto [U:D_1:3N_{A/K}(z)/\chi].
$$

The norm identity gives $W^2=V^{\rm hom}(U,D_1)/\chi$. The two scalars $U,D_1$ have no common zero on $D$, since $B$ is invertible and the algebra is étale. This formula therefore extends over both infinite points.

Over an algebraic closure with $V=\prod_i(T-r_i)$, the four equations are $B_i z_i^2=U-D_1r_i$. Above the projective line the generic eight lifts correspond to independent sign changes modulo simultaneous negation. The three square ratios with a fixed fourth root are independent modulo squares in the rational function field, by valuation at their three distinct zeroes. Thus the curve is geometrically connected. Its four distinct branch values each have simple ramification of index two, with four points over each. The equations are smooth there since only one coordinate can vanish and its corresponding linear form on the line has a simple zero. Off these four fibers the cover is étale. Riemann–Hurwitz gives genus one.

The map to $C_3$ quotients by even sign changes modulo simultaneous negation. This group has order four. A nonidentity element changes one pair of signs. A fixed projective point would have two zero coordinates, which is impossible. Hence the quotient map is étale. On a geometric genus-one curve a fixed-point-free involution is translation by a nonzero 2-torsion point. All three occur here. The induced map of Jacobians consequently factors multiplication by two followed by an isomorphism to $E_3$. That isomorphism is defined over $K$ by the quotient property. The composite $D\to C_3\to E_3$ is therefore a 4-covering whose intermediate 2-cover is the specified $C_3$.

## Local points

At the six rational primes of bad or dyadic support the verifier tests exact local squares in **every** completion of the sextic field. The entry $c_p/\beta$ is a square for each listed rational scalar.

| $p$ | 2 | 3 | 5 | 7 | 71 | 2141 |
|---|---:|---:|---:|---:|---:|---:|
| $c_p$ | 5 | 3 | 1 | 1 | 1 | 1 |
| Number of sextic completions | 1 | 4 | 2 | 4 | 3 | 2 |

For any $v\mid p$ of $K$, scalar extension to $K_v$ and projection onto the quartic factor sends these roots to $z\in A\otimes K_v$ with $Bz^2=c_p$. This gives a point of $D(K_v)$ above $[U:D_1]=[1:0]$. Both real sextic conjugates of $\beta$ are positive. At every real $v$ the same argument works with scalar one, with arbitrary square roots in the complex factors.

At any other finite $v$, the residue characteristic is odd and $H$ has unit discriminant. The quartic root algebra over the valuation ring is étale, with four distinct geometric residue roots. The proof computes the ideal support of $\beta$ and verifies that $B$ is a unit at $v$. The preceding diagonal equations and their geometric connectedness, smoothness and genus calculation now also apply to their special fiber. They give a smooth model over the valuation ring (equivalently, the same local Jacobian criterion applies to the integral equations). The Weil bound gives a point on its smooth projective genus-one special fiber over every finite residue field. Hensel lifting gives a point of $D(K_v)$.

## Arithmetic consequence

Local solubility puts the composite in the 4-Selmer group. The kernel of the Cassels–Tate pairing on the 2-Selmer group is precisely the image of the 4-Selmer group. The entire row of $b$ therefore vanishes without a bound on the size of the 2-Selmer group. On the measured seven-dimensional subspace the alternating matrix has nullity at least one and its other pairings are undetermined here. [T. Fisher, *On binary quartics and the Cassels–Tate pairing*, §1](https://doi.org/10.1007/s40993-022-00376-z)

The earlier cubic torsion calculation gives $E_3(K)[2]=0$, so the inclusion of the 2-Selmer group into the 4-Selmer group is injective. The exhibited element doubles to the nonzero image of $b$, providing an element of order four. Together with the seven independent 2-Selmer classes this yields $|\operatorname{Sel}_4(E_3/K)|\ge256$. If the image of $b$ in the Tate–Shafarevich group is nonzero, it is twice a class of order four there. Neither possibility determines whether the five-term collision occurs.

## Reproduction

Use PARI/GP 2.17.2 from this directory. A successful replay has exit zero, empty standard error and stdout matching receipt.txt byte for byte.

    sha256sum -c MANIFEST.sha256
    sha256sum -c DEPENDENCIES.sha256
    gp -fq -s 440M ../../../next-ratio/fields.gp ../../pair.gp verify.gp > /tmp/c6-four-cover.out
    cmp /tmp/c6-four-cover.out receipt.txt
