# The class-117 quartic represents a nonzero 2-Selmer element

Let $K$ be the degree-15 unordered-pair field of the coefficient-12 sextic $H=QV$ from PAIR_COVERS.md. Write $\delta=\delta_{117}$. The smooth projective quartic $C_\delta:w^2=V(T)/\delta$ has points over every completion of $K$. Its specified degree-two map to the $T$-line gives a nonzero element of the 2-Selmer group of its Jacobian. Whether that element comes from a global point remains open.

## The norm and Kummer class

Use $C_0:W^2=V(T)$ with the positive infinity as elliptic origin and $B$ the opposite infinity. A fiber of $T$ is linearly equivalent to $O+B$, so quartic conjugation takes $R$ to $B-R$. Write $M=K(\sqrt\delta)$, and write $\sigma$ for its nonidentity automorphism. The map $W=\sqrt\delta\,w$ identifies the curves over $M$. Descent gives
\[
C_\delta(K)\ne\varnothing\quad\Longleftrightarrow\quad
 B=R+\sigma R\text{ for some }R\in E_0(M).
\]
This includes the smooth points at infinity. Their two parameters are defined only over $M$ on $C_\delta$.

To read the untwisted Weierstrass model put $z=1/T$ and $z^4V(1/z)=az^4+bz^3+cz^2+dz+1$. Then $E_0$ is given by
\[
Y^2=X^3+cX^2+(bd-4a)X+(ad^2+b^2-4ac).
\]
The opposite infinity has $B_x=d^2/4-c$ and $B_y=(-dB_x-2b)/2$. Let $E_\delta$ be the quadratic twist. Its 2-torsion is canonically identified with $E_0[2]$. Write $L=K[\theta]$ with $\theta$ a root of this Weierstrass cubic. The target is the untwisted Kummer class $\kappa_0(B)=[B_x-\theta]$ in the norm-square subgroup of $L^\times/L^{\times2}$. Its norm equals $B_y^2$. The quartic $V$ is irreducible and the four halves of $B$ are its four branch points. Thus this class is nonzero. The cubic is irreducible, so $E_\delta(K)[2]=0$.

In detail, choose $2U=B$ geometrically. The covering $C_\delta\to E_\delta$ over $M$ sends $R\mapsto 2R-B$. If $R$ gives a norm witness, the twisted half $R-U$ of $2R-B$ has Galois cocycle $gU-U$. Indeed $gR=R$ on the character kernel and $gR=B-R$ on its complement. The sign of a 2-torsion difference is immaterial. Conversely, take a twisted point with this Kummer class and choose its half so the two cocycles agree as cocycles, after translating by a 2-torsion point. Adding $U$ gives the required norm witness. This argument works over every completion, including those where the twisting character is trivial. Consequently global solubility is equivalent to membership of this particular class in $E_\delta(K)/2E_\delta(K)$. Since the twist has no rational 2-torsion, any global point representing the nonzero class has infinite order.

The original two center-generator abscissas $T=-3,6$ give squareclasses whose product is $\delta$ in $K^\times/K^{\times2}$. Each individual $V(T)$ is nonsquare. These degree-two fibers yield no odd-degree divisor on $C_\delta$.

## All local conditions

The certified sextic discriminant support is $S=\{2,3,5,11,13,71,401\}$. The multiplier $\delta$ is the product of two conjugates of a sextic $S$-unit. Away from $S$ it is a unit, $V$ has integral coefficients and separable reduction, and the smooth genus-one double cover has good reduction. Hasse's bound gives a point on its smooth special fiber at each such prime, and Hensel lifting gives a local point.

The receipt gives an individual abscissa for every prime above $S$, with rows $(j,e,f,T,v(V(T)/\delta))$ in PARI prime order. Those 32 valuations are even. For odd residue characteristic, the remaining unit has square residue. For each dyadic prime the unit has even exponent coordinates in the full residue unit group modulo $\mathfrak p^{2e+1}$, which implies it is a local square by Hensel. The three real places have positive values at $T=-6,-51,-6$ respectively, in PARI embedding order. Complex places are automatic. These facts put $\kappa_0(B)$ in the actual 2-Selmer group of $E_\delta$. They do not determine its image in the Tate–Shafarevich group.


## Replay

In this directory run PARI/GP 2.17.2. Both receipts include the output of their dependencies. The first two input files are bound by PAIR_SHA256SUMS.

    gp -fq -s 512M ../next-ratio/fields.gp pair.gp torsor_norm.gp > /tmp/r12-norm.txt
    cmp /tmp/r12-norm.txt torsor_norm.txt
    gp -fq -s 512M ../next-ratio/fields.gp pair.gp torsor_norm.gp selmer117.gp > /tmp/r12-selmer117.txt
    cmp /tmp/r12-selmer117.txt selmer117.txt

The independent Galois-cycle proof is in [the coefficient-12 Jacobian certificate](../../search2/ratio12/RANK_AND_LOCAL3.md). The quartic and its multiplier are defined in [the pair-field construction](PAIR_COVERS.md).
