# Pairing tests for the degree-15 class-117 quartic

Let $K,H=QV,\delta=\delta_{117},C_\delta,E_0,E_\delta,B$ have the meanings in [the Selmer certificate](ANCHORLESS_SELMER.md). The class $\kappa_0(B)$ belongs to $\operatorname{Sel}_2(E_\delta/K)$. We tested the classes from the original branch field and from the entire 2-saturation of the known untwisted elliptic controls. Both sources contribute just the line through $\kappa_0(B)$ to the twisted Selmer group. Three quaternion classes on the quartic also give a direct Brauer–Manin test. Their simultaneous values cancel at every common rational direction satisfying the necessary local conditions. Class 117 remains open.

## The fields forced by a second Selmer class

Let $F$ be the full splitting field of $H$, and $M=K(\sqrt\delta)$. Over $K$ the group of $F$ is $S_2\times S_4$. Its quadratic subfields come from the quadratic and quartic discriminants and their product. The four square tests in torsor_norm.txt give $M\cap F=K$. Therefore $\operatorname{Gal}(FM/K)=C_2\times S_4\times C_2$.

The common 2-torsion $W$ is the natural two-dimensional $\mathbf F_2$-module for $S_3$, acting on the three nonzero points through the three bipartitions of the quartic roots. The kernel of $S_4\to S_3$ is $V_4\simeq W$. The normal group $C_3$ of $S_3$ has odd order and $W^{C_3}=0$, so $H^1(S_3,W)=0$. Restriction embeds $H^1(S_4,W)$ in $\operatorname{Hom}_{S_3}(V_4,W)\simeq\mathbf F_2$. The extra central factors of $\operatorname{Gal}(FM/K)$ contribute no classes, since their restrictions would be valued in $W^{S_4}=0$. The known class is nonzero and splits in $F$ because its four halves are the quartic branch points. It spans this one-dimensional inflation image. The same bound applies after adjoining arbitrary quadratic characters of $K$ to $F$, since the added kernel is central and acts trivially.

Consequently an independent partner requires a new affine $S_4$ extension of $K$ with the same $S_3$ two-torsion field. Indeed the translation subgroup of any nonzero affine cocycle is a nonzero $S_3$-stable subspace of $W$, hence equals $W$. A new quartic with the same cubic resolvent still has to satisfy the local Kummer conditions.

## Saturating the available untwisted points

Among the 21 known finite genus-two directions, exactly $t=0,-8/9,129/76$ give points on $W^2=V(T)$, where $T=3t$. Use the first PARI square roots and write $P_0,P_1,P_2$ for their corresponding elliptic points. Positive infinity is the origin and $B$ is negative infinity. The two elliptic operations involved below can be checked just by intersecting a line with the cubic.

Write $E_0:Y^2=X^3+AX^2+DX+F$. For $P=(u,v)$ the lines of slope $s$ through $-P$ leave two additional intersections. Their abscissas satisfy a quadratic with discriminant
$$
 d_P(s)=s^4-2(A+3u)s^2-8vs+(A+u)^2-4(D+Au+u^2).
$$
At a root the doubled intersection equals $P$. Conversely each half of $P$ gives such a tangent, since $P$ is finite and there is no rational 2-torsion. Its abscissa is $(s^2-A-u)/2$; the program verifies each half by doubling on $E_0$.

In the ordered list $(B,P_0,P_1,P_2)$, a mask encodes a sum by its binary digits from least significant first. Exactly the nonzero masks $2,5,7,8,10,13,15$ have a half over $K$. Put
$$
 H_1=P_0/2,\qquad H_2=(B+P_1)/2,\qquad H_3=P_2/2 .
$$
No nonempty subset sum of $B,H_1,H_2,H_3$ has a $K$-half. Hence these points span a free rank-four subgroup that is saturated at 2 in $E_0(K)$. In particular it accounts modulo 2 for its full saturation of arbitrary finite index. This gives no rank upper bound for $E_0(K)$.

## Which Kummer classes survive the twist

The quotient by $R\mapsto P-R$ on $E_0$ sends $R$ to the slope of the line just used. Its quartic is $w^2=d_P(s)$. Twisting gives $w^2=d_P(s)/\delta$, including the projective points at infinity. The Kummer class of this covering is precisely $\kappa_0(P)$ under the shared 2-torsion, by the norm calculation of ANCHORLESS_SELMER.md with $P$ in place of $B$. Thus the locally admissible masks are a linear subspace at each place.

Number the three bits attached to $(H_1,H_2,H_3)$ by weights $1,2,4$. The class of $B$ is known separately to pass everywhere. At the first dyadic place masks 1 and 6 pass, while 2 fails. At the second dyadic place 3 and 4 pass, while 1 fails. These basis and nonmembership tests determine both hyperplanes. Their joint kernel consists of masks 0 and 7.

The dyadic checker covers the two integral charts of the projective line over the local field. Both dyadic residue fields here are $\mathbf F_2$. At a ball represented by the polynomial $f(\pi^h s+a)$, a square constant supplies a point. If each nonconstant coefficient has valuation above $v(f(a))+2e$, the squareclass is constant on the ball. An unresolved ball is split into all residue classes. The checker requires a complete negative result for each exclusion and a positive witness for each acceptance. Its depth limit supplies neither verdict when the recursive check is undecided.

At the degree-two prime above 13, the primitive quartic for mask 7 reduces over $\mathbf F_{169}$ to a nonsquare scalar times the square of an irreducible quadratic. In the PARI finite field it is
$$
 (10y+1)(s^2+9y+3)^2 .
$$
Its leading coefficient is a unit. The resulting homogeneous quartic has no square value in any projective residue direction and has no local point. This excludes the last independent mask. Within the known four-dimensional untwisted Kummer span the only members of the twist's Selmer group are zero and $\kappa_0(B)$. Both have zero Cassels–Tate pairing with $\kappa_0(B)$ by alternation.

## Three direct Brauer evaluations

Let $a_i$ be the $T$-coordinate of $H_i$ on the untwisted quartic. Over $M$ its two points above $a_i$ are interchanged by the twisted involution, as are the two points at infinity. Thus the divisor of $T-a_i$ is the norm of the divisor $H_i-O$ on $(C_\delta)_M$. The quaternion algebra $(\delta,T-a_i)$ is unramified on $C_\delta$. In particular, any global finite point away from these divisors must have total Hilbert-symbol exponent zero by Hilbert reciprocity. Since $\delta$ is nonsquare in $K$, none of these divisors contains a $K$-point.

At an odd prime outside $S$ with nonsquare $\delta$, the quadratic extension is unramified and any target $T$ is integral, since $V$ is monic and $V(T)/T^4$ would otherwise be a square unit. For an integral $a_i$ distinct from $T$ modulo the prime, their difference has zero valuation. If their residues agree and $V(a_i)$ is a nonzero residue square, then $V(T)/\delta$ cannot be square. In the remaining case the common residue is a simple root of $V$. The factor $(V(T)-V(a_i))/(T-a_i)$ is a unit, and $V(a_i)-V(T)$ is the norm of $W_i-\sqrt\delta\,w$. Its valuation is even. Thus the local symbol is trivial for every integral $a_i$. For nonintegral $a_i$ its exponent equals $v(a_i)$ modulo two. Factoring the three denominator ideals gives precisely one nontrivial contribution, on the first quaternion at 1049. The total outside $S$ is mask 1.

The multiplier is positive at all real places and square at every prime over $3,5,11,71,401$. Above 2 and 13 the rational coordinate is common to all places over each rational prime. For the LCM centers $v_2(T)=1$. Exact rational residue subdivision gives row 0 for both dyadic disks $T=2,6\bmod8$. At 13 only $T=10\bmod13$ can pass the nonsplit-place tests, and all thirteen lifts modulo 169 have row 1 on every admissible point. The reciprocal chart is included. The checker may keep a disk as soon as its Hilbert row is provably the designated row, even if it has yet to settle solubility everywhere on that disk. It verifies actual common local points at $T=2$ and $T=10$ respectively. All three reciprocity sums therefore vanish for every allowable common direction, since $0\oplus1\oplus1=0$.

## Remaining global input and replay

A new explicit everywhere locally soluble quartic of the same invariants could supply another element of the twisted Selmer group. A nonzero Cassels–Tate pairing with $\kappa_0(B)$ would prove that this quartic $C_\delta$ has no $K$-point. Tom Fisher's Theorem 3.1 computes the pairing over a number field from representative quartics for the two classes and their sum, via a product of Hilbert symbols. A complete Selmer computation is unnecessary for that implication. Existence of a partner with nonzero pairing is presently unknown. The pairing can have a radical larger than the rational Kummer image. [Fisher, *On binary quartics and the Cassels–Tate pairing*](https://doi.org/10.1007/s40993-022-00376-z)

From this directory run PARI/GP 2.17.2 and compare the exact output with pairing117.txt. There should be no stderr diagnostics.

    gp -fq -s 512M ../next-ratio/fields.gp pair.gp torsor_norm.gp ct_points.gp ct_saturate.gp brauer117.gp eval_brauer.gp diagonal_brauer.gp ct_partner.gp ct_local.gp > /tmp/r12-pairing117.txt
    cmp /tmp/r12-pairing117.txt pairing117.txt
