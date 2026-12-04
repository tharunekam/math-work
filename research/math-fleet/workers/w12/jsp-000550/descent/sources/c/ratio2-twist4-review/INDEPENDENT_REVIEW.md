# Independent review of coefficient two, root class four

The finite intersection is empty. For a collision of length-five interval LCMs with $F(y)=2F(x)$, the homogeneous sextic root class cannot be 4 in the ordering of the coefficient-two field certificate. Root class 7 remains open. The input used here is the earlier matching descent's eight necessary squareclasses for a normalized elliptic half in class 4. This review checks the link to those squareclasses and independently recomputes the subsequent arithmetic. [Primary exclusion packet](../../general/ratio2/twist4-certificate/TWIST4_EXCLUSION.md) · [Earlier matching descent](../../general/ratio2/matching-descent/MATCHING_DESCENT.md)

## Half and resultant

Write $A_i=(T_0-r_i)^{-1}$ and $s=T-T_0$, where $T_0=-18$. The homogeneous condition gives $H_i^2=1+sA_i$ with $H_i=\sqrt c\,h_i$, where the $h_i$ are conjugates of one sextic-field element. Fix a complementary quartet and abbreviate its four values by $a,b,c',d$. Choose the point with $w=qabc'd$, with $q$ the base ordinate. The Weierstrass change of variables gives $X_P=q^2(2abc'd+2+s\sum A_i)/s^2$. Write $\lambda_{ab}=-q^2(A_aA_b+A_{c'}A_d)$ for the two-torsion root at the indicated flag. Substitution of $H_i^2=1+sA_i$ gives
$$
X_P-\lambda_{ab}=(q/s)^2(ab+c'd)^2.
$$
Let $u_1,u_2,u_3$ be $q/s$ times the three analogous signed pair sums. Their squares are the three root differences. The usual tangent-and-chord half has $X_Q=X_P+u_1u_2+u_1u_3+u_2u_3$, for one of the two overall ordinate signs. Changing all three signs preserves its abscissa. Thus
$$
X_Q-\lambda_{ab}=(u_1+u_2)(u_1+u_3)
=(q/s)^2(a+c')(a+d)(b+c')(b+d).
$$
At the all-ones point all three $u_j$ have the same leading term $2q/s$. The resulting half has a pole at the elliptic origin. The other three translate by nonzero two-torsion, so this gives the normalized half used by the earlier descent. The common scale $\sqrt c$ contributes its fourth power to the rectangle, leaving its squareclass invariant. Finite positive-center candidates have $T\ne T_0$ and no vanishing branch coordinate. The reduced base direction at good primes is handled below.

For tagged quadratic polynomials $X^2-SX+P$ and $X^2-S'X+P'$ of the two pairs, the four-factor product is $\operatorname{Res}(X^2-SX+P,X^2+S'X+P')$. Direct expansion gives $(P-P')^2+(S+S')(SP'+S'P)$. Our native verifier computes the polynomial resultant itself and checks it descends from the quadratic extension to the degree-45 flag field.

## Global coefficients

The root field at 3 splits in degrees $1,1,1,1,2$, all unramified. The rational prime 3 can therefore be used as uniformizer in every factor. Independent valuation and quadratic-residue characters at those places give four local scalar classes. Adjoining the three locally soluble abscissas $-522,-495,-477$ enlarges their span to 32. This quotient of order eight exhausts the upper bound $|J(\mathbb Q_3)/2|=|J[2](\mathbb Q_3)|=8$. Exactly eight of sixteen global fake classes pass. Independently extracting squares for the three signed finite generators gives global indices $8,12,7$ with scalar witnesses $-5,10,-15$ respectively. Their three bits are independent. The true-to-fake kernel has dimension one by the even-sextic descent with rational infinities. The infinity difference is nonzero modulo two because its divisibility would give a rational theta characteristic, whereas $S_6$ fixes neither a branch root nor a triple partition. There is no rational 2-torsion. This gives rank four and all required 2-adic coefficients. [Primary rank argument](../../general/ratio2/twist4-certificate/JACOBIAN_RANK.md)

Independent counts give $|J(\mathbf F_7)|=143$, excluding rational 3-torsion. Independently computed images in the reductions modulo 3 have common kernel zero on all $3^4$ generator combinations. Consequently the global coefficient subgroup has index coprime to 24. The same four coefficients modulo 24 apply at all places. Class 4 requires the first two odd and the third even.

## Dyadic squareclasses and signed logarithms

Directly enumerating both chart coordinates and all 256 scales, including the zero residue, gives the same 128 signed center disks as successive binary lifting. The reciprocal chart has even inverse slope. At the unique sextic prime over 2, $e=6$ and the residue field has order two. For each even valuation, the verifier tries all 64 possible unit roots modulo $\pi^7$. Squaring these exhausts all potential unit-square residues modulo $\pi^{13}$, because $2\pi^7$ has valuation 13. Any match lifts by Hensel. Iteration and exact ideal valuations then give a square-root approximation and its certified error. Opposite signs do not change the rectangle.

Let $n$ be the input valuation, $d$ the attained squared error, and $E$ the lower bound on the change of the squared input throughout the rational disk. The tested inequality $E>n+12$ makes its squareclass constant. A sign of the square root is determined to valuation at least $\min(d,E)-n/2-6$. All six conjugates have the same bound, since there is just one sextic place over 2. The other three edge factors in each summand of the product difference have valuation at least $n/2$ each. Consequently the resultant difference in rationally normalized valuation is at least $(\min(d,E)+n-6)/6$. A flag place is used only when this exceeds its resultant's normalized valuation by more than two. The finite unit group modulo $\mathfrak p^{2e+1}$ plus parity of the valuation then distinguishes stable squareclasses. At most one of the eight original masks occurs per affine disk, and none occurs on the reciprocal disks. The two remaining masks are 10018860 for $t=0\bmod8$ and 11043092 for $t=4\bmod8$.

For independent abelian logarithms we moved both reference points, used the multiple 864 in place of 288, took different lifts in the signed disks and used the differential equation $2G U'+G'U=0$ for $U=G^{-1/2}$. All 128 point rows and all four generator pairs agree at the reported modulus. The smallest measured absolute output precision was 175 bits. The reciprocal curve polynomial $F(s)=9+32s-100s^3+32s^5+36s^6$ has a smooth finite chart $(W-3)/2$ since the linear coefficient of its derivative in that coordinate is odd. The two close successive divisor points have $d$ divisible by four and the same ordinate branch. On such analytic disks abelian logarithm differences are computed by a convergent local primitive. For $G=F(a+dX)/F(a)$, every positive-degree coefficient of $G-1$ has valuation at least $2+jv_2(d)$ in degree $j$. Since $v_2{\binom{-1/2}{k}}\ge-2k$, the degree-$j$ coefficient of $U$ has valuation at least $jv_2(d)$. The tails beyond 31 terms in our two integrated series remain above 50 bits after division by 864. The primary 25-term truncation similarly exceeds 40 bits. [Katz and Kaya, *p-adic Integration on Bad Reduction Hyperelliptic Curves*](https://doi.org/10.1093/imrn/rnaa272)

On the affine signed disks $t$ changes by a multiple of 256 and the ordinate has valuation one. The differentials from the reciprocal coordinate become $-t\,dt/z$ and $-dt/z$. Expanding the signed square root gives integrals of valuation at least 7. Indeed a degree-$j$ coefficient of $(D(t+256X)/D(t))^{-1/2}$ has valuation at least $4j$ by the binomial bound and $v_2(D(t))=2$. The reciprocal chart has a unit ordinate and gives an even stronger estimate. The signed residue modulo 256 chooses the required branch. These estimates make all log rows constant modulo 128 on the supplied disks. After taking $(2\log_1,(\log_2-123(2\log_1))/2)$ modulo 8, each mask has 5,184 candidate tuples modulo 24.

## Eight good primes

PARI supplied the splitting field reductions of the six roots, the four quartic coefficients and leading coefficient, the base ordinate, the tagged torsion root, and the reduced global unit products. Independent Python arithmetic identified all flag partitions from those values. At each prime the Frobenius orbits covered the 45 rectangles exactly once. A Tonelli–Shanks implementation took roots in the **specified Frobenius subfield**, and every sign assignment was propagated around its root orbit. These six signed values are common to every flag at that slope. The common overall negative does not change any rectangle. Every root-field scalar unit squareclass was used. At a root of $H$ one coordinate is zero and all cross edges with other coordinates are nonzero. If $T$ reduces to $T_0$, opposite-sign edges vanish to first order with leading coefficient proportional to $H_i(A_i-A_j)/2$. Every rectangle has an even number of these edges, so the discarded power of $T-T_0$ is square. This includes both ordinate signs of the curve. All three base and nonbase control signatures pass at every good prime.

The center test independently enumerates all pairs $(x,y)$ modulo each prime satisfying $F(y)=2F(x)$, with both infinity signs included. When a finite reduced slope comes from two centers that both vanish, the quartic equation after dividing out the common scale forces $t=2$ and $z=-30$. Accepted signed points are combined in a single quotient modulo 24. This prevents a modulus-eight point and a modulus-three point of different signs from being matched.

For each prime our separate Cantor implementation changes to the odd model via $s=1/(t-r)$ at the **last** rational branch root, with no leading-coefficient rescaling. We count points over the base field and its quadratic extension, obtaining the Jacobian order by $(|C(\mathbf F_p)|^2+|C(\mathbf F_{p^2})|)/2-p$. We generate and count the full subgroup of order supported on 2 and 3, then quotient directly by its multiples of 24. We compared the four-coefficient class in that quotient for every surviving tuple and every admissible signed point.

| Prime | Jacobian order | Mask 10018860 | Mask 11043092 |
|---:|---:|---:|---:|
| 17 | 372 | 1,728 | 1,728 |
| 53 | 2,808 | 576 | 576 |
| 59 | 4,572 | 192 | 192 |
| 61 | 3,048 | 96 | 96 |
| 127 | 14,640 | 16 | 32 |
| 367 | 132,480 | 8 | 32 |
| 823 | 683,712 | 0 | 8 |
| 853 | 693,312 | 0 | 0 |

The first class is excluded at 823 and the second at 853. This verifies the class-4 result with no assumption about the global rank of any degree-15 elliptic curve.

## Replay

The receipt compares against the frozen primary receipt and includes its upstream manifest hash. The finite verification uses Python 3 with NumPy. Run from this directory.

    python3 verify.py

To regenerate the input arithmetic with PARI/GP 2.17.2, run the following from this directory. The runner copies even.gp from the frozen primary package and constructs the disk input from its receipt. The independent direct enumeration in verify.py checks these inputs against the defining equations.

    python3 replay.py --gp /path/to/gp
