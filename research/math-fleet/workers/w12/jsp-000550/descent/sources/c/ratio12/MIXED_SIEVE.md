# Coefficient 12 and a simultaneous local sieve

For $D(t)=9t^6+192t^5-600t^3+192t+1296$, the rational Jacobian of $Z^2=D(t)$ has rank six and trivial torsion. The six explicit generators below span its quotient modulo every power of the primes up to 31. Each of the two allowed coefficient-12 root classes has a simultaneous survivor for the finite tests in this packet. Their common period is 6048. These survivors are residue classes of divisor coefficients; neither gives an integral LCM collision.

## The global coefficient lattice

Subtract $O_+$, the infinity with $Z/t^3\to3$, from the points $(-1,39),(1,33),(-2,12),(2,60),(-1/2,285/8)$ in that order. The sixth generator is $O_--O_+$. The five finite generators have independent fake squareclasses $20,11,3,97,99$ in the inherited root-field representation. The full fake Selmer group has dimension five. The infinity difference supplies the sixth true Selmer class. These generators span modulo two. The independent descent verifies the upper bound including all local and true-to-fake kernel obligations. [Jacobian descent and local specialization](../../search2/ratio12/RANK_AND_LOCAL3.md)

The finite Jacobians at the good primes 7,17,19 have orders 143,483,592. Every pair is coprime, so for any potential rational torsion prime there are two good primes of different residue characteristic from it whose group orders are coprime. Prime-to-characteristic torsion injects under good reduction, proving trivial rational torsion.

For each odd prime $\ell\le31$, oddsat2.txt contains six independent characters on the six rational generators. At a selected good prime with $\ell$ exactly dividing $N=\#J(\mathbb F_p)$, multiplication by $N/\ell$ maps into the cyclic subgroup of order $\ell$. The script computes that image for all six generators and performs an exact discrete logarithm in the cyclic group by enumerating its $\ell$ elements. The resulting matrix has rank six modulo $\ell$. This proves that the six classes generate $J(\mathbb Q)/\ell J(\mathbb Q)$, as the global rank is six and the torsion trivial. Successive generation gives the same conclusion for higher powers. The arithmetic transcript records each prime, finite order and character. Its compact input consists only of primes occurring in the certificate.

## The dyadic quotient

In a possible collision the earlier center $x$ is odd, $3\mid x$, the later center satisfies $v_2(y)=1$, and $3\nmid y$. In particular $t=y/x\equiv2\bmod4$ and $v_3(t)<0$. Both root classes 29 and 117 survive the necessary local root-factor tests up to the additional primes in more_places.txt. A zero-product grid pair cannot have both $3\mid x$ and odd $x$ with $x\in\{-2,-1,0,1,2\}$.

Put $\pi^3=2,\ u=t/\pi^2,\ Z'=Z/4$. Over this tame cubic extension,
$$
 (Z')^2=9u^6+96\pi u^5-150u^3+12\pi^2u+81 .
$$
For $Y=(Z'-(u^3+1))/2$ the two special-fiber components are $Y=0$ and $Y=u^3+1$. Their three crossings at the roots of $u^3=1$ have thickness two, verified by evaluation of the branch sextic divided by four at the three critical Hensel lifts. The resolved theta graph with lengths $(2,2,2)$ gives geometric component invariants $(2,6)$. The identity torus has three residue-field points. Consequently $18J$ over the extension lies in formal depth one. Doubling sends depth $i$ to at least $\min(2i,i+3)$, so $9\cdot 2^h\cdot16J$ lies in depth $7+3h$ for $h=3,4,5$. [Split-node and formal Abel-chart justification](../next-ratio/mw3-complete/COEFFICIENT_THREE_EXCLUSION.md)

The root algebra at 2 has one irreducible sextic factor. Hence $J(\mathbb Q_2)[2]=0$, and $J(\mathbb Q_2)/2J(\mathbb Q_2)$ has dimension two. The local points at monic coordinates $T=3t=-30,-29$ give two independent fake images. Use their classes minus $O_+$ in that order, with the ordinates selected in basis32.gp. They generate the full local quotient modulo 32, which is $(\mathbb Z/32)^2$.

Use a reference divisor consisting of the point $(0,36)$ and $O_+$. In the scaled curve these have distinct smooth abscissas $u=0,\infty$ on opposite components. Their canonical differentials are independent on specialization. Therefore the corresponding translated degree-two Abel chart is étale by the coefficient-3 argument. The group arithmetic can be performed in the original rational-variable chart $s=1/(t-5)$. For the final formal comparison the abscissa is $v=1/(u-1)=\pi^2s/(1+(5-\pi^2)s)$, and the ordinate is the minimal scaled ordinate multiplied by $v^3$. The program performs this coordinate change exactly and checks the absolute precision of all four resulting chart coordinates before reduction.

For level $2^h$ the factor 9 removes the odd reduction and $9\cdot2^h J(\mathbb Q_2)$ is tabulated modulo formal depth $7+3h$. The 256 combinations of the two local generators with coefficients modulo 16 include this whole image by the depth bound. At each of the three levels the table has 16 distinct keys. Each generator and every possible center disk match a unique pair of local coefficients. There are 512 signed center disks modulo $2^{11}$ and the program finds a Hensel representative on each disk. Equal $t,Z$ to this precision imply equal $u,Y\bmod\pi^{24}$. All target $u$ specialize to the smooth point with abscissa zero, so this precision suffices through the last depth 22. The six global generator images modulo 32 are $(4,6),(0,17),(1,10),(5,10),(20,31),(14,14)$. The complete list of target projections is in local32.txt.

## Simultaneous finite tests

Write $m=(m_1,\ldots,m_6)$ for the rational generator coefficients. At 3, $m_1=m_4$ and $m_2=m_3+m_5\bmod4$. The ternary formal computation additionally makes a coupled comparison modulo 27. At 11 and 13 the entire computed finite groups have factor orders $(16,9,3)$ and $(8,9,7)$ respectively, with the coordinates coupled to one and the same locally allowable center pair. Their full projection data are stored in the two independent packets. [Odd-place groups](../../search2/ratio12/odd) · [Ternary formal computation](../../search2/ratio12/formal3)

The good-prime tests project onto the complete subgroup supported at the primes dividing $2\cdot3\cdot7$, or the complete 2-primary subgroup for the two additional reductions. Multiplication by the complementary divisor of the finite group order gives the projection up to an automorphism. The polycyclic table enumerates the projected group, starting with the six rational generators. If their reductions do not generate the full primary subgroup, additional local points are added. The reported rows require the order to equal the exact primary part of the genus-two characteristic polynomial evaluated at one. The program tests all center pairs over the residue field satisfying $F(y)=12F(x)$, where $F(z)=z(z^2-1)(z^2-4)$. It includes both directions at infinity where appropriate and the common origin, whose slope is 12 and ordinate is $-5(12^3-12)$. Every recorded GOOD row includes the generator relative orders, power relations, and attainable target indices.

There are explicit simultaneous coefficient vectors for both root masks, modulo $6048=32\cdot27\cdot7$.

| Mask | Coefficient vector | Modulo-32 dyadic coordinates |
|---|---|---|
| 29 | $(823,635,424,2899,4995,2645)$ | $(5,6)$ |
| 117 | $(1751,1112,1224,1963,3124,219)$ | $(5,6)$ |

For each vector, the deterministic verifier identifies an actual signed dyadic center disk, a signed ternary disk, and a coupled local point at both 11 and 13. At all 22 included good primes it supplies an exact relation $b=a+6048c$ in the computed finite group, where $b$ is the generator-vector image and $a$ is a permitted integral-center image. The triples $[b,a,c]$ are indices in the published group tables. Thus even the simultaneous recorded tests retain both masks. This leaves a specific obstruction to closing coefficient 12 by the present sieve.

## Reproduction

Use PARI/GP 2.17.2, then Python 3 for the final integer verification. The scripts write no external state.

    gp -fq -s 512M torsion.gp
    gp -fq -s 512M ../next-ratio/mw3-complete/arithmetic.gp sat_witness_input.gp oddsat.gp
    gp -fq -s 512M ../next-ratio/fields.gp ../next-ratio/local.gp jacobian.gp
    gp -fq -s 512M ramified.gp
    python3 centers.py 11 > /tmp/ratio12-centers11.gp
    cmp centers11.gp /tmp/ratio12-centers11.gp
    gp -fq -s 512M ../next-ratio/mw3-complete/arithmetic.gp basis32.gp /tmp/ratio12-centers11.gp coord32.gp
    gp -fq -s 512M ../next-ratio/mw3-complete/arithmetic.gp finite_good.gp mixed1008.gp
    gp -fq -s 512M ../next-ratio/mw3-complete/arithmetic.gp finite_good.gp good8.gp
    python3 verify_mixed.py > /tmp/ratio12-mixed.jsonl
    cmp verified_mixed6048.jsonl /tmp/ratio12-mixed.jsonl
