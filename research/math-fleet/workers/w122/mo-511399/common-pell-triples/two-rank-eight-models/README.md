# Two positive coefficient models of exact rank eight

Both curves below have Mordell–Weil rank exactly eight over \(\mathbb Q\). They arose in the complete raw coefficient search through one million with prescribed inputs \(1,4\).

| Positive coefficients \((a,b,c)\) | Positive input and ordinate \((x,y)\) | Split roots \(p,q\) |
|---|---|---|
| \(2596,20351,374999\) | \((1,4452000),(4,35610165)\) | \(6658107245,7578773453\) |
| \(155681,803735,878042\) | \((1,331462044),(4,2651687595)\) | \(569018630268,580586818335\) |

The coefficient-model equation is \((1+ax)(1+bx)(1+cx)=y^2\). Put \(Z=bc(1+ax)\) and \(Y=abc\,y\). Then \(Y^2=Z(Z-p)(Z-q)\), with \(p=c(b-a)\) and \(q=b(c-a)\).

Three generators on each curve come from \(x=0,1,4\). Five more integral points were found by searching small signed square classes of \(Z-r_iD^2\) near each of the three roots \(r_i\), with \(D=1\) at every displayed hit.

| Source | Extra integral point \((Z,Y)\) |
|---|---|
| 2596,20351,374999 | \((182125,3031436531200)\) |
| 2596,20351,374999 | \((33970509,41204023108416)\) |
| 2596,20351,374999 | \((130148549,79551141641496)\) |
| 2596,20351,374999 | \((241166165,106561284452040)\) |
| 2596,20351,374999 | \((6467262305,37038848306460)\) |
| 155681,803735,878042 | \((568887351219,934746591845286)\) |
| 155681,803735,878042 | \((568881382542,955998548462034)\) |
| 155681,803735,878042 | \((568873734720,982587158295120)\) |
| 155681,803735,878042 | \((580914047868,1503737506766880)\) |
| 155681,803735,878042 | \((581294926662,2247924909001734)\) |

## Rank certificate

For the full rational two-torsion curve the Kummer homomorphism uses the square classes of \(Z\) and \(Z-p\). At a root, replace the vanishing difference by the product of the two other differences. Each global square class is supported on \(-1\) and the primes dividing \(2pq(q-p)\). The verifier proves the completeness and primality of this support by division. Both curves have sixteen support primes, hence thirty-four binary variables for the two square classes.

At each odd bad prime \(\ell\), the local image \(E(\mathbb Q_\ell)/2E(\mathbb Q_\ell)\) has order four. At two it has order eight. These sizes follow from full rational two-torsion and the local formal group. Each stored local abscissa has square product in the local field and therefore gives a local point. The witnesses generate the full image of the required size. Every rational point has \(Z\ge0\), which also imposes the real sign constraint on the first class.

The annihilators of all local images and the real sign condition have binary matrix rank twenty-four. The two-Selmer upper bound on the free rank is therefore \(34-24-2=8\). The two independent rational two-torsion points together with the eight displayed points have 1024 distinct global Kummer images, of binary dimension ten. Since \(E(\mathbb Q)/2E(\mathbb Q)\) has dimension \(r+2\), this proves \(r\ge8\). Thus both ranks are exactly eight.

The primary computation uses arbitrary-width integers for the global masks in the existing split-descent construction. The standalone verifier uses arrays of individual bits and independent row elimination. It reconstructs all prime supports, local square classes, local images, global Kummer classes and the original positive input products.

The result establishes exact ranks and the listed positive inputs. Full odd saturation of the generated groups, additional positive inputs, and the rational-origin classification remain open for these two curves.

## Replay

~~~sh
node verify.mjs
~~~

Both rank calculations and the standalone verifier body passed in cloud V8. The native runtime was offline during this packet, so the Node file-loading entry point awaits native replay.
