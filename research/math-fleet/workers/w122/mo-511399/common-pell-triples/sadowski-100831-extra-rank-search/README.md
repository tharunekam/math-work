# Explicit 2-covers at the fourth positive Sadowski parameter

At \(t=100831,u=579234\), the coefficients are \(1,1209979,122004602529\). The five known inputs are \(100831,189881,403325,1927583,24014109457033119593210430431\). The monic roots are \(0,147622884958834362,147623006962226912\). Its full 2-Selmer group has order 64. The five independent columns from rational two-torsion and the three specialized generic generators span 32 classes. A rational point in any of the other 32 classes would prove that the rank is exactly four.

For each of these 32 classes and each of its three pair projections, the certificate records a rational conic base point, a minimized binary quartic, its lift and all coordinate transformations. None of these 96 forms admits a positive ordinate-square solution at a primitive parameter \(|s|\le10000,\ 1\le t'\le10000\). In fact no primitive pair passes all the necessary square congruences. The 96 boxes contain 19,200,960,000 signed pairs before primitivity or modular tests. Their invariant multipliers after reduction are 1 for 48 forms and 2 for 48 forms. This is a finite search on specified projective coordinates. The arithmetic rank and any additional special-fiber integral inputs remain unresolved.

For a positive control, the independent rank-five special fiber \(t=9932,u=57059\) has rational points outside the specialized rank-three subgroup. Eight constructed quartics furnish respectively \(5,7,6,3,7,6,5,6\) primitive parameter pairs in \(|s|\le2500,1\le t'\le2500\). Every one of the 45 lifts is checked by squaring its ordinate on the original monic cubic. The count distinguishes parameter pairs; repeated abscissae across pairs can occur.

## Construction and verification

The 2-Selmer computation follows the exact local Kummer computation in [sadowski-generic-mordell-weil](../sadowski-generic-mordell-weil/README.md), with the certified factor engine from [origin-catalog](../origin-catalog/origin-catalog.mjs). The supported square classes use the sign and all prime divisors of \(2pq(q-p)\). At each place the two torsion vectors and explicit local abscissae attain the full expected local image dimension (one at the real place, three at 2, two at the odd bad primes). The nullspace of their local linear constraints gives all global Selmer classes. The specialized generators have abscissae \(bc(1+x)\) for \(x=0,(21t+13-3u)/2,4t+1\). The code checks their global Kummer span together with two-torsion has exactly 32 elements and is contained in the Selmer group.

For cubic roots \(e_i=0,p,q\) and a signed square-class triple \(d_i\), the covering equations are \(X-e_i=d_i(u_i/w)^2\). On the first conic use indices \(i,j\) and \(A=d_i,B=-d_j\). An exact base point \((u,v,w)\) satisfies \(A u^2+B v^2+(e_i-e_j)w^2=0\). A weighted ternary lattice search supplies the recorded points. Lines through that point give
\[
 U=B u t'^2-2Bvst'-Au s^2,\qquad W=w(Bt'^2+As^2).
\]
The third equation is equivalent to the binary quartic \(d_k[d_iU^2+(e_i-e_k)W^2]\) being square. Removing rational square content and invertible parameter changes over \(\mathbb Q\) preserves the rational covering problem. We keep the lift \(X=e_i+d_i U^2/W^2\) with each resulting form. The search tests its explicit coordinate box. It covers neither the omitted projective direction \(t'=0\) nor unbounded parameter heights.

The sieve includes moduli \(64,27,25,49\) and every prime from 11 through 211. Each table tests the homogeneous quartic for a square residue and removes pairs simultaneously divisible by its base prime. It packs exactly 32 successive signed numerators into each word. It then tests the gcd and the integer square for every survivor and verifies the rational elliptic lift. Run `node verify.mjs` to regenerate all 104 models, both searches and the exact receipt.

The known five inputs on the Sadowski family are due to Christopher Sadowski, as credited by Andrej Dujella in MathOverflow 511399. The separate [all-origins theorem](../sadowski-all-recurring-origins/README.md) treats recurring sections on the generic rational isogeny class.
