# Actual disjoint-block common-phase transport, and its arithmetic limits

Generation 142, research only. This continues SHARED-AFFINE.md in the actual numerical setting; no use is made of symbolic genericity. The local alphabet is complementary diagonal, so every mixed local difference is a signed Gaussian unit and each complete word occurs once for full masks. All designated prime norms are nonzero. This is not the requested bilateral divisor-cover construction.

## Actual two-block transport

Let P be the product of distinct split primes in a first block, and let its signed unit displacement vector numerator be X=a+bi, so its normalized value is X/P. Reflect it to Y=a-bi. Assume a>b>0. Write c=gcd(a,b), p=(a-b)/c, q=(a+b)/c. If p,q are distinct split primes outside the first block, use them as a second block with local displacement words (1,-i) and (-i,1). Their normalized values are 1/p-i/q and 1/q-i/p. The equality a(q-p)=b(p+q) gives
  (p-iq)(a+ib)=(q-ip)(a-ib).
Consequently both blocks have exactly the same nonquarter rotation ratio (a-ib)/(a+ib), so their sum has the same norm before and after the transport. Clearing denominators, the exact global squared-distance equality is
  (a*p*q+P*q)^2+(b*p*q-P*p)^2
    = (a*p*q+P*p)^2+(-b*p*q-P*q)^2.
It is genuinely non-Gram when the first word has both coordinate axes: the first block reflection fixes the real axis and the second block reflection is about a diagonal; no single signed coordinate permutation gives both. The case b>a is obtained by swapping axes; the direct search also finds that version.

An explicit seed uses first-block primes (97,101,109,113,137), first words (1,i,i,1,1) and (1,-i,-i,1,1), P=16531741913, a=437398579,b=315347970. The second split primes are (122050609,752746549). These are actual pairwise distinct primes, not formal variables. Exact normalized radius is bounded above by sqrt(2) sum 1/p, with the second block separated by more than five orders of magnitude. This proves actual simultaneous cross-block compensation. It does not prove infinitely many prime specializations of the displayed formulas, nor growing weighted prime mass.

## Search criterion and census

For any seed actual equal-norm words F,G in Z[i], write their nonquarter quotient R=G/F=(r+si)/D, with D>0 and gcd(r,s,D)=1. A new disjoint prime p in a block transported by R must have a unique local ratio u in {1,i,-1,-i}, and p must divide both coordinates of D*u-(r+si). Indeed after clearing the new block denominator, reduction modulo p leaves the single local signed unit multiplied by an invertible integer. Therefore every eligible new split prime is a factor of one of four exact integer gcds. For a proposed subset the condition is sufficient exactly when
  sum_p [ (D*u_p-(r+si))/p ] * d_p = 0 in Z[i]
for some d_p signed unit. Multiplying by the new block denominator proves sufficiency. The new displacement is nonzero by reduction at any of its primes. A meet-in-the-middle search over the five choices 0,1,i,-1,-i at every eligible prime exhausts subsets (0 means omit that prime). A nonempty subset using only one ratio class is impossible, since the nonzero reciprocal sum of signed units cannot be annihilated by a nonzero Gaussian coefficient.

The Python phase search checks 465 non-Gram seed phase instances from the eight shared-affine patterns and 1680 reflection control instances. It exhausts the eligible split primes outside each seed, with maximum eligible count nine (no cap reached), and finds seven actual two-block transports, all from reflection seeds. There is no claim of exhaustive search over all prime sets or all possible rotations. The seven positive witnesses and both complete palettes per witness are independently replayed in JavaScript. At n=128 all seven constructed palettes have K=2078, maximum edge fiber 16, and primitive spectrum gcd one; the one-prime perturbation controls have K=2080 and maximum edge fiber eight. Some constructed pins have 126 labels instead of 127. These controls preserve row words, not physical radii. Every actual mixed pair, not just selected witnesses, is counted.

## Actual four-block and fixed-pin three-block obstruction

Let I_b be disjoint nonempty blocks of pairwise coprime odd moduli m_i>=3 (primes are not needed here). Set P_b=prod_(i in I_b) m_i, S_b=sum_(i in I_b)1/m_i, Q=prod_b P_b. For signed unit words d_i,e_i let X_b=sum_(i in I_b) (P_b/m_i)d_i and Y_b analogously. Suppose Y_b/X_b is the same nonquarter ratio R for all blocks. X_b,Y_b are nonzero, because modulo any row modulus their lone surviving summand is a unit. Fix a block b of least P_b and set X=X_b,Y=Y_b. For every row i in any block c, equality Y X_c=X Y_c in Z[i], reduced modulo m_i, gives Y=u_i X mod m_i, where u_i=e_i/d_i is a signed Gaussian unit. Cancellation is legitimate because X_c modulo m_i is a Gaussian unit times an invertible integer. Hence every m_i divides Y^4-X^4 in Z[i]; pairwise coprimality gives Q divides it. It is nonzero because R is nonquarter. Since |X|,|Y|<=P_b S_b,
  Q <= |Y^4-X^4| <= 2(P_b S_b)^4.
For at least four blocks, P_b^4<=Q, so the proposed transport is impossible if S_b<2^(-1/4), in particular for a uniformly subperiod reciprocal construction. This is a genuine numerical bound, independent of affine parameters or their specialization.

If the two words have a common fixed pin, then at each row the two allowed local differences are adjacent units (or identical), so u_i is never -1. Replace Y^4-X^4 by (Y-X)(Y-iX)(Y+iX) to get
  Q <= (2 P_b S_b)^3.
For at least three blocks this contradicts S_b<1/2. The same fourth-root argument allows conjugating selected input blocks before comparing their common phase; the fixed-pin refinement is only for the unreflected ratio. No bound is asserted for unrelated rotations in different blocks or general numerical norm coincidences not arising from common phase.

## Exact rank-two direction rigidity

In one reciprocal unit-word block of total modulus P, suppose two normalized displacement vectors are collinear and both coordinates of the first are nonzero. Reduction of the cleared determinant modulo each modulus shows that the two words use the same coordinate axis at every row. Let the axis partition be I,J, P_I,P_J their modulus products, S_I,S_J their reciprocal sums. Write the first vector as (A/P_I,B/P_J) and the second as (A'/P_I,B'/P_J), where A,A' and B,B' are signed reciprocal numerators. All four are nonzero by reduction at a row in the corresponding set. Collinearity gives A'/A=B'/B=r/s in lowest integer terms, s>0. Hence |r|,|s|<=min(P_I S_I,P_J S_J), because r divides A',B' and s divides A,B. At any i in I, the congruence s A'=r A together with the lone signed summands of A,A' gives r=+/-s modulo m_i. The same holds on J. Consequently P divides r^2-s^2. But
  |r^2-s^2| <= min(P_I^2 S_I^2,P_J^2 S_J^2) <= P S_I S_J.
If S_I S_J<1 (in particular if total reciprocal sum <2), r^2=s^2, so the two vectors differ only by overall sign. CRT recovers all local differences. Thus non-axis directions of actual unit words are injective modulo overall sign, not merely formally generic. For the seven positive transport configurations every one of 112896 rank-two words passes the exact direction test. Axis words are excluded from this claim.

## Two-block same-pin reflection obstruction

For Gram-equivalent rank-two local words, the orthogonal map is a signed coordinate permutation. If the phase is nonquarter it is a reflection e_i=u conjugate(d_i) with u a unit. At a common fixed pin an axis reflection (u=+/-1) is impossible: at least one occupied axis is reversed, producing opposite instead of adjacent local units. The remaining diagonal reflections have u=+/-i. A common ratio R across two Gram-equivalent blocks would therefore make their two original rank-two vectors collinear after a coordinate rotation by a unit. This is impossible under small reciprocal sums. To see this, reduce their common slope to r/s in lowest terms; the modulus of each row divides r or s according to the occupied axis, since the other coordinate numerator is a unit at that modulus. Thus P_1 P_2 divides rs. But from the smaller block b, |r*s| <= P_b^2 S_I S_J < P_b^2 <= P_1 P_2. This contradiction proves that genuine common-phase transport at a fixed pin between two subperiod blocks needs a non-Gram local norm identity in at least one block. The positive two-block witnesses above avoid this hypothesis by using two different reflection axes and all four local ratio classes.

These ordinary arguments were reviewed by the same worker; the independent arithmetic implementations are not independent human review. All statements are restricted research results. The balanced root remains open.
