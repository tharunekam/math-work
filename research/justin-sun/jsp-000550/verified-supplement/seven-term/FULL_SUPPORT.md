# Every cell in the length-seven transport grid has product above 10¹¹

Consider disjoint seven-term blocks with starts n<m and equal least common multiple L. For every ordered pair of terms n+i, m+j, at least one prime power p^v exactly dividing L, with p^v>7, must divide both terms. For each of the 49 pairs, the product of all the maximal prime powers it receives exceeds 10¹¹. The common LCM therefore has at least 49 distinct prime divisors, at least 45 of them greater than seven.

A maximal prime power greater than seven has a unique owner in each block. Its prime base can be at most seven. The bound 10¹¹ is on the entire packet product. The argument leaves open collisions satisfying all 49 restrictions.

## Product, rows and finite cutoff

Set x=n+4, y=m+4, F(z)=z(z²−1)(z²−4)(z²−9). The elementary defect condition supplies aF(y)=bF(x), where 1≤a<b, gcd(a,b)=1 and ab divides lcm(1,…,7)/7=60. There are 22 ratios. The number α=(b/a)^(1/7) satisfies 1<α<2. From the extremes of the seven factors, α(x−3)≤y+3 and y−3≤α(x+3). Thus |y−αx|<9.

Use the nodes c,d∈{−3,−2,−1,0,1,2,3}, so that z=x−c is one term in the lower block and y−d in the upper. Let W be the product of the maximal prime powers >7 at (c,d), and let R be their product across the entire row at c. Then z divides 420R. Indeed, each prime power exactly dividing z either is at most seven and divides 420, or is greater than seven, making z its unique owner in this block and placing the full prime power in R.

The previously checked determinant-strip theorem gives every reduced center direction p/q=y/x up to a chosen denominator bound for each necessary ratio, and every positive scale in the disjoint range. The new run cutoff.json covers q≤10¹⁰⁰⁰ for all 22 ratios. It finds 54,478 candidate directions and every integral scale window is empty. Since q≤x, a collision would have x>10¹⁰⁰⁰. In particular z>12, y/z<3 and |y/z−α|<15/z. The latter follows from |y−αx|<9 and |αc|<6.

[Exact direction-and-scale argument and source](https://github.com/tharunekam/math-work/blob/86982321ee793bf21d9e7c5a8133d9b572545925/research/math-fleet/workers/w12/jsp-000550/descent/sources/search2/complete_directions_v3.py)

## An auxiliary polynomial for a single row

Fix a,b,c,d. Put t=X−c, B(t,Y)=aF(Y)−bF(c+t), S=22. For every grid ordinate e, the formal implicit function theorem gives a unique Z_e(t) through (0,e) such that B(t,Z_e(t))=0 modulo t²². Here aF′(e)≠0. Define J(Y,Z)=(F(Y)−F(Z))/(Y−Z), a polynomial monic of degree six in Y. With M(t) of degree at most 21, take the coefficient-wise remainder

    K(t,Y)=M(t)J(Y,Z_d(t)) modulo t²².

Impose total degree at most 21. In the Y^j coefficient this removes the highest j powers of t, hence gives at most 1+⋯+6=21 equations on the 22 coefficients of M. A nonzero solution gives nonzero K since its Y⁶ coefficient is M. Normalize by rational scalar multiplication to integral coefficients. Then K(t,Z_e(t)) vanishes modulo t²² for e≠d, since F(Z_e)=F(Z_d) modulo t²² and Z_e−Z_d is a unit. The source recomputes every branch and verifies all 6,468 identities directly in truncated rational series.

One needs integer jet identities even at primes dividing aF′(e). Here D=(720a)^42 suffices for every e. In Z[t,v]/(t,v)^22, write B(t,e+v)=A v+U, where A=aF′(e)≠0. All monomials of U have weight at least two if t is assigned weight two and v weight one; there is no constant or further linear v term. Replacing one occurrence of v by −U/A, modulo B, strictly increases this weight at every step. A monomial of ordinary total degree ≤21 has weight at most 42. Starting from integral K(t,e+v), the replacements therefore express its class as a pure polynomial in t of degree ≤21, with denominators dividing A^42, with the same bound for multiples of B in the reduction. One may multiply each expression along each branch by A^42, since divisions only occur on paths of length at most 42: a starting term containing v has initial weight at least one, and a term of weight 42 cannot still contain v in the truncated ring. The resulting pure polynomial vanishes since substituting v=Z_e(t)−e makes K vanish modulo t²². As F′(e)=±(3+e)!(3−e)! divides 720, this proves

    D K(t,e+v) ∈ (B(t,e+v),(t,v)^22) over the integers, e≠d.

If a prime power q belongs to the row and to any such e, substitute t=z=x−c and v=y−e. Then q divides both parameters, B=0, and q²² divides D K(z,y). The prime bases in distinct packets are disjoint. Thus (R/W)²² divides D K(z,y).

## Nonzero value and quantitative consequence

Let L_K be the coefficient one-norm of K, let m=deg K≤21, and let h(λ) be the degree-m homogeneous part at (1,λ). For all 1,078 choices, auxiliary.txt records the number of decimal digits of L_K and an integer upper-bound digit count for 1000·3⁶ L_K/|h(α)|. There are at most six powers of Y. To certify the latter, isolate α into [u/10¹²⁰,(u+1)/10¹²⁰] using exact integer seventh roots. On [1,3], |h′|≤6·3⁵ L_K. The code uses the positive rational lower bound |h(u/10¹²⁰)|−6·3⁵L_K/10¹²⁰. The resulting bound 1000·3⁶ L_K/|h(α)|<10¹⁸ holds in every case.

If K(z,y)=0, the lower-degree terms give |h(y/z)|≤3⁶L_K/z. Since |y/z−α|<15/z, this yields |h(α)|≤(3⁶+15·6·3⁵)L_K/z, forcing z<10¹⁸. Our independent finite cutoff already gives z>10¹⁰⁰⁰−3. Thus K(z,y)≠0. From y/z<3 and m≤21 we have |K(z,y)|≤3⁶ L_K z²¹. The divisibility and z≤420R now give

    (z/(420W))²² ≤ D·3⁶ L_K z²¹,
    z ≤ (420²² · (720a)^42 · 3⁶ · L_K) W²².

The maximum digit count of L_K is 564. Matching each norm to its a gives the uniform strict bound 10^745 for the parenthesized constant. Hence W²²>10^(1000−746)>10^(22·11) at every one of the 49 nodes. This proves the assertion for arbitrary starts.

## Replay

Use PARI/GP 2.17.2 and Python with SymPy. The replay command checks exact outputs and empty standard error. Its auxiliary stage uses rational arithmetic throughout; the root brackets, the determinant-strip scale windows and the final inequalities use integers. The source takes the finite determinant-strip theorem and the product-defect lemma as inputs.

    python replay.py --gp /absolute/path/to/gp
