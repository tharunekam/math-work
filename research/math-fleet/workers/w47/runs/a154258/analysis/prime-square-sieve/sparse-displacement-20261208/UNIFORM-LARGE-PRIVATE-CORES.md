# Uniform large, private squarefree cores in every near-square residual

Independent W47 research lane, 2026-12-08. This is an unconditional arithmetic refinement of the earlier near-square squarefree result. It does not prove prime existence or disprove the H2 assertion.

## Uniform smooth-part estimate

Write L=log X. Let 1<=B<X, e^2<=z<X, R>=1. For every integer d with 0<|d|<=B, and prime m in (X,2X], put n=m^2-d and define S_z(n) to be the product of ALL prime powers p^v_p(n) with p<=z, including multiplicities.

There is an absolute constant K such that

    #{prime m in (X,2X]: S_z(m^2-d)>R}
       <= K [X exp(-log R/log z) (log z)^(4e) + Rz(1+log(Rz))].       (1)

The bound is uniform in the sign, size and squareclass of d. In particular there is no exceptional Dirichlet character.

Proof. Since m>B and m>z, any prime q<=z dividing n cannot divide d. When S_z(n)>R, multiply its prime factors with multiplicity until the product first exceeds R; the resulting z-smooth divisor u lies in (R,Rz]. It is coprime to d. For every odd prime power q^k||u the congruence x^2=d mod q^k has at most two roots: q does not divide d and each root lifts uniquely because 2x is a unit. For the power of 2 the number is at most four (if d is odd), by the elementary two-adic unit-square root count. Thus the number of residues modulo u is at most 2 w(u), where w(u)=2^omega(u). This is valid also for u odd. Counting each residue in (X,2X] gives at most 2w(u)(X/u+1). The primality requirement on m may now be dropped for this upper bound, but was essential to exclude factors of d. Sum over smooth u in (R,Rz] with gcd(u,d)=1 and then enlarge the sum.

Set s=1/log z <=1/2. Rankin's inequality and the multiplicative Euler product give

    sum_{u>R, P+(u)<=z} w(u)/u
        <= R^(-s) prod_{p<=z} (1+p^(-1+s))/(1-p^(-1+s)).

For x=p^(-1+s), 0<x<=1/sqrt(2). Since log((1+x)/(1-x)) <= 2x/(1-x^2) <=4x and p^s<=e, the logarithm of the product is at most 4e sum_{p<=z}1/p. Mertens' reciprocal-prime bound gives the first term of (1), with an absolute implied constant. The remaining sum is at most sum_{u<=Rz} tau(u)<=Rz(1+log(Rz)), by counting divisor pairs. This proves (1). No prime distribution estimate in progressions is used.

## Corollary A: the entire integer displacement interval, not just Fibonacci shifts

Fix 0<a<1/2 and a<g<1-a, and let B=floor(exp(L^a)), z=floor(exp(L^g)). For every fixed A>0 choose

    log R = log z [2 log(2B+1) + (A+20) log L].

Then R=X^o(1). Applying (1) to all 2B nonzero signed integer displacements gives o(X/L^A) exceptional prime roots. Indeed the first term after the union is O(X/(B L^(A+20-4e))) and the second is X^o(1). Hence simultaneously for every 0<|d|<=B the z-rough part of m^2-d is at least (X^2-B)/R = X^(2-o(1)).

These large parts can also be taken squarefree and pairwise coprime. For squarefreeness apply the earlier elementary estimate in UNIFORM-ROUGH-SQUAREFREE-PARTS.md (7540596027540308b94d73111b4c255437cfa6cb), with Y=z, Q=floor(X^(2/3)) and K0=floor((4X^2+B)/Q^2). Its bound for a single displacement is 2X/(z-1)+2Q+K0+72B sqrt(K0). The union over 2B is o(X/L^A), since g>a and B=X^o(1). Pairwise coprimality follows immediately: a prime p>z>2B dividing both m^2-d and m^2-d' would divide 0<|d-d'|<=2B, impossible. Every rough part is nontrivial for sufficiently large X. Its distinct prime-factor count is at most log(4X^2+B)/log z = O(L^(1-g)).

Consequently even the ENTIRE short integer interval surrounding m^2 (excluding m^2 itself) has a private squarefree rough core of nearly full logarithmic size at all but o(X/L^A) prime roots. The exceptions are negligible relative to the prime roots by the prime number theorem, without a zero-free-region assumption. This is stronger in displacement scope than a union restricted to Fibonacci values.

## Corollary B: near-power private prime threshold on the eligible Fibonacci dictionary

Fix 0<a<1 and 0<epsilon<1. Use the already established D_B=(S-S) intersect [-B,B], |D_B|=O((log B)^4)=O(L^(4a)), where B=floor(exp(L^a)). For any requested A>0 take a fixed C with epsilon C>A+4a+4e+3, z=floor(exp(L/(C log L))), R=X^epsilon.

For sufficiently large X, z>2B. In (1), log R/log z >= epsilon C log L. Thus the union over the Fibonacci dictionary has first term O(X L^(4a+4e-epsilon C))=o(X/L^A); the second is X^(epsilon+o(1))=o(X/L^A). Each noncentral residual has z-rough part >= (X^2-B)/X^epsilon. The same squarefree bound above gives o(X/L^A) exceptions after the dictionary union, and pairwise coprimality follows as before. This simultaneously certifies at least one private prime divisor exceeding exp(L/(C log L)) in each noncentral residual, regardless of its squareclass. There are at most (2+o(1)) C log L distinct primes in the rough part.

The positive result is a lower bound on the mass and largest factor of the residual, not on the primality of the residual itself. It remains compatible with every noncentral residual being composite, including with two or more very large private prime factors. No H1/H2 completion or Lean verdict is claimed. The accompanying finite replay checks the divisor-extraction and modular-root argument, not Mertens' theorem or the asymptotic conclusions.
