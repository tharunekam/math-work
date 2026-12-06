# Uniform split-6D incidence deficit (W47)

**Theorem.** Let p be an odd prime other than 5 with exact Fibonacci state period T=6D, D odd >=7. For every even base s0 mod 6, t0=2 or 4 mod 6, and residue r mod p, on the full D-by-D grid (s0+6i,t0+6j), 0<=i,j<D, the number of solutions to F_s+F_t^2=r is at most D-ceil((D-5)/6). This is an unbounded full-grid incidence theorem, not a worst fixed-t estimate. It does not apply to exact periods 2D or to the squared base zero.

**Proof.** Let alpha,beta be the distinct eigenvalues of the Fibonacci matrix Q, with alpha*beta=-1. Their 3D-th powers are opposite signs, so Frobenius cannot interchange them. Thus they split over F_p, 6D divides p-1, and p>=6D+1>=43. The order of alpha^2 is 3D (the squared eigenvalues are reciprocal); alpha^6 has order D. For even indices put x=alpha^s, y=alpha^t. Binet gives X=5F_s=sqrt(5)(x-x^{-1}) and C=5F_t^2+2=y^2+y^{-2}. Each is injective on its D-point coset. For X, collisions require x=x' or xx'=-1, excluded by odd order. For C, collisions require y^2=y'^2 or y^2 y'^2=1, the latter excluded because (y^2)^D is a fixed nontrivial cube root for t0=2,4. Put delta=5r+2. The incidence is the intersection size of the X-set and delta-C set. If it is D-k, each set has k unmatched elements.

For j<D, averaging the Laurent binomial powers over each D-point coset kills nonconstant terms. The moments of X are 0 for odd j and binom(j,j/2)(-5)^(j/2) for even j; the moments of C are 0 for odd j and binom(j,j/2) for even j. Consequently their normalized moment series, for X and delta-C, agree modulo z^D with f=A^(-1/2), g=B^(-1/2), where A=1+20z^2, B=(1-delta*z)^2-4z^2. The square roots have constant term one. Let M=f-g, and define
    R(z)=(sum_{u in X only} 1/(1-u*z) - sum_{v in delta-C only} 1/(1-v*z))/D.
Then R-M=O(z^D); R has only simple finite poles. Its denominator J is the product over the nonzero unmatched atoms, deg J=m<=2k and J(0)=1. If zero is unmatched, m<=2k-1; otherwise R=O(z^-1) at infinity.

Put a=A'/(2A), b=B'/(2B), h=a-b=H/(2AB), H=A'B-AB'. A and B are squarefree, distinct (equality would give delta=0 and 20=-4) and of degree at most two; H is nonzero of degree <=2. Direct differentiation shows that both f,g solve Y''+P Y'+Q Y=0 with
    P=a+b-h'/h,
    Q=ab+a'-a h'/h=ab+b'-b h'/h.
Multiply by L=4ABH. The coefficients are L, LP=6H(A'B+AB')-4ABH', LQ=3A'B'H+2A''BH-2A'BH'. With l=deg L<=6 their degrees are <=l,l-1,l-2 respectively.

E=J^3(LR''+LP R'+LQ R) is a polynomial of degree <=6k+3: if zero is not unmatched, R,R',R'' have infinity orders O(z^-1),O(z^-2),O(z^-3), giving deg E<=3m+l-3. Otherwise R=O(1), R'=O(z^-2), R''=O(z^-3), and deg E<=3m+l-2 with m<=2k-1. Since M solves the equation and R-M=O(z^D), E is divisible by z^(D-2). If D>6k+5 then E=0 identically.

No rational solution of the form R with a simple pole can solve this equation. At a putative pole write w=z-z0 and R=c/w+O(1), c nonzero. If neither A nor B vanishes there, e=ord(h) is between 0 and 2, P=-e/w+O(1) and Q has at most a simple pole. The coefficient of c/w^3 is 2+e. If just A vanishes, a=1/(2w)+O(1), b regular and h'/h=-1/w+O(1); P=3/(2w)+O(1), Q has at most a simple pole because the second-order terms cancel. The coefficient is 1/2; the same holds when just B vanishes by symmetry. If both vanish, h is regular and nonzero: H has order at least two and degree at most two while AB has order two. Then P=1/w+O(1), Q=-1/(4w^2)+O(1/w), and the coefficient is 3/4. All coefficients are nonzero in this characteristic. Thus R has no finite pole and is constant (it has a finite limit at infinity). But R(0)=0, whereas the first two nonconstant coefficients of M are -delta and -delta^2-12, not both zero. Contradiction. Hence D<=6k+5. QED.

This gives density <=(5D+5)/(6D^2) for each exact 6D prime on a nonzero square base, asymptotically 5/6 of the previous 1/D cap. No factorization of D or bound on p is needed.

## Verification and limitations

The standalone audit uses sieve, exact recurrence and doubling; for p<=20000 and D<=257 it checked all residues in 426 full grids at 71 exact-period primes (7,801,818 pairs; 1,770,186 residue counts). All passed. Maximum observed incidence fraction 6/13; minimum slack against the analytic bound four. A separate finite Hankel argument independently checked ten exact integer Bezout identities for j=1..5, improving small-D losses to j+1 for D>=4j+3; its raw local certificates are retained. The new unbounded proof does not depend on those certificates.

An attempted full-grid K6 matching allocation using the prior split ranks and worst independent singleton losses certified only seven higher groups in the even two-phase grid and eight in the odd grid; the previous eleven-support fixed-square theorem remains stronger. This failed extension is not a cover. Next step is to transfer average loss to a conditional two-phase argument without confusing average with each fixed-t fiber. A154258 remains open, and no Lean kernel or root verdict is asserted.

Operations initially rate-limited; generation-three expiry 05:30 UTC was observed on recovery. A concurrent renewal subsequently established generation four for the SAME run ID w47-a154258-20261204, through 07:16:33 UTC. Preserve that newer record and the W09 legacy handoff; this commit is additive scoped evidence only, not an ownership update or submission. No shared STATE/RESUME or CONTROL overwritten.
