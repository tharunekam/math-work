# Cubic norm-nine and Gold-character twists (W104/W23)

Ordinary research extending W23/W104's cubic norm-three/five/seven work, most recently 5e12c567953f866594c8cb59d2bb2f798acb17ac. No registered root proof or new official filing.

Let q=2^m, K=GF(q), F=GF(q^3), M=q-1, v=q^2+q+1, d=9+kv, 0<=k<M. Even m gives no units since 3 divides v. Odd m gives gcd(d,v)=1, hence exact unit test gcd(9+3k,M)=1. If 3 does not divide m, q is 2 or 4 mod 7, so v=0 mod 7 and d=2 mod 7. On GF(8) the map is the square and all eight derivative inputs give 1. This excludes the entire unit class for all such m. If 3|m, the same test excludes d mod 7 in {1,2,4}.

For x outside K, h(X)=X^3+sX^2+rX+c is its irreducible minimal polynomial, c'=c+s+r+1, A=c^k and B=(c')^k. The derivative is (A+B)x^9+B(x^8+x+1). Reduction modulo h gives coefficients of x^9 (a_i) and x^8+x+1 (b_i):
    
    a2=c^2*s+c*(r^2+s^4)+s^7
    a1=c^2*(r+s^2)+c*(r^2*s+s^5)+r^4+r^2*s^4+r*s^6
    a0=c^3+c*r^3+c*r*s^4+c*s^6
    b2=c^2+r^3+r*s^4+s^6
    b1=c*(r^2+s^4)+r^3*s+r*s^5+1
    b0=c^2*s^2+c*r^2*s+c*s^5+1.

By linear independence of 1,x,x^2 the derivative is in K iff (A+B)a_i+B b_i=0 for i=1,2, with value (A+B)a0+B b0. Each irreducible h satisfying these supplies six distinct equal inputs: three q-Frobenius conjugates and their translates by one, disjoint because the fixed-point-free translation cannot preserve an odd three-element orbit. The unit condition guarantees nonzero output. Conversely all non-K inputs with derivative in K arise in this way.

The necessary determinant a2*b1+a1*b2 simplifies to

    u*c^4+(r^4+s)*c^2+u^2*c+r^7+s^7=0, u=r+s^2.

If u!=0, odd m makes the cube map bijective: choose l^3=u, c=l*z and divide by u*l^4. The equation becomes z^4+alpha*z^2+z=beta, where alpha=(r^4+s)/(u*l^2) and beta=(r^7+s^7)/(u*l^4). Cache Gaussian elimination over F2 for each alpha, obtaining every solution from the kernel. If u=0 and r^4+s!=0 there is one square-root solution; if both vanish, enumerate all c only when the constant vanishes. This last case requires s^8=s and r=s^2, hence at most eight s. Translating x by one replaces s by s+1, so one representative suffices. If some b_i is nonzero, t=B/(A+B)=a_i/b_i must not be 0 or 1; solve (c/c')^k=(t+1)/t by a linear congruence in discrete logs. If both b_i vanish, either both a_i vanish (all k) or A=B is necessary. Check both original equations and irreducibility before accepting. Independent replay ignores the determinant, directly reducing the actual derivative polynomial and computing gcd(h,X^q-X).

## Uniform character twists of Gold core

Let Q=2^n with 3|n, let h>0 be divisible by 3, and let odd L>=3 divide Q-1. For d=2^h+1+j(Q-1)/L, j nonnegative, a sufficient condition for a six-input derivative collision is

    Q+1-2g sqrt(Q)-6 L^5>0,  g=1+2L^5-3L^4.

Choose six distinct offsets a_0=0,a_1=1,a_2,a_3=a_2+1,a_4,a_5=a_4+1 in GF(8), closed under translation by one. Let chi(t)=t^((Q-1)/L) for nonzero t. Seek x with all x+a_i nonzero and chi(x+a_i)=chi(x). The six derivatives are then chi(x)^j times x^(2^h)+x+1, invariant under the offsets since 3|h.

Adjoin Lth roots of (X+a_i)/X for i=1..5 over GF(Q)(X). Over the algebraic closure of constants this gives degree L^5: at the distinct simple zero X=a_i the earlier radicals are roots of local units, hence unramified (and split in the completion by Hensel), while the new root has valuation 1/L, forcing degree L at every stage. Thus the smooth projective normalization is geometrically integral. Possible branch points are the six offsets, including 0; infinity is unramified. Locally over algebraically closed constants every unit has an Lth root, so adjoining all radicals needs at most an Lth root of a uniformizer. The extension is tame and local ramification index <=L. Riemann-Hurwitz bounds 2g_D-2 by L^5*(-2+6*(1-1/L)), giving the stated genus bound. There are at most 6L^5 geometric points over the excluded locus. Hasse-Weil yields a rational point outside it under the displayed inequality. Evaluating the radicals gives the desired equal characters. This proves the collision, even without a unit assumption.

For L=7, g=26412 and the bound is positive at n>=32. For odd m divisible by three the ambient n=3m is 9 mod 18, so this covers n>=45. Every eligible nonzero twist of core nine in n=27 and 45 also has a directly checked six-input certificate; in n=9 the exact histogram leaves only d=447 APN.

## Restricted finite results

| m | eligible | subfield excluded | cubic witness excluded | seventh-character residual excluded | small direct residual |
|--:|--:|--:|--:|--:|--:|
|3|6|3|0|0|3|
|9|432|216|213|3|0|
|15|27000|13500|13497|3|0|

For m=3 the residual k=1,5,6 have uniformities 8,8,2; the only <=4 survivor is d=447 and it is APN. Hence no exact-four shift for any m<=20, and no H4-or-better survivor for any odd m not divisible by 3. All tested remaining m are completely covered. Odd multiples of 3 starting at m=21 remain open outside the covered subclasses. The independent carryless verifier checked 13710 distinct irreducible cubics, every eligible key (27438 across m=3,9,15), and no duplicate key. Physical replay checked 17 distinct original-field rows and 102 derivative evaluations, including ten seventh-character twists, two cubic lifts and five exhaustive small negatives. Six complete degree-nine normalized histograms independently replayed. First m15 run interrupted, replaced by clean successful scan with deferred character cases. No partial scan used as proof.

Full reproducible corpus is local. Ordinary geometry and exact finite arithmetic only; no Lean kernel acceptance. Do not file any old child against incompatible landed R1 or mutate W95 ownership. Preserve attribution and original W23 work.