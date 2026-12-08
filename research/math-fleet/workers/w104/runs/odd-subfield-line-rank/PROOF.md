# Odd-subfield line-fold rank classification and degree-eleven obstructions

W23/W104 A401119 research only. Extends the prior GF(8)-line and odd-relative fold. No claim of novelty over earlier finite/family work, no official filing, no universal upper bound.

Let r>=3 be odd, gcd(r,g)=1, L=GF(2^r), K=GF(2^g), F=GF(2^(rg)), and v in L of full degree r. Assume a=b modulo g and a!=b modulo r. Set A=Frob^a, B=Frob^b, C=A|K=B|K, V=A(v), W=B(v), S=V+W, T=vS, P=VW, d=1+2^a+2^b. For x=t+cv (t,c in K, c!=0), write w=C(c), u=C(t), lambda=1+t+u. Expanding the cubic derivative gives

    D_d(x)=1+t+u^2+c v+w lambda S+cw T+w^2 P.

Because L and K are linearly disjoint, a binary basis of L is a K-basis of F. With bars denoting classes in L/F2, D_d(x) in K is equivalent to c*vbar+w*lambda*Sbar+cw*Tbar+w^2*Pbar=0 after scalar extension to K. Ranks and kernels of the binary columns extend unchanged. Sbar!=0: S=0 contradicts full degree and distinct relative shifts; S=1 implies an odd-order Frobenius sends W to W+1, impossible by toggling. Rank is >=2: if every column lies in the span of Sbar, vbar=Sbar, so S=v+epsilon and T=v^2+epsilon*v in span(1,v), impossible for deg(v)>=3.

## Exact rank-three and rank-four criteria

Rank four is impossible for a fold. Rank three has one binary kernel generator; its first, third, fourth coordinates must all be 1, hence (1,delta,1,1) with delta in F2. The scalar coefficients satisfy c=cw=w^2, so c=w=1 and lambda=delta. Conversely these conditions and t+C(t)=1+delta imply a fold. Put h=gcd(a,g); the image of 1+C equals the relative trace-zero subspace of K over GF(2^h), by trace invariance and dimension g-h. Thus delta=1 always works, delta=0 iff g/h even. In the former case D_d(v) belongs to F2 already; for unit d on L it must be 1. In the latter let epsilon=v+T+P in F2; then D_d(t+v)=t+t^2+epsilon. This can be a genuinely mixed-subfield obstruction.

The r conjugates under Frob^g have distinct v-components, as gcd(g,r)=1 and v has full degree. Their translates by 1 form a disjoint orbit, because an odd-order cyclic group cannot send x to x+1. Hence a fold gives 2r distinct original derivative inputs with equal output. Every extension and exponent lift agreeing on F inherits the obstruction. For unit exponents, binary rotations and inversion preserve differential uniformity.

## Exact rank-two criterion

Quotient the binary column span by span(Sbar), leaving dimension one. The projected columns vbar,Tbar,Pbar give one nonzero triple (alpha,beta,gamma) of binary coefficients, so the condition is alpha*c+beta*cw+gamma*w^2=0. A singleton triple is impossible. The other four possibilities are:
- (1,1,0): c=w=1.
- (1,0,1): c=w^2, i.e. c fixed by Frob^(a+1) on K.
- (0,1,1): c=w, i.e. c fixed by C.
- (1,1,1): c+cw+w^2=0; with z=1/c this is z+C(z)+C(z)^2=0.

For each such nonzero c, take any binary linear functional ell on the column span with ell(Sbar)=1. Then lambda=(c*ell(vbar)+cw*ell(Tbar)+w^2*ell(Pbar))/w is unique, independent of ell because the projected relation holds. The remaining necessary and sufficient test is Tr_{K/GF(2^h)}(1+lambda)=0. This completely characterizes the specified line ansatz, not arbitrary x in F.

## Explicit families with differential uniformity >=22

Take L=F2[X]/(X^11+X^6+X^5+X+1), polynomial integer 2147, v=X^5+X^3+X^2 (44). Irreducibility: X^(2^11)=X mod p, gcd(X^2-X,p)=1; 11 prime. v outside F2 has degree 11. For shifts (3,4) modulo 11 the respective V,W,S,T,P encodings are 1856,1831,103,1575,1547; for shifts (6,9) they are 519,919,400,489,453. In both cases v+T+P=0 and the four columns modulo constants have rank 3 and generator (1,0,1,1).

Therefore for every g coprime to 11 and every a,b with these relative residues and a=b mod g, g/gcd(a,g) even, choose t in K with t+C(t)=1. D_d(t+v)=t+t^2 !=0 (t is not 0 or 1). The orbit gives 22 equal derivative inputs in GF(2^(11g)) and in any agreeing exponent lift. This conclusion does not require d to be a unit. Unit exponents violate uniformity<=4; nonunits fail permutation separately.

## Independent finite audit

Complete exact rank census for full-degree v and unordered distinct shifts:
r | rank2 | rank3 | rank4
5 | 0 | 160 | 140
7 | 0 | 434 | 2212
9 | 18 | 1224 | 16902
11 | 0 | 2552 | 109978
13 | 0 | 8814 | 630006

For g=2,4,6,8 the two explicit relative families give 28 CRT cases satisfying g/gcd(a,g) even, of which 12 are units and 16 nonunits. Independent polynomial-basis replay produced 24 distinct direct/inverse rotation certificates in degrees 22,44,66,88, with 528 original derivative evaluations and 2664 separation inverses. All four field models independently tested irreducible. The computation is ordinary exact arithmetic, not a new Lean verdict. A sample PackedWitness candidate is staged locally, uncompiled. Preserve existing degree28/30 and canonical-residue CI priority; no publication against mismatched ancestors.