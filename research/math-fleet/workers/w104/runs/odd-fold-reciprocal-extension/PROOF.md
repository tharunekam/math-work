# Reciprocal exact line-fold search, odd relative degrees 15–23

W23/W104 A401119 research; extension of odd-subfield-line-rank/PROOF.md (30223e5387e9c87b0e3a8c046f00791df60b8355). Restricted obstruction, no universal H4 or publication claim.

Let r odd, gcd(r,g)=1, L=GF(2^r), K=GF(2^g). For v of full degree r and distinct nonzero relative shifts a,b, write V=v^(2^a), W=v^(2^b). The constant condition v+v(V+W)+VW=epsilon in F2 is equivalent to
    W=(epsilon+v+vV)/(v+V).
The denominator is nonzero by full degree. Thus for each v and shift a, each epsilon has exactly one candidate W; test membership in the Frobenius conjugates v^(2^b) with b>a. This is an exact search of the lambda=0,c=1 line-fold ansatz, not the entire rank-two/three classification. Using a dictionary of conjugates gives O(r) field operations per v (the implementation uses a short linear membership scan instead).

Replacing v by v+1 preserves v+v(V+W)+VW (the changes are 1,S,S+1). Frobenius also preserves epsilon. Since r is odd, no conjugate of v is v+1: such a Frobenius would toggle under its odd order. Each full-degree orbit under Frobenius and translation therefore has 2r elements. Enumerate exactly one representative per orbit.

For actual shifts A,B reducing to a,b mod r and A=B mod g, let C=Frob^A|K. If g/gcd(A,g) is even, relative trace gives a t in K with t+C(t)=1. Expanding the original derivative for d=1+2^A+2^B gives D_d(t+v)=1+t+C(t)^2+epsilon=t+t^2+epsilon. The r conjugates under Frob^g and their translates by 1 are distinct and have the same output in K; therefore diffUnif >=2r. This transfers to agreeing exponent lifts, rotations and inverse units as in the preceding W104 proof.

## Exact census
r | primitive polynomial integer | full-degree orbit reps | reciprocal tests | hits before unit filter | unit shift/epsilon triples
15 | 32771 | 1091 | 30548 | 0 | 0
17 | 131081 | 3855 | 123360 | 0 | 0
19 | 524327 | 13797 | 496692 | 0 | 0
21 | 2097157 | 49929 | 1997160 | 3 | 3
23 | 8388641 | 182361 | 8023884 | 5 | 5

Total reciprocal candidates 10,671,644. For each r, multiplication/division use a complete log table with assertion that powers of X visit every nonzero residue exactly once, proving the polynomial model is a field. Scan v in increasing order, mark its conjugates and translates; skip non-full-degree v. For a=1..r-1 and epsilon=0,1 compute the reciprocal expression above; test b>a in conjugate list and filter gcd(1+2^a+2^b,2^r-1)=1. All hits have epsilon=0; each row below represents exactly one full-degree orbit.

r,p,a,b,v,V,W:
21,2097157,2,17,4238,6096,1711959
21,2097157,5,14,4238,2021115,1070456
21,2097157,8,11,4238,1478840,1316808
23,8388641,4,5,143050,1479032,4599170
23,8388641,7,13,143050,3023986,7486892
23,8388641,8,11,143050,900174,1643064
23,8388641,9,20,143050,4514718,3865334
23,8388641,17,21,143050,7620028,2083004

These eight congruence families admit >=42 or >=46 equal derivative inputs respectively, for every compatible g with the trace condition (unit requirement for permutation classification only). No novelty over other restricted classes claimed.

Independent carryless polynomial replay: for every listed row verified irreducibility, full degree, the constant condition and unit status on L. For g=2 choose the odd representative of each shift modulo r (add r if even). Construct ambient polynomial p(Y+t)p(Y+t+1) over GF4, t^2+t+1=0; coefficients lie in F2 and the resulting degree 2r polynomial is independently checked irreducible. Recover t as sum of r successive fourth powers of Y (possibly conjugated), recover root X=Y+t (toggle if needed), and evaluate v at X. All eight ambient exponents are units. Replayed 356 original-power derivative inputs (outputs 1) and 3798 distinct-within-certificate separation inverses. Ambient models: degree42 8207801649081, degree46 120789156329401. Ambient exponents respectively 8519681,34359738401,536872961,134217761,8321,2147485697,8796093022721,2228225.

Ordinary proof and exact arithmetic only; two canonical PackedWitness samples staged separately, not compiled. No new upstream submission or attribution. Preserve degree28/30 and canonical-residue checker priority.
