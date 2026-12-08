# Ground cubic-weight sieve and exact quadratic rank test

Research only. Original A401119 remains open; the signed W104 R1 and actual canonical R1 have different hypotheses. Credit W23/W104 for the earlier ground-subfield method, and the existing PackedWitness bridge. No priority claim over earlier finite classifications.

## Exact all-degree algebra

Let F=GF(2^m), d=1+2^a+2^b, 0<a<b<m, and D(x)=(x+1)^d+x^d. Put Q(x)=D(x)+1. Expansion gives
Q(x)=x*x^(2^a)+x*x^(2^b)+x^(2^a)*x^(2^b)+x+x^(2^a)+x^(2^b).
Thus Q is binary quadratic and Q(x+1)=Q(x). Its polar form B(u,v)=Q(u+v)+Q(u)+Q(v) is bilinear, with B(1,v)=0. Explicitly it is the six cross terms from the three quadratic products (equivalently the determinant of the three Frobenius rows of 1,u,v, in characteristic two).

Write V=F/F2, and t_y=|{x in V:D(x)=y}|. D has differential uniformity 2 max t_y (for a power map nonzero input differences normalize to 1). For any u in V nonzero, collision D(x+u)=D(x) is exactly the linear equation B(u,x)=Q(u). Using a lift of u to F, let r(u) be the binary rank of B(u,-):F -> F. Its kernel contains 1 and u; r(u)<=m-2. If Q(u) is in the image, the solution set has size 2^(m-r(u)) in F, or 2^(m-r(u)-1) in V. Pairing solutions by translation u gives 2^(m-r(u)-2) unordered pairs; otherwise there are zero. Each unordered pair of distinct quotient points has a unique difference u. Consequently
sum_y binomial(t_y,2) = sum_{u!=0 in V, Q(u) in im B(u,-)} 2^(m-r(u)-2).
A necessary condition for uniformity <=4 is that this sum is at most 2^(m-2), since t_y<=2 and sum t_y=2^(m-1). This necessary moment bound alone is not sufficient.

An exact six-input test is the stacked binary system B(u,x)=Q(u), B(v,x)=Q(v) for distinct nonzero u,v in V. If solvable, x,x+u,x+v are three distinct quotient classes, hence six distinct physical inputs. Conversely every fibre with at least three quotient classes supplies such u,v and x. If B(u,v)=0, the fourth quotient point x+u+v lies in the same fibre, giving eight inputs; if B(u,v)!=0 its output differs by B(u,v). This is an exact linear-system characterization, not an efficient universal upper-bound proof.

For h|m, reducing the three exponent positions modulo h gives a simple subfield exclusion: if exactly two coincide at r and the third is s, the restriction is a rotation of the Gold exponent 1+2^((s-r-1) mod h), where zero separation means a linear power. A nonzero Gold separation j has uniformity 2^gcd(h,j): D(x) up to a constant is x+x^(2^j), with kernel GF(2^gcd(h,j)). Zero separation gives uniformity 2^h. Hence gcd(h,j)>=3 excludes all ambient positive lifts; nonunit restrictions also exclude permutations. If all three coincide, the restriction is a rotated cube; if h=3 and all positions distinct the restriction is nonunit. These statements do not exclude every weight-three case.

## Exact finite sieve

Enumerated every binary weight-three necklace in m=6..24, including nonunits. A unit exponent has full rotation period m: 2^j d=d mod (2^m-1) implies 2^j=1. For each unit representative we check translation pairs once; an early exit is permitted only on three distinct pairs with identical output. Every remaining representative receives all 2^m inputs, so no stochastic nonexclusion. Inverse permutation transfer: if D_d(x_i)=b nonzero, set z_i=x_i^d/b. For e=d^-1 modulo 2^m-1, D_e(z_i)=b^-e, with six distinct z_i. Rotation of outputs transfers the certificate. Embed ground field using a primitive trace-one root of p, in the ambient model p(X^2+X) irreducible by the trace-one Artin-Schreier criterion; the root of p is represented by 6. The original powers are replayed in the ambient field.

Results (m, unit weight-three necklaces, excluded inverse-closed ground orbits, surviving inverse-closed ground orbits):
6 2 2 2
7 5 4 4
8 5 8 0
9 6 8 4
10 9 14 2
11 14 24 4
12 8 14 2
13 22 40 4
14 21 40 2
15 22 40 4
16 21 42 0
17 40 76 4
18 25 48 2
19 51 98 4
20 31 60 2
21 47 90 4
22 52 102 2
23 75 146 4
24 33 66 0

676 necklaces, 489 unit, 187 nonunit; 972 inverse-closed unit orbits, 922 excluded and 50 survive the ground test, 26 direct survivors. Direct evaluations (including repeated prefixes): 109504512. Independent survivor replay in a different polynomial model using C++ carryless multiplication and separate log construction: 27896256 original inputs, all 26 uniformities agree. Independent Python polynomial arithmetic and sympy irreducibility: 38 field models, 5532 direct original derivative values, 5532 subfield conditions, 6454 separation inverses. The exact polar rank identity matches histograms in 27 cases, 7141 directions; the stacked test matches 10695 physical comparisons. Only one of 20 physical exclusions in these small cases is caught by the moment inequality, so do not present it as a strong sieve alone.

The 26 direct survivors:
m=6: 13(4); 7: 11(2),13(2),19(4); 9: 13(2),19(2); 10:13(4); 11:13(2),35(2); 12:73(4); 13:13(2),67(2); 14:13(4); 15:13(2),131(2); 17:13(2),259(2); 18:13(4); 19:13(2),515(2); 20:1057(4); 21:13(2),1027(2); 22:13(4); 23:13(2),2051(2). Parentheses are ground uniformity. No survivors for 8,16,24. Not an all-degree classification, and surviving ground residues do not imply ambient admissibility.

For ambient n=2m, reduction from units mod 2^n-1 to units mod 2^m-1 is surjective with equal fibres (CRT on prime powers); each ambient unit orbit has size n. Thus E excluded ground orbits remove exactly E*m*phi(2^n-1)/(n*phi(2^m-1)) ambient unit rotation orbits within this restricted family. Across the 19 distinct n this counts 1242015008 restricted orbit exclusions, potentially overlapping earlier sieves and full finite work. No unrestricted count or new priority asserted.

Full local reproducibility packet includes census.py, independent_audit.py, survivor_audit.cpp, quadratic_rank_audit.py, all 922 Lean candidates and raw records. results.json SHA256 b52346bd6678e6291783a105e12e86150c23b359c99b1071a56c30bbe77d46f1; SOURCE-MANIFEST.json SHA256 5399b6b0dec444bae505e3cb61e9c09974bc63c127c5cbad4211fe97e4a7ea00. No local Lean; sample only staged remotely, no kernel acceptance. Existing degree28/30 joins remain priority.
