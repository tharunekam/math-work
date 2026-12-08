# Order-27 linear symmetry groups of exponent nine are impossible

## Scope and theorem

Under the conditional regular F3^7 translation geometry with uniform three-point lines and 27-point triangle hulls, there is no order-27 subgroup of the linear stabilizer containing an order-nine element. Together with LINEAR-GROUP-ORDER-BOUND.md (80a78ccfce754283fb9d45e85999c08457011eeb), this leaves order dividing 9 or a nonabelian exponent-three group of order 27. It does not solve the registered existence question.

## Complete generator domain

Suppose |G|=27 and T in G has order nine. Then <T> is normal (index three in a 3-group). Its centralizer is exactly <T> by the preceding theorem. Conjugation therefore has image of order three in Aut(C9), so choose g outside <T> with g T g^(-1)=T^4. Since g^3 lies in <T> and is fixed by this conjugation, g^3=T^(3b) for some b. Replacing g by T^a g preserves the conjugation and changes its cube by T^(a(1+4+4^2))=T^(3a). Choose a=-b modulo three to make g^3=I.

The previous order-nine restriction says T has a single unipotent block of size seven. Identify V with R=F3[x]/(x^7) and T with multiplication by 1+x. Its cube is I+N^3 where N is multiplication by x. The fixed host H=ker N^3=x^4 R is a geometric plane by the fixed-space theorem. It is invariant under G since <T^3> is central. T acts nontrivially on H and its local linear automorphism group has order three. Thus g|H must be one of I,T,T^2 restricted to H.

Put J=T^4-I. The conjugation relation gives gN=Jg, so g is determined by f=g(1), with g(x^i)=J^i f for i=0,...,6. Invertibility requires f have nonzero constant term, and g^3=I requires it be 1. This leaves exactly 729 candidate f's. Equivalently J is multiplication by sigma(x)=x+x^3+x^4, and g acts by f times substitution sigma. Since sigma^3 is the identity modulo x^7, the scalar condition for g^3 is f sigma(f) sigma^2(f)=1. Write f=1+c1 x+c2 x^2+... . On H the restriction condition is c1=j and c2+1=binom(j,2) in F3 for some j in {0,1,2}. This follows by evaluating g(x^4),g(x^5),g(x^6): their coordinates are respectively x^4+c1 x^5+(c2+1)x^6, x^5+c1 x^6, x^6. Hence the generator domain is complete. The independent matrix and polynomial implementations both retain exactly 81 generators, all fixing H pointwise.

## Required invariant cap and its finite reduction

Let K=ker N^6=xR, a hyperplane. If a short direction in K were outside H, its representative v would have N^3 v nonzero, N^6 v=0. Its T^3 orbit would consist of three distinct collinear projective points, contradicting the cap. Thus precisely the four short directions of the host H are in K; all other 108 short directions are in the normalized affine chart R with constant term 1. The chart has 729 points, permuted by T and g, and its projective directions have unique such representatives.

The four H shorts must be a T-invariant projective quadrangle. Enumerating all four-subsets of the 13 projective points of H gives exactly three possibilities. For each of the 81 generators, direct orbit saturation on the chart under T and g gives 27 orbits of size 27. Thus an invariant short cap must use four entire chart orbits and one of the three H quadrangles. The independent Python replay deduplicates identical orbit partitions, obtaining 27 partitions, while the C++ implementation tests all 81 generator choices without deduplication.

Here is the exact cap criterion. For distinct normalized chart points a,b, the third normalized point of their projective line is -a-b; the remaining point on their line is [a-b], in K. Hence any selected chart orbit pair must avoid a third selected chart point, and no difference direction [a-b] may be among the four H shorts. Three H shorts cannot be collinear by the quadrangle test, and two H points with one chart point cannot be collinear because H is linear and lies in K. This is an if and only if test for the cap property. No assumptions on unknown long orbit signs or host incidences are made.

For each partition, enumerate all possible internal orbit choices, all compatible pairs, all compatible triples, then all four-subsets whose four triples are compatible. The pair/triple tests use exact chart third-point membership and physical difference-direction membership. A collinear triple involves at most three chart orbit labels, so four compatible triples suffice for a four-orbit cap. No pruning by a heuristic or a resource bound occurs.

## Exhaustive results

The C++ direct matrix implementation tested the complete 81 generators times three quadrangles (243 cases). Its counts (admissible single orbits, pairs, triples, four-sets) are:
```
18,54,9,0 : 27
18,81,9,0 : 54
27,27,0,0 : 54
27,54,0,0 : 54
27,81,27,0 : 54
```
The independently implemented Python polynomial substitution replay tested the 27 distinct orbit partitions times three quadrangles, yielding the exact same histogram divided by three. Both exclude every four-orbit cap. The Python implementation additionally checks that every chart orbit has exactly one representative for each normalized V/H coordinate; it therefore checks difference directions by matching those coordinates. The C++ implementation instead tests every physical point pair directly. The Python third-point calculation uses vectorized ternary coordinates; C++ uses explicit trit arithmetic.

Sources and executed output (read back byte-for-byte, with matching local Git blob IDs):
- modular_cap.cpp, source commit 56ffc59ebd7422579aee007b65e101b9fe0d6bac, blob ca6b19d7933f8516514c7f27f0a2a39903b94d51, SHA256 55d9a681aa6a91fd0ace6a94e1b56f634e1b7fb99845ec0362f36afa4ac692b2.
- modular_cap.py, source commit 8687c67a46f9c20e89d09d924f398ab8281e5091, blob eb2905b50ed9f5e8d2c2062bdf1809d5221935ca, SHA256 e8594d40555d8b812fb167b81778163d0faa26b99fb1b0ef9016916e67bbf20d.
- modular_cap_cpp.log, receipt commit b805c48b3eb2ac217caa0e5af6bd2c489535b9e0, blob 94a4c308762a91ef47ed3b466371c32649cd5435, SHA256 bf25a108841a4cb0b4be56e6e692126d1a461f2931bbf66af237b031e01263dc.
- modular_cap_python.log, receipt commit bbf4ee2d0d972237ca6423e2c54ddf691b781268, blob 92d2795ef0845cf8ce7bf4a39abdeaa448dc6db9, SHA256 419b48b31e37153c0bbb9e417fdeb7961102cb1c3461966b5c4ac4e037d5841f.

Reproduction commands:
```sh
g++ -O3 -std=c++17 modular_cap.cpp -o modular_cap
./modular_cap
python modular_cap.py
```
All commands completed successfully. The proof is a conditional finite obstruction to a symmetry class; it is not new Lean kernel acceptance or a complete root solution. The exponent-three order-27 group remains open at this checkpoint. No hosted signed case ranges are changed.
