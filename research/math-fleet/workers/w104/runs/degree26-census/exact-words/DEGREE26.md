# The complete degree-26 differential-uniformity census

The exact count in degree 26 is 25 by the finite reduction and the supplied field calculations. Every one of the 39,573 excluded reciprocal classes has three recorded input pairs in the original field. At the time of this packet the independent pinned Lean build of the canonical theorem was still in progress. The all-even-dimensions conjecture remains open.

## Counting the exponent orbits

Write Q=2^13, M=Q^2−1. Unit exponents are identified under multiplication by 2 modulo M for the original orbit count. Taking a reciprocal preserves differential uniformity but can exchange two counted dyadic orbits. Restriction to the half-field cannot increase the differential uniformity. The checked proper-subfield census covers all 630 degree-13 binary necklaces. Its 601 negative classes have six-input witnesses and its 29 survivors have pointwise maximum two or four. Rotating any qualifying ambient exponent moves its reduction modulo 8,191 into one of these 29 seeds. In the canonical range it therefore lies among exactly 237,597 slots s+8191t with 0≤t<8193.

The slot arithmetic gives 158,340 units, 79,170 dyadic classes, and 39,586 classes after reciprocal identification. Gold, Kasami, their inverses and the field inverse give a list of 25 dyadic exponent classes, occupying 13 reciprocal classes. Every other class has a recorded six-input witness. The ambient count is therefore at most 25. The W23 canonical theorem two_totient_add_one_le_a_of_mod_four gives the lower bound 2φ(13)+1=25. The upper and lower bounds establish the numerical result independently of any assignment of names to the survivors.

## Complete formula for ground outputs in a quadratic extension

Let F/K be a quadratic extension of a finite field K of characteristic two. Choose ω with ω²+ω=η and absolute trace Tr(η)=1. Its nonidentity conjugation maps ω to ω+1. Write

\[
 (u+\omega)^d=A(u)+\omega W(u),\qquad A,W:K\longrightarrow K .
\]

Then W(u+1)=W(u) and A(u+1)=A(u)+W(u). Choose one representative from each class U={u,u+1}.

For a ground output y∈K, its full ambient derivative fibre consists of the following disjoint inputs.

1. The ordinary ground derivative fibre in K.
2. For each class U with W(u)=y, two inputs x=u+ω and x+1, with x+bar(x)=1.
3. For each unordered pair of distinct classes U,V having W(u)=W(v)=w, and each ε∈{0,1}, let b=(u+v+ε)⁻¹. This produces a single quartet at
\[
 y=b^d(A(u)+A(v)+\varepsilon w).
\]
Its four distinct inputs are x=b(u+ω), x+1, bar(x)=x+b, and bar(x)+1. Here b∉{0,1}.

For completeness, every nonground x has a unique expression x=b(u+ω) with b=x+bar(x)≠0. The argument for x+1 uses v=u+1/b. A ground output is equivalent to W(u)=W(v). If b=1 it contributes to the second case. For b≠1 the pair of classes is distinct. Swapping u,v or simultaneously adding 1 to both gives exactly the four displayed inputs. Replacing v alone with v+1 gives the other b and the other possible quartet for the same unordered pair of classes. This proves the formula, including its exact multiplicities.

For a nonground output the same construction drops the equality of W-values. For every trace b∉{0,1}, one representative of u modulo the additive span of 1 and 1/b selects one quartet of inputs. The two derivative values on this quartet are a conjugate pair of distinct field elements. For a chosen representative of that output pair there is exactly one input pair. The nonground search groups three such pairs and directly verifies their common original output. Ground-output quartets are skipped in this search.

## Computation and original-basis replay

The degree-26 polynomial basis uses X^26+X^6+X^2+X+1 (packed modulus 0x4000047). The verifier checks the full 67,108,863-step multiplicative cycle of X. The ground field uses X^13+X^4+X^3+X+1. Its polynomial generator embeds as the original word 13,001,019. The original word 33,640,894 is a nontrivial cube root of unity and supplies ω with η=1. The script factors each nonzero u+ω into the product of a ground-field norm square root and a norm-one group element. This computes every power from two short logarithm tables of sizes 8,191 and 8,193.

The ground-output search finds 39,396 witnesses after examining 5,373,008 half-field classes and 31,372 potential collision quartets. A search through 31,645,558 nonground quartets finds the remaining 177. Every reported input has also been powered back in the original packed field. Each CSV contains only the original exponent, output, and three even packed input words. Their odd partners are obtained by toggling the least significant bit.

Run the following from the parent degree26-census directory.

~~~sh
python3 -I candidates.py keys
cc -std=c11 -O2 -Wall -Wextra -Werror exact-words/verify.c -o verify-degree26
./verify-degree26 keys/negative-keys.txt exact-words
node exact-words/generate.js keys/negative-keys.txt recomputed
~~~

The C verifier reads the candidate list in increasing order, checks the corresponding strided CSV row, verifies pairwise disjointness, and computes all six powers/checks entirely with bitwise polynomial multiplication. It has no dependency on the tower construction or its logarithms. Reinterleaving the eight CSV files and writing one shared header yields SHA-256 30b2103f48c6df3a9e9a8aa658565dc41c6f134f85f486f0785981984c34b53f. The independently generated candidate list has SHA-256 43c3199a476cda3b2f2b1fc520a20c5efe3a06a8cdc04cb0cdbab9d2412f2999.
