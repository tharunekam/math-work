# Exact uniformity and every non-ground fibre for the cubic reciprocal norm

For Q=2^g let L=GF(Q³) and k=GF(Q). If σ generates Gal(L/k), then f(x)=1/(xσ(x)), setting f(0)=0, is a permutation and its exact differential uniformity is
```
2Q+4   for g odd,
2Q+2   for g even.
```
The increment-one fibre above one attains this maximum. Every non-ground output has at most ten inputs, independently of Q, and the quintic test below gives its exact count. In particular every even dimension n=3g≥12 with g even has an explicit excluded unit exponent −(1+2^g) of exact uniformity 2^(n/3+1)+2. The Frobenius-conjugate index 2g has the same spectrum.

## Non-ground targets

Since N(x)=xσ(x)σ²(x), applying σ to the output makes f(x) the map G(x)=x/N(x). Differential uniformity is invariant under this output Frobenius. A nonzero element in the multiplicative kernel of G satisfies x=N(x)∈k and then x²=1, so x=1. This proves permutivity, including zero.

For y outside k, write x/N(x)+(x+1)/N(x+1)=y and put n=N(x), n'=N(x+1). Neither is zero and n≠n', since n=n' would give y∈k. With t=1/n', w=1/n and S=t+w≠0 the input is x=(y+t)/S and x+1=(y+w)/S. Therefore
```
w N(y+t)=t N(y+w)=S³.
```
Write N(y+T)=T³+pT²+rT+c over k. Here c≠0. Subtracting the two norm identities and dividing by S gives P(S+p)=c with P=tw. In wN(y+t) replace t² with St+P. Its t coefficient is P(S+p)+c=0 and its constant part is cS+P²+rP. Eliminating P gives the monic quintic
```
(S³+cS)(S+p)²+rc(S+p)+c²=0.
```
Only S outside {0,p} can contribute. For every such root, the two roots t,w of X²+SX+c/(S+p) exist in k exactly when Tr_k/F2(c/(S²(S+p)))=0. They are nonzero and distinct. Both orderings give original inputs by reversing the elimination; different S give disjoint pairs since S=1/n+1/n'. This proves the exact formula and the ten-input cap. Replacing y by a conjugate does not change any of p,r,c.

## Ground targets and attainment

By the cubic confinement calculation in THEOREM.md, for each y∈k* the strict cubic inputs are counted by three times the irreducible members of the pencil X³+A X²+(A+1)X+1/y. There are Q members. Each x∈k outside {0,1} is a zero of exactly one member because its A-coefficient x²+x is nonzero; neither endpoint is a zero. At least ceil((Q−2)/3) members therefore have a k-root. For y≠1 the restricted map on k is the inverse-squared monomial and has at most two inputs. The full fibre thus has at most 2+3 floor((2Q+2)/3) inputs. When g is odd, this is 2Q+4. When g is even, Q≡1 modulo 3 and it is at most 2Q+3, hence at most 2Q+2 because derivative fibres are unions of translated pairs.

The exact value-one formula in the same packet gives 2Q+4 for odd g and 2Q+2 for even g. Output zero has no inputs. For Q≥4 the nonground cap ten does not exceed the attained value, and at Q=2 the entire field has eight inputs. Finally every nonzero increment for a power map has the same spectrum up to scaling the output, proving the asserted global uniformity.

## Original-field numerical replay

The independent program cubic.cpp constructs GF(2^(3g)) and checks the full histogram for each g=1,…,6. It recomputes every predicted non-ground count using the quintic in the embedded ground field and the trace test. Of its 299,592 original target values, 299,466 lie outside the ground fields. The exact maxima are 8, 10, 20, 34, 68, 130. The corresponding nonground maxima are 0, 2, 4, 10, 6, 10. Compile with `g++ -O3 -std=c++17 cubic.cpp -o cubic` and supply inputs.txt on standard input.
